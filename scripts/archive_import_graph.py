#!/usr/bin/env python3
"""Archive Mathlib's daily `import-graph` CI artifact before GitHub deletes it (90-day retention).

For every `master-YYYY-MM-DD` tag of mathlib4 in the last --days days, find a completed
`continuous integration` (.github/workflows/build.yml) push run for the tag's commit that has the
artifact (mathlib only uploads it when all its outputs exist), download its
`import-graph` artifact (a ~2-3 MB zip: since ~2026-11-12 api.jsonl + crossrefs.json + imports.json
+ import_graph.dot; before that decls.txt (names only) + imports.json + import_graph.dot), and store it as `import-graph-<tag>-<sha7>.zip`:

  * in CI: as an asset of this repo's GitHub Release `history-<year>` (created with --latest=false,
    so it never becomes the repo's "latest" release; see PLAN.md §8);
  * locally (--out DIR): in a directory, for testing.

Already-archived tags are skipped, so the job is idempotent and resumes after failures.
Uses the `gh` CLI. Set MATHLIB_TOKEN to use a different token for reading mathlib4's
artifacts than for writing this repo's releases (GH_TOKEN). Standard library only.

    python3 scripts/archive_import_graph.py --days 100 --out /tmp/ig      # local test
    python3 scripts/archive_import_graph.py --days 100 --repo OWNER/REPO  # CI
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

MATHLIB = "leanprover-community/mathlib4"
BUILD_WORKFLOW = ".github/workflows/build.yml"
ARTIFACT = "import-graph"
TAG_RE = re.compile(r"^master-(\d{4})-(\d{2})-(\d{2})$")


def run(cmd: list[str], token: str | None = None, capture: bool = True) -> str:
    env = dict(os.environ)
    if token:
        env["GH_TOKEN"] = token
    res = subprocess.run(cmd, env=env, check=True, text=True,
                         stdout=subprocess.PIPE if capture else None)
    return res.stdout if capture else ""


def gh_json(path: str, token: str | None) -> dict:
    return json.loads(run(["gh", "api", "-H", "Accept: application/vnd.github+json", path], token))


def master_tags(days: int, today: dt.date) -> list[tuple[str, str, dt.date]]:
    out = run(["git", "ls-remote", "--tags", "--refs", f"https://github.com/{MATHLIB}", "master-*"])
    tags = []
    for line in out.splitlines():
        sha, ref = line.split("\t")
        tag = ref.removeprefix("refs/tags/")
        if m := TAG_RE.match(tag):
            day = dt.date(int(m[1]), int(m[2]), int(m[3]))
            if (today - day).days <= days:
                tags.append((tag, sha, day))
    return sorted(tags, key=lambda t: t[2])


def find_artifact(sha: str, token: str | None) -> dict | None:
    # status=completed, not success: a run can upload a complete artifact and fail in a later step
    runs = gh_json(f"repos/{MATHLIB}/actions/runs?head_sha={sha}&event=push&status=completed&per_page=50",
                   token)["workflow_runs"]
    for r in sorted((r for r in runs if r["path"] == BUILD_WORKFLOW), key=lambda r: r["created_at"],
                    reverse=True):
        arts = gh_json(f"repos/{MATHLIB}/actions/runs/{r['id']}/artifacts?name={ARTIFACT}", token)["artifacts"]
        for a in arts:
            if not a["expired"]:
                return a
    return None


def download(artifact_id: int, dest: Path, token: str | None) -> None:
    with dest.open("wb") as f:
        subprocess.run(["gh", "api", f"repos/{MATHLIB}/actions/artifacts/{artifact_id}/zip"],
                       env={**os.environ, **({"GH_TOKEN": token} if token else {})}, check=True, stdout=f)
    with zipfile.ZipFile(dest) as z:
        names = set(z.namelist())
        if not names & {"api.jsonl", "decls.txt"}:
            raise RuntimeError(f"artifact {artifact_id} has neither api.jsonl nor decls.txt ({sorted(names)})")


def release_assets(repo: str, release: str) -> set[str] | None:
    try:
        data = json.loads(run(["gh", "release", "view", release, "--repo", repo, "--json", "assets"]))
    except subprocess.CalledProcessError:
        return None  # release does not exist yet
    return {a["name"] for a in data["assets"]}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--days", type=int, default=100, help="look back this many days (artifacts live 90)")
    ap.add_argument("--repo", help="OWNER/REPO whose releases store the archive (CI mode)")
    ap.add_argument("--out", type=Path, help="store zips in this directory instead (local mode)")
    ap.add_argument("--dry-run", action="store_true", help="only print what would be archived")
    ap.add_argument("--limit", type=int, default=0, help="archive at most N tags this run (0 = all)")
    ap.add_argument("--commit", metavar="SHA",
                    help="single-commit mode: fetch the artifact for this mathlib4 commit and unzip it "
                         "into --out (used by the spike's report job)")
    args = ap.parse_args()
    if bool(args.repo) == bool(args.out):
        ap.error("give exactly one of --repo or --out")

    mathlib_token = os.environ.get("MATHLIB_TOKEN") or None

    if args.commit:
        if not args.out:
            ap.error("--commit needs --out")
        art = find_artifact(args.commit, mathlib_token)
        if art is None:
            print(f"no unexpired {ARTIFACT} artifact for commit {args.commit}", file=sys.stderr)
            return 1
        args.out.mkdir(parents=True, exist_ok=True)
        zpath = args.out / f"{ARTIFACT}-{args.commit[:7]}.zip"
        download(art["id"], zpath, mathlib_token)
        with zipfile.ZipFile(zpath) as z:
            z.extractall(args.out)
            print(f"commit {args.commit[:7]}: artifact {art['id']} -> {args.out}: {sorted(z.namelist())}")
        return 0
    today = dt.datetime.now(dt.timezone.utc).date()
    tags = master_tags(args.days, today)
    print(f"{len(tags)} master-* tags in the last {args.days} days")

    existing_by_release: dict[str, set[str] | None] = {}
    done = skipped = unavailable = errors = attempts = recent_missing = 0
    for tag, sha, day in tags:
        asset = f"{ARTIFACT}-{tag}-{sha[:7]}.zip"
        release = f"history-{day.year}"
        if args.out:
            if (args.out / asset).exists():
                skipped += 1
                continue
        else:
            if release not in existing_by_release:
                existing_by_release[release] = release_assets(args.repo, release)
            if asset in (existing_by_release[release] or set()):
                skipped += 1
                continue
        if args.limit and attempts >= args.limit:
            break
        try:
            art = find_artifact(sha, mathlib_token)
        except subprocess.CalledProcessError as e:
            print(f"::warning::{tag}: API error ({e}); will retry next run", flush=True)
            errors += 1
            continue
        if art is None:
            # expired (older than ~90 days) or the tag commit's CI did not succeed: nothing to fetch
            print(f"  {tag} {sha[:7]}: no unexpired {ARTIFACT} artifact from a build.yml push run",
                  flush=True)
            unavailable += 1
            if 2 <= (today - day).days <= 80:
                recent_missing += 1  # should still exist: expiry cannot explain this
            continue
        attempts += 1
        print(f"  {tag} {sha[:7]}: artifact {art['id']} ({art['size_in_bytes'] / 1e6:.1f} MB, "
              f"expires {art['expires_at'][:10]}) -> {release}/{asset}", flush=True)
        if args.dry_run:
            done += 1
            continue
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / asset
            try:
                download(art["id"], path, mathlib_token)
            except (subprocess.CalledProcessError, RuntimeError, zipfile.BadZipFile) as e:
                print(f"::warning::{tag}: download failed: {e}", flush=True)
                errors += 1
                continue
            if args.out:
                args.out.mkdir(parents=True, exist_ok=True)
                shutil.move(str(path), str(args.out / asset))
            else:
                if existing_by_release.get(release) is None:
                    run(["gh", "release", "create", release, "--repo", args.repo, "--latest=false",
                         "--title", f"History {day.year}: Mathlib import-graph artifacts",
                         "--notes", "Daily copies of mathlib4's `import-graph` CI artifact (api.jsonl, "
                                    "crossrefs.json, imports.json, import_graph.dot), one per "
                                    "`master-YYYY-MM-DD` tag. Archived by .github/workflows/history.yml. "
                                    "Upstream data: Apache-2.0, © the mathlib4 authors."], capture=False)
                    existing_by_release[release] = set()
                run(["gh", "release", "upload", release, str(path), "--repo", args.repo], capture=False)
                existing_by_release[release].add(asset)
        done += 1

    print(f"archived={done} already_present={skipped} unavailable={unavailable} errors={errors}"
          + (" (dry run)" if args.dry_run else ""), flush=True)
    # Unavailable artifacts (expired, or CI failed for that commit) are expected. API/download
    # errors with no progress at all point at an auth or API problem: fail so the run is noticed.
    if recent_missing >= 3:
        # several tags aged 2-80 days without artifact: upstream renamed the workflow or artifact?
        print(f"::error::{recent_missing} tags aged 2-80 days have no {ARTIFACT} artifact; did mathlib4 "
              f"rename {BUILD_WORKFLOW} or the artifact?", flush=True)
        return 1
    return 1 if errors and not done else 0


if __name__ == "__main__":
    sys.exit(main())
