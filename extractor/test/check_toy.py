#!/usr/bin/env python3
"""Golden test of atlas-extract on the toy package (extractor/test/Toy). Standard library only.

Run through extractor/test/run_toy.sh, which builds the toy package, extracts it several ways and
calls this script for four of the outputs:

    check_toy.py OUT                          default run: per-case assertions (by kernel name),
                                              structural invariants (rawcheck.py), and a diff
                                              against the golden snapshot in expected/toy/
    check_toy.py OUT --update                 regenerate expected/toy/ from OUT (review the diff!)
    check_toy.py --mode type OUT_T --full OUT ATLAS_EDGES=type run vs the default run
    check_toy.py --mode cap0 OUT_C --full OUT ATLAS_SUBTERM_CAP=0 run vs the default run
    check_toy.py --mode exported OUT_E        ATLAS_LEVEL=exported run of the module-system roots
                                              Toy.Basic Toy.Fold (the extractor exits 3)

The case ids (C01, ...) are the `[Cnn]` markers in the toy sources. Known extractor issues are
expected failures (XFAIL, see KNOWN_ISSUES); if one starts passing (XPASS) the script fails so
that the expectation gets updated together with the fix.

The toy output also contains all of Lean core (Toy.Ext imports Lean, to test that environment
extension initializers run), so the snapshot keeps only rows of the Toy modules and replaces
ids by kernel names. It is specific to the toolchain in extractor/test/Toy/lean-toolchain.
"""
from __future__ import annotations

import argparse
import difflib
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import rawcheck  # noqa: E402

EXPECTED_DIR = HERE / "expected" / "toy"
TOY_TOOLCHAIN_FILE = HERE / "Toy" / "lean-toolchain"
SNAPSHOT_FILES = ["modules.jsonl", "nodes.jsonl", "members.tsv", "edges.tsv", "unit.json", "toy_counts.json"]

# Fixed run metadata that run_toy.sh passes to the default run (unit.json pass-through test).
RUN_META = {
    "package": "toy",
    "repo": "https://example.invalid/math-atlas-toy",
    "rev": "0123456789abcdef0123456789abcdef01234567",
    "tag": "toy-v1",
    "extractor_sha": "toy-test",
}
# What unit.json `deps` must be for extractor/test/fixtures/lake-manifest.json (via ATLAS_MANIFEST):
# git deps keep url/rev, a path dep has neither.
EXPECTED_DEPS = [
    {"name": "batteries", "url": "https://github.com/leanprover-community/batteries",
     "rev": "a8b5c3ad8a3ecdd9b7d2a1b0e4f6c7d8e9f0a1b2"},
    {"name": "localdep", "url": None, "rev": None},
]

KNOWN_ISSUES = {
    "K1": "structural-recursion helpers `X.brecOn.go` / `X.brecOn.eq` (and `brecOn_N.*` of nested "
          "inductives) are range-less nodes instead of folding into the inductive (core: 460 nodes)",
    "K2": "`deriving Inhabited` helper `instInhabitedX.default` is a range-less node instead of folding "
          "into the instance (core: 781 nodes)",
    "K3": "enum lemma `X.ofNat_ctorIdx` is a range-less node instead of a companion of X (core: 32)",
    "K4": "a private `eq_def` / match `splitter` realized for a public non-exposed definition "
          "(`_private.M.0.f.eq_def`) is a range-less node instead of folding into f (core: 100 eq_def, "
          "205 splitter nodes)",
    "K5": "private auxiliaries of a public declaration (`_private.M.0.f._proof_1`, "
          "`_private.M.0.f.match_1.eq_1`) are transparent instead of folding into f: "
          "nearestExistingPrefix stops at the `_private.M.0` prefix (core: 31,847 of the 34,566 "
          "transparent constants are private auxiliaries whose user-name prefix exists)",
    "K6": "a user declaration whose last component starts with proof_/match_/unsafe_/grind_ "
          "(`Flags.proof_irrel_toy`, core: `proof_irrel`) is treated as auxiliary and becomes "
          "transparent instead of a node",
}


class Checker:
    def __init__(self, label: str):
        self.label = label
        self.cur = "-"
        self.n = 0
        self.fails: list[str] = []
        self.xfails: list[tuple[str, str]] = []
        self.xpasses: list[str] = []
        self.cases: list[str] = []

    def case(self, cid: str, title: str) -> None:
        self.cur = cid
        self.cases.append(f"{cid} {title}")

    def check(self, ok: bool, msg: str, known: str | None = None) -> bool:
        self.n += 1
        tag = f"[{self.cur}] {msg}"
        if known:
            assert known in KNOWN_ISSUES, known
            if ok:
                self.xpasses.append(f"{tag}  (known issue {known} no longer reproduces: update check_toy.py)")
            else:
                self.xfails.append((known, tag))
        elif not ok:
            self.fails.append(tag)
        return ok

    def finish(self) -> bool:
        for k in sorted({k for k, _ in self.xfails}):
            tags = [tag for kk, tag in self.xfails if kk == k]
            print(f"  XFAIL known issue {k} ({len(tags)} checks): {KNOWN_ISSUES[k]}")
            for tag in tags:
                print(f"        {tag}")
        bad = self.fails + self.xpasses
        if bad:
            print(f"FAIL {self.label}: {len(bad)} of {self.n} checks failed")
            for f in bad:
                print(f"  - {f}")
            return False
        print(f"ok   {self.label}: {self.n} checks, {len(self.cases)} cases, {len(self.xfails)} expected failures")
        return True


class Toy:
    """The default-run output, indexed by kernel name; edges kept only for Toy source nodes."""

    def __init__(self, raw: rawcheck.Raw):
        self.raw = raw
        self.toy_mods = [i for i, m in enumerate(raw.modules) if m.get("pkg") == "Toy"]
        tm = set(self.toy_mods)
        self.toy_nodes = [i for i, n in enumerate(raw.nodes) if n.get("m") in tm]
        self.toy_members = [r for r in raw.members if len(r) == 6 and int(r[5]) in tm]
        first = min(self.toy_nodes) if self.toy_nodes else len(raw.nodes)
        self.edges: dict[tuple[str, str], tuple[int, int]] = {}
        self.out_edges: dict[str, dict[str, tuple[int, int]]] = {}
        names = raw.node_names
        for s, t, side, pos in raw.edges():
            if s >= first and raw.nodes[s].get("m") in tm:
                self.edges[(names[s], names[t])] = (side, pos)
                self.out_edges.setdefault(names[s], {})[names[t]] = (side, pos)

    def node(self, name: str):
        i = self.raw.node_id.get(name)
        return None if i is None else self.raw.nodes[i]

    def module(self, name: str):
        i = self.raw.module_id.get(name)
        return None if i is None else self.raw.modules[i]

    def rep_name(self, row) -> str | None:
        ri = int(row[1])
        return None if ri < 0 else self.raw.node_names[ri]


# ---------------------------------------------------------------- per-case assertions

def run_cases(t: Toy, C: Checker) -> None:
    raw = t.raw

    def folds(const, rep, role, rule=None, known=None, unsafe=""):
        row = raw.member.get(const)
        if row is None:
            return C.check(False, f"{const}: not in members.tsv", known)
        got = (t.rep_name(row), row[2], row[3] if rule is not None else None, row[4])
        exp = (rep, role, rule, unsafe)
        return C.check(got == exp, f"{const}: expected (rep, role, rule, unsafe)={exp}, got {got}", known)

    def transparent(const, rule, known=None):
        return folds(const, None, "transparent", rule, known)

    def node(name, kind=None, known=None, **fl):
        n = t.node(name)
        if n is None:
            return C.check(False, f"{name}: expected a node, got {raw.member.get(name)}", known)
        ok = C.check(kind is None or n["kind"] == kind, f"{name}: kind {n['kind']!r}, expected {kind!r}", known)
        for k, v in fl.items():
            ok &= C.check(n["fl"].get(k) == v, f"{name}: fl.{k}={n['fl'].get(k)}, expected {v}", known)
        return ok

    def not_node(name, rep, role=None, known=None):
        row = raw.member.get(name)
        ok = name not in raw.node_id and row is not None and t.rep_name(row) == rep and (role is None or row[2] == role)
        return C.check(ok, f"{name}: expected to fold into {rep}" + (f" as {role}" if role else "")
                       + f", got members row {row}", known)

    def field(name, key, value, known=None):
        n = t.node(name)
        got = None if n is None else n.get(key, "<absent>")
        return C.check(got == value, f"{name}: {key}={got!r}, expected {value!r}", known)

    def parents(name, exp):
        n = t.node(name)
        got = None if n is None else [raw.node_names[p] for p in n.get("parents", [])]
        return C.check(got == exp, f"{name}: parents {got}, expected {exp}")

    def edge(src, dst, side=None, pos=None, known=None):
        e = t.edges.get((src, dst))
        if e is None:
            return C.check(False, f"edge {src} -> {dst} missing", known)
        ok = (side is None or e[0] == side) and (pos is None or e[1] == pos)
        return C.check(ok, f"edge {src} -> {dst}: (side, pos)={e}, expected ({side}, {pos})", known)

    def no_edge(src, dst):
        return C.check((src, dst) not in t.edges, f"unexpected edge {src} -> {dst} {t.edges.get((src, dst))}")

    def n_members(name, k):
        return field(name, "n_members", k)

    # ---- C01 structure
    C.case("C01", "structure: ctor, projections, recursor and companions (Fold.P2)")
    node("Fold.P2", "structure", structure=True, **{"class": False})
    field("Fold.P2", "has_doc", True)
    parents("Fold.P2", [])
    folds("Fold.P2.mk", "Fold.P2", "ctor", "ctor")
    folds("Fold.P2.x", "Fold.P2", "projection", "proj")
    folds("Fold.P2.y", "Fold.P2", "projection", "proj")
    folds("Fold.P2.rec", "Fold.P2", "companion", "rec")
    for c in ("casesOn", "recOn", "noConfusion", "noConfusionType", "ctorIdx"):
        folds(f"Fold.P2.{c}", "Fold.P2", "companion", f"companion:{c}")
    for c in ("injEq", "inj", "sizeOf_spec", "noConfusion"):
        folds(f"Fold.P2.mk.{c}", "Fold.P2", "companion", f"companion:{c}")
    folds("Fold.P2._sizeOf_1", "Fold.P2", "companion", "companion:_sizeOf")
    folds("Fold.P2._sizeOf_inst", "Fold.P2", "companion", "companion:_sizeOf")
    folds("Fold.P2.mk._flat_ctor", "Fold.P2", "aux", "aux:_flat_ctor")
    folds("Fold.P2.y._default", "Fold.P2", "aux", "aux:_default")
    n_members("Fold.P2", 19)
    # value edges of a structure come from its constructor's field types
    edge("Fold.P2", "Nat", side=2, pos=0)

    # ---- C02 extends
    C.case("C02", "structure extends: parents, toParent projection, inherited default (Fold.P3)")
    node("Fold.P3", "structure", structure=True)
    parents("Fold.P3", ["Fold.P2"])
    folds("Fold.P3.toP2", "Fold.P3", "projection", "proj")
    folds("Fold.P3.z", "Fold.P3", "projection", "proj")
    folds("Fold.P3.y._inherited_default", "Fold.P3", "aux", "aux:_inherited_default")
    edge("Fold.P3", "Fold.P2", side=2, pos=0)

    # ---- C03 diamond
    C.case("C03", "diamond extends: non-subobject parent (Fold.D extends B, C)")
    parents("Fold.D", ["Fold.B", "Fold.C"])
    parents("Fold.B", ["Fold.A"])
    folds("Fold.D.toB", "Fold.D", "projection", "proj")
    # v1: found through getStructureParentInfo (formerly by prefix-range, which needs equal ranges)
    folds("Fold.D.toC", "Fold.D", "projection", "parent-proj")
    folds("Fold.D.c", "Fold.D", "projection", "proj")
    edge("Fold.D", "Fold.C", side=2)

    # ---- C04 classes and instances
    C.case("C04", "class, class extends, data instances (Fold.Op, Fold.Op2, MyMul)")
    node("Fold.Op", "class", structure=True, **{"class": True})
    parents("Fold.Op", [])
    parents("Fold.Op2", ["Fold.Op"])
    folds("Fold.Op.op", "Fold.Op", "projection", "proj")
    folds("Fold.Op2.toOp", "Fold.Op2", "projection", "proj")
    node("Fold.instOpP2", "instance", instance=True, prop_instance=False)
    edge("Fold.instOpP2", "Fold.Op", side=3, pos=0)
    edge("Fold.instOpP2", "Fold.P2", side=3)
    node("MyMul", "class", **{"class": True})
    folds("MyMul.mul_assoc", "MyMul", "projection", "proj")
    node("instMyMulPt", "instance", instance=True, prop_instance=False)
    folds("instMyMulPt._proof_2", "instMyMulPt", "aux", "aux:_proof_")

    # ---- C05 Prop instance
    C.case("C05", "Prop-valued instance is a theorem: prop_instance (Fold.isGoodZero)")
    node("Fold.IsGood", "class", **{"class": True})
    node("Fold.isGoodZero", "instance", instance=True, prop_instance=True)
    edge("Fold.isGoodZero", "Fold.IsGood", side=3, pos=0)

    # ---- C06 inductive
    C.case("C06", "inductive: constructors, recursor, below/brecOn/casesOn/noConfusion/ctorIdx (Fold.Tree)")
    node("Fold.Tree", "inductive", structure=False, **{"class": False})
    for c in ("leaf", "node"):
        folds(f"Fold.Tree.{c}", "Fold.Tree", "ctor", "ctor")
    folds("Fold.Tree.rec", "Fold.Tree", "companion", "rec")
    for c in ("below", "brecOn", "casesOn", "recOn", "noConfusion", "noConfusionType", "ctorIdx",
              "ctorElim", "ctorElimType"):
        folds(f"Fold.Tree.{c}", "Fold.Tree", "companion", f"companion:{c}")
    for c in ("injEq", "inj", "elim", "sizeOf_spec"):
        folds(f"Fold.Tree.node.{c}", "Fold.Tree", "companion", f"companion:{c}")
    folds("Fold.Tree.leaf.elim", "Fold.Tree", "companion", "companion:elim")
    folds("Fold.Tree.ctorIdx._impl", "Fold.Tree", "aux", "aux:_impl", unsafe="unsafe")
    # value edges of an inductive: its constructors' types mention it (self edges are dropped)
    no_edge("Fold.Tree", "Fold.Tree")

    # ---- C07 structural recursion
    C.case("C07", "structural recursion: match_1, _f, _sunfold, _unsafe_rec, eq_N (Fold.Tree.size)")
    node("Fold.Tree.size", "def")
    folds("Fold.Tree.size.match_1", "Fold.Tree.size", "aux", "aux:match_")
    for c, rule in (("_f", "aux:_f"), ("_sunfold", "aux:_sunfold"), ("_unsafe_rec", "aux:_unsafe_rec"),
                    ("eq_1", "aux:eq_"), ("eq_2", "aux:eq_")):
        folds(f"Fold.Tree.size.{c}", "Fold.Tree.size", "aux", rule)
    edge("Fold.Tree.size", "Fold.Tree", side=3, pos=0)
    edge("Fold.Tree.size_pos", "Fold.Tree.size", side=3, pos=0)
    folds("fib.induct", "fib", "aux", "aux:induct")
    folds("fib.eq_1", "fib", "aux", "aux:eq_")

    # ---- C08 nested inductive
    C.case("C08", "nested inductive: rec_1, below_1, brecOn_1, _sizeOf_2 (Fold.Rose)")
    folds("Fold.Rose.rec_1", "Fold.Rose", "companion", "rec")
    folds("Fold.Rose.below_1", "Fold.Rose", "companion", "companion:below_")
    folds("Fold.Rose.brecOn_1", "Fold.Rose", "companion", "companion:brecOn_")
    folds("Fold.Rose._sizeOf_2", "Fold.Rose", "companion", "companion:_sizeOf")
    folds("Fold.Rose.node", "Fold.Rose", "ctor", "ctor")
    edge("Fold.Rose", "List", side=2)

    # ---- C09 mutual inductive
    C.case("C09", "mutual inductive predicates (Fold.Even, Fold.Odd)")
    node("Fold.Even", "inductive")
    node("Fold.Odd", "inductive")
    folds("Fold.Even.zero", "Fold.Even", "ctor", "ctor")
    folds("Fold.Odd.succ", "Fold.Odd", "ctor", "ctor")
    folds("Fold.Even.rec", "Fold.Even", "companion", "rec")
    folds("Fold.Odd.rec", "Fold.Odd", "companion", "rec")
    folds("Fold.Even.below", "Fold.Even", "companion", "companion:below")
    folds("Fold.Even.brecOn", "Fold.Even", "companion", "companion:brecOn")
    # constructors of the auxiliary `below` inductive resolve through it to Even
    folds("Fold.Even.below.zero", "Fold.Even", "ctor", "ctor")
    edge("Fold.Even", "Fold.Odd", side=2)
    edge("Fold.Odd", "Fold.Even", side=2)

    # ---- C10 match_
    C.case("C10", "match_ auxiliary (Fold.isZero.match_1)")
    folds("Fold.isZero.match_1", "Fold.isZero", "aux", "aux:match_")
    n_members("Fold.isZero", 3)  # + Fold.isZero.eq_def, realized in Toy.Flags [C43]

    # ---- C11 proof_
    C.case("C11", "proof_ auxiliaries: folded when public, transparent (pass-through) when private")
    folds("Fold.first._proof_2", "Fold.first", "aux", "aux:_proof_")
    folds("Flags.double_eq._proof_1_1", "Flags.double_eq", "aux", "aux:_proof_")
    transparent("_private.Toy.Fold.0.Fold.first._proof_1", "aux:_proof_")
    not_node("_private.Toy.Fold.0.Fold.first._proof_1", "Fold.first", known="K5")
    not_node("_private.Toy.Basic.0.fib_pos._proof_1_2", "fib_pos", known="K5")
    # the omega proof lives in the transparent private auxiliary: its deps pass through to `first`
    edge("Fold.first", "Lean.Omega.LinearCombo", side=2)
    edge("fib_pos", "Lean.Omega.LinearCombo", side=2)

    # ---- C12 well-founded recursion
    C.case("C12", "well-founded recursion: _unary, eq_def, induct (Fold.gcd')")
    folds("Fold.gcd'._unary", "Fold.gcd'", "aux", "aux:_unary")
    folds("Fold.gcd'._unary._proof_1", "Fold.gcd'", "aux", "aux:_proof_")
    folds("Fold.gcd'.eq_def", "Fold.gcd'", "aux", "aux:eq_def")
    folds("Fold.gcd'._unary.eq_def", "Fold.gcd'", "aux", "aux:eq_def")
    folds("Fold.gcd'.induct", "Fold.gcd'", "aux", "aux:induct")
    folds("Fold.gcd'._unary.induct", "Fold.gcd'", "aux", "aux:internal_prefix")
    folds("Fold.gcd'._unsafe_rec", "Fold.gcd'", "aux", "aux:_unsafe_rec")
    edge("Fold.gcd'", "WellFounded.Nat.fix", side=2, pos=0)
    edge("Fold.gcd'_zero", "Fold.gcd'", side=3, pos=0)
    edge("Fold.gcd'_le", "Fold.gcd'", side=3, pos=0)

    # ---- C13 deriving
    C.case("C13", "deriving handlers: instances are nodes, their bodies fold by prefix-range")
    for inst, body in (("Fold.instDecidableEqColor", "decEq"), ("Fold.instReprColor", "repr"),
                       ("Fold.instBEqColor", "beq"), ("Fold.instHashableColor", "hash"),
                       ("Fold.instOrdDir", "ord"), ("Fold.instReprDir", "repr"),
                       ("instReprPt", "repr"), ("instDecidableEqPt", "decEq")):
        node(inst, "instance", instance=True)
        folds(f"{inst}.{body}", inst, "aux", "prefix-range")
    node("Fold.instInhabitedColor", "instance")
    folds("Fold.instDecidableEqColor.decEq.match_1", "Fold.instDecidableEqColor", "aux", "aux:match_")
    folds("Fold.instDecidableEqColor.decEq._proof_1", "Fold.instDecidableEqColor", "aux", "aux:_proof_")
    folds("Fold.Dir.ofNat", "Fold.Dir", "companion", "companion:ofNat")
    folds("Fold.Dir.north.elim", "Fold.Dir", "companion", "companion:elim")
    transparent("_private.Toy.Fold.0.Fold.instHashableColor.hash.match_1", "aux:match_")
    not_node("Fold.instInhabitedColor.default", "Fold.instInhabitedColor", known="K2")
    not_node("Fold.instInhabitedDir.default", "Fold.instInhabitedDir", known="K2")
    not_node("Fold.Dir.ofNat_ctorIdx", "Fold.Dir", known="K3")

    # ---- C14 partial
    C.case("C14", "partial def: opaque node + _unsafe_rec (Fold.loop)")
    node("Fold.loop", "opaque")
    folds("Fold.loop._unsafe_rec", "Fold.loop", "aux", "aux:_unsafe_rec")

    # ---- C15 meta / notation
    C.case("C15", "meta def and notation helpers")
    node("Fold.metaHelper", "def", meta=True)
    node("Fold.«term⦃_⦄»", "def", meta=True)
    transparent("Fold.«_aux_Toy_Fold___macroRules_Fold_term⦃_⦄_1»", "aux:_aux_")
    transparent("Fold._aux_Toy_Fold___unexpand_Fold_P2_mk_1", "aux:_aux_")
    node("Fold.viaNotation", "def", meta=False)
    edge("Fold.viaNotation", "Fold.P2", side=3, pos=0)

    # ---- C16 kinds
    C.case("C16", "kinds: axiom, opaque, unsafe, abbrev")
    node("Fold.toyAxiom", "axiom")
    node("Fold.toyOpaque", "opaque")
    node("Fold.toyUnsafe", "def")
    folds("Fold.toyUnsafe", "Fold.toyUnsafe", "self", "self", unsafe="unsafe")
    node("Fold.NatAlias", "def")
    edge("Fold.NatAlias", "Nat", side=2, pos=0)

    # ---- C17 private
    C.case("C17", "private declarations: kernel names keep _private.<Module>.0, display_name differs")
    a, b = "_private.Toy.Basic.0.helper", "_private.Toy.Priv.0.helper"
    for name, mod in ((a, "Toy.Basic"), (b, "Toy.Priv")):
        node(name, "theorem", private=True)
        field(name, "display_name", "helper")
        field(name, "m", raw.module_id.get(mod))
    C.check(a in raw.node_id and b in raw.node_id and raw.node_id[a] != raw.node_id[b],
            "two private `helper`s are two distinct nodes")
    field("usesPrivHelper", "display_name", "<absent>")
    node("usesPrivHelper", private=False)
    edge("usesPrivHelper", b, side=2, pos=0)
    edge("fib_pos", a, side=2, pos=0)
    node("_private.Toy.Priv.0.privMatch", "def", private=True)
    folds("_private.Toy.Priv.0.privMatch.match_1", "_private.Toy.Priv.0.privMatch", "aux", "aux:match_")
    transparent("_private.Toy.Basic.0.fib.match_1.eq_1", "aux:eq_")
    not_node("_private.Toy.Basic.0.fib.match_1.eq_1", "fib", known="K5")

    # ---- C18 deprecated aliases
    C.case("C18", "@[deprecated] aliases fold into their (final) target with role alias")
    for alias, target in (("Flags.oldName", "Flags.newName"), ("Flags.oldName2", "Flags.newName"),
                          ("Flags.olderName", "Flags.newName"), ("Flags.oldName_pos", "Flags.newName_pos"),
                          ("Flags.myId1", "Flags.myId"), ("Flags.mkP2", "Fold.P2"),
                          ("Pt.add_comm'", "Pt.add_comm")):
        folds(alias, target, "alias", "alias")
    n_members("Flags.newName", 4)
    field("Flags.newName", "dep", None)

    # ---- C19 non-deprecated alias
    C.case("C19", "a non-deprecated alias is NOT folded (Flags.newName_pos_alias)")
    node("Flags.newName_pos_alias", "theorem")
    folds("Flags.newName_pos_alias", "Flags.newName_pos_alias", "self", "self")
    edge("Flags.newName_pos_alias", "Flags.newName_pos", side=2, pos=0)
    edge("Flags.newName_pos_alias", "Flags.newName", side=1, pos=0)

    # ---- C20 deprecation info
    C.case("C20", "dep {to, since}: specialisation stays a node; no-replacement deprecation")
    node("Flags.newName_zero_pos", "theorem")
    field("Flags.newName_zero_pos", "dep", {"to": "Flags.newName_pos", "since": "2026-01-05"})
    field("Flags.gone", "dep", {"to": None, "since": "2025-06-01"})
    field("Flags.newName_pos", "dep", None)

    # ---- C21 simp
    C.case("C21", "simp flag")
    node("Flags.double_eq", "theorem", simp=True)
    node("Flags.add_zero'", "theorem", simp=True)
    node("Pt.add_x", "theorem", simp=True)
    # a `@[simp] def` is unfolded by simp (SimpTheorems.toUnfold, plus `simpDef.eq_1` in the lemma set)
    node("Flags.simpDef", "def", simp=True)
    folds("Flags.simpDef.eq_1", "Flags.simpDef", "aux", "aux:eq_")
    node("Pt.add_comm", "theorem", simp=False)

    # ---- C22 sorry
    C.case("C22", "uses_sorry: direct, in a folded proof member, and through a transparent auxiliary")
    node("Flags.sorried", uses_sorry=True)
    edge("Flags.sorried", "sorryAx", side=2, pos=0)
    node("Flags.uses_sorried", uses_sorry=False)
    edge("Flags.uses_sorried", "Flags.sorried", side=2, pos=0)
    node("Flags.sorryProof", uses_sorry=True)
    node("Flags.sorryInAux", uses_sorry=True)
    folds("Flags.sorryInAux._proof_1", "Flags.sorryInAux", "aux", "aux:_proof_")
    node("Fold.sorryInPrivAux", uses_sorry=True)
    transparent("_private.Toy.Fold.0.Fold.sorryInPrivAux._proof_1", "aux:_proof_")
    node("Flags.newName", uses_sorry=False)
    sorry_nodes = sorted(raw.node_names[i] for i in t.toy_nodes if raw.nodes[i]["fl"]["uses_sorry"])
    C.check(sorry_nodes == ["Flags.sorried", "Flags.sorryInAux", "Flags.sorryProof", "Fold.sorryInPrivAux"],
            f"Toy nodes with uses_sorry: {sorry_nodes}")

    # ---- C23 positions
    C.case("C23", "argument positions: explicit 0, implicit 1, inst-implicit 2")
    edge("Flags.usesImplicit", "Flags.constFn", side=2, pos=0)
    edge("Flags.usesImplicit", "Flags.Marker", side=2, pos=1)
    edge("Flags.usesImplicit", "instOfNatNat", side=2, pos=2)
    edge("Flags.usesImplicit", "OfNat", side=2, pos=0)
    edge("Flags.usesInst", "Flags.getM", side=2, pos=0)
    edge("Flags.usesInst", "Flags.Marker", side=2, pos=0)
    edge("Flags.usesInst", "Flags.instHasMMarker", side=2, pos=2)
    edge("Flags.usesInst", "Nat", side=1, pos=0)
    # through a class projection application `@HasM.m α inst`: the instance argument is pos 2
    edge("Flags.getM", "Flags.HasM", side=3, pos=0)
    pos_seen = Counter(p for (_, p) in t.edges.values())
    C.check(all(pos_seen[k] > 0 for k in (0, 1, 2)) and pos_seen[3] == 0,
            f"Toy edges use pos 0, 1 and 2 and never 3 at the default cap: {dict(pos_seen)}")

    # ---- C24 sides
    C.case("C24", "edge sides: type-only 1, value-only 2, both 3")
    edge("Flags.typeOnly", "Flags.Phantom", side=1, pos=0)
    edge("Flags.typeOnly", "Unit.unit", side=2, pos=0)
    C.check(set(t.out_edges.get("Flags.typeOnly", {})) == {"Flags.Phantom", "Unit.unit"},
            f"Flags.typeOnly edges: {t.out_edges.get('Flags.typeOnly')}")
    edge("Flags.usesImplicit", "Nat", side=3, pos=0)
    side_seen = Counter(s for (s, _) in t.edges.values())
    C.check(all(side_seen[k] > 0 for k in (1, 2, 3)), f"Toy edges use sides 1, 2 and 3: {dict(side_seen)}")

    # ---- C25 docstrings / ranges
    C.case("C25", "has_doc, range and selection range")
    field("Flags.documented", "has_doc", True)
    field("Flags.undocumented", "has_doc", False)
    field("Fold.P2", "has_doc", True)
    field("toyAttr", "has_doc", True)
    field("Flags.documented", "range", [75, 0, 76, 25])
    field("Flags.documented", "sel", [76, 4])
    field("Flags.undocumented", "range", [77, 0, 77, 27])
    field("Flags.undocumented", "sel", [77, 4])

    # ---- C26 doc titles
    C.case("C26", "module doc_title: heading, first sentence, truncation, null")
    titles = {
        "Toy.Fold": "Fold cases: structures, classes and inductives",
        "Toy.Flags": "Flags, deprecation, sorry, and edge side/position cases for atlas-extract.",
        "Toy.Ext": "Environment-extension test (toy v1.5): a custom attribute registered through `initialize`.",
        "Toy.Docs": "Notes on C#",
        "Toy.Basic": None,  # its only module doc comes after the first declaration
        "Toy": None,
    }
    for mod, title in titles.items():
        m = t.module(mod)
        got = None if m is None else m["doc_title"]
        C.check(m is not None and got == title, f"{mod}: doc_title {got!r}, expected {title!r}")
    pt = (t.module("Toy.Priv") or {}).get("doc_title") or ""
    exp_prefix = ("This module doc is a deliberately long first sentence without any heading, written so "
                  "that the extracted doc_title must be cut at one hundred and twenty code points.")
    C.check(len(pt) == 120 and pt.endswith("…") and pt[:119] == exp_prefix[:119],
            f"Toy.Priv: truncated title expected ({len(pt)} code points): {pt!r}")

    # ---- C27 modules and imports
    C.case("C27", "modules.jsonl: ids, pkg, n_const, imports with is_exported/is_meta")
    order = [raw.module_names[i] for i in t.toy_mods]
    C.check(order == ["Toy.Ext", "Toy.Basic", "Toy.Fold", "Toy.Flags", "Toy.Priv", "Toy.Docs", "Toy.Verso",
                      "Toy.VersoHead", "Toy.VersoEdge", "Toy"],
            f"Toy module order {order}")

    def imports(mod):
        m = t.module(mod)
        return [] if m is None else [[raw.module_names[j], e, x] for j, e, x in m["imports"]]
    C.check(imports("Toy.Basic") == [["Init", True, False], ["Init", True, True], ["Toy.Ext", True, True]],
            f"Toy.Basic imports (public meta import Toy.Ext): {imports('Toy.Basic')}")
    C.check(imports("Toy.Ext")[-1] == ["Lean", True, False], f"Toy.Ext imports: {imports('Toy.Ext')}")
    C.check(imports("Toy.Flags")[-1] == ["Toy.Fold", True, False], f"Toy.Flags imports: {imports('Toy.Flags')}")
    C.check([x[0] for x in imports("Toy")[2:]] == ["Toy.Basic", "Toy.Fold", "Toy.Flags", "Toy.Priv", "Toy.Docs",
                                                   "Toy.Verso", "Toy.VersoHead", "Toy.VersoEdge"],
            f"Toy imports: {imports('Toy')}")
    C.check((t.module("Toy") or {}).get("n_const") == 0, "root module Toy has no constants")
    C.check(all(raw.modules[i]["pkg"] == "Toy" for i in t.toy_mods), "pkg of Toy modules")
    C.check((t.module("Init") or {}).get("pkg") == "Init" and (t.module("Lean.Elab") or {}).get("pkg") == "Lean",
            "pkg is the first name component")

    # ---- C28 where
    C.case("C28", "`where` helper is its own node (Fold.outer.inner)")
    node("Fold.outer.inner", "def")
    node("Fold.outer", "def")
    edge("Fold.outer", "Fold.outer.inner", side=2, pos=0)

    # ---- C29 initialize / custom attribute
    C.case("C29", "environment-extension initializers ran: custom attribute module imported")
    node("toyAttr")
    init = [r for r in t.toy_members if r[0].startswith("_private.Toy.Ext.0.initFn._@.Toy.Ext.")]
    C.check(len(init) == 1 and init[0][1:4] == ["-1", "transparent", "aux:macro_scopes"],
            f"the macro-scoped `initialize` helper is transparent with rule aux:macro_scopes: {init}")
    C.check((t.module("Toy.Ext") or {}).get("n_const") == 2, "Toy.Ext has exactly toyAttr and its initFn")

    # ---- C30 / C31 known range-less nodes
    C.case("C30", "private eq_def / splitter of a non-exposed definition (known issue K4)")
    node("Fold.tri", "def")
    edge("Fold.tri_two", "Fold.tri", side=3, pos=0)
    transparent("_private.Toy.Fold.0.Fold.tri.match_1", "aux:match_")
    not_node("_private.Toy.Fold.0.Fold.tri.match_1", "Fold.tri", known="K5")
    not_node("_private.Toy.Fold.0.Fold.tri.eq_def", "Fold.tri", known="K4")
    C.check(t.node("_private.Toy.Fold.0.Fold.tri.match_1.splitter") is None,
            "_private.Toy.Fold.0.Fold.tri.match_1.splitter is not a node", known="K4")
    C.case("C31", "structural-recursion helpers brecOn.go / brecOn.eq (known issue K1)")
    for c in ("Fold.Tree.brecOn.go", "Fold.Tree.brecOn.eq", "Fold.Rose.brecOn.go", "Fold.Rose.brecOn_1.go"):
        not_node(c, c.split(".brecOn")[0], known="K1")

    # ---- C32 aux-looking user names
    C.case("C32", "user declaration named proof_* (known issue K6)")
    node("Flags.proof_irrel_toy", "theorem", known="K6")
    transparent("Flags.proof_irrel_toy", "aux:proof_")

    # ---- C33 every Toy node has a declaration range, except the known range-less ones
    C.case("C33", "every Toy node has a declaration range (range-less nodes are fold gaps)")
    known_rangeless = {
        "Fold.Tree.brecOn.go": "K1", "Fold.Tree.brecOn.eq": "K1", "Fold.Rose.brecOn.go": "K1",
        "Fold.Rose.brecOn.eq": "K1", "Fold.Rose.brecOn_1.go": "K1", "Fold.Rose.brecOn_1.eq": "K1",
        "Fold.instInhabitedColor.default": "K2", "Fold.instInhabitedDir.default": "K2",
        "Fold.Dir.ofNat_ctorIdx": "K3",
        "_private.Toy.Fold.0.Fold.tri.eq_def": "K4", "_private.Toy.Fold.0.Fold.tri.match_1.splitter": "K4",
    }
    rangeless = {raw.node_names[i] for i in t.toy_nodes if raw.nodes[i]["range"] is None}
    for name in sorted(rangeless - set(known_rangeless)):
        C.check(False, f"{name}: node without a declaration range (new fold gap?)")
    for name, k in sorted(known_rangeless.items()):
        C.check(name not in rangeless, f"{name}: node without a declaration range", known=k)

    # ---- C35 documented / attributed diamonds
    C.case("C35", "diamond with a docstring or attribute: toC folds as parent-proj, structure -> parent edge")
    for st in ("Fold.E", "Fold.F"):
        parents(st, ["Fold.B", "Fold.C"])
        folds(f"{st}.toC", st, "projection", "parent-proj")
        folds(f"{st}.toB", st, "projection", "proj")
        edge(st, "Fold.C", side=2, pos=0)
        edge(st, "Fold.B", side=2, pos=0)
    node("Fold.CR", "class")
    parents("Fold.CR", ["Fold.SR2", "Fold.SR3"])
    folds("Fold.CR.toSR3", "Fold.CR", "projection", "parent-proj")
    edge("Fold.CR", "Fold.SR3", side=2, pos=0)
    node("Fold.F.ext", "theorem")  # @[ext] output is its own declaration

    # ---- C36 human-written names that look like generated companions
    C.case("C36", "human-written ofNat / rec_… / below_… are nodes, not companions")
    node("Fold.Money.ofNat", "def")
    folds("Fold.Money.ofNat", "Fold.Money.ofNat", "self", "self")
    field("Fold.Money.ofNat", "has_doc", True)
    edge("Fold.Money.ofNat", "HMul", side=2, pos=0)
    edge("Fold.Money.ofNat_cents", "Fold.Money.ofNat", side=3, pos=0)
    no_edge("Fold.Money", "HMul")
    for name in ("Fold.Tree.rec_leaf", "Fold.Tree.below_trivial"):
        node(name, "theorem")
    folds("Fold.Dir.ofNat", "Fold.Dir", "companion", "companion:ofNat")  # generated: no range of its own

    # ---- C37 shared auxiliaries
    C.case("C37", "reused matchers / _proof_: no false edge to the first user, real deps pass through")
    folds("Flags.f1.match_1", "Flags.f1", "aux", "aux:match_")
    C.check(not any(r[0].startswith("Flags.f2.match_") for r in t.toy_members), "f2 reuses f1.match_1")
    no_edge("Flags.f2", "Flags.f1")
    C.check(t.out_edges.get("Flags.f2") == t.out_edges.get("Flags.f1"),
            f"f1 and f2 have the same edges: {t.out_edges.get('Flags.f1')} vs {t.out_edges.get('Flags.f2')}")
    folds("Flags.g1._proof_1", "Flags.g1", "aux", "aux:_proof_")
    C.check(not any(r[0].startswith("Flags.g2._proof_") for r in t.toy_members), "g2 reuses g1._proof_1")
    no_edge("Flags.g2", "Flags.g1")
    edge("Flags.g2", "of_decide_eq_true", side=2)
    C.check(set(t.out_edges.get("Flags.g2", {})) == set(t.out_edges.get("Flags.g1", {})),
            "g1 and g2 have the same edge targets (the omega proof's dependencies)")
    # a simp-preprocessed `_simp_` lemma of another declaration (u2's proof uses `u1._simp_1`, made
    # from `le_newName`) passes through to what it was made from
    folds("Flags.u1._simp_1", "Flags.u1", "aux", "aux:_simp_")
    C.check(not any(r[0].startswith("Flags.u2._simp_") for r in t.toy_members), "u2 reuses u1._simp_1")
    edge("Flags.u2", "Flags.le_newName", side=2, pos=0)
    no_edge("Flags.u2", "Flags.u1")
    # theorems elaborate separately: t1 and t2 each have their own `_simp_` lemma
    edge("Flags.t2", "Flags.le_newName", side=2, pos=0)
    no_edge("Flags.t2", "Flags.t1")
    # a `_simp_` lemma whose value uses its own prefix stands for that declaration
    edge("Flags.newName_add_use", "Nat.add_left_cancel_iff", side=2, pos=0)
    no_edge("Flags.newName_add_use", "propext")

    # ---- C38 members whose values are not dependencies
    C.case("C38", "autoParam / notation helpers and unsafe members fold but add no edges")
    folds("Fold.Pos.pos._autoParam", "Fold.Pos", "aux", "aux:_autoParam")
    folds("Fold.P3.«_aux_Toy_Fold___macroRules_Fold_P3_term⟪_⟫_1»", "Fold.P3", "aux", "aux:_aux_")
    for st in ("Fold.Pos", "Fold.P3"):
        syn = sorted(d for d in t.out_edges.get(st, {}) if d.startswith(("Lean.Syntax", "Lean.Name", "Lean.SourceInfo", "Array")))
        C.check(not syn, f"{st}: no edges into Syntax construction: {syn}")
    edge("Fold.Pos", "autoParam", side=2)  # the field type itself is `autoParam (0 < n) _`
    no_edge("Fold.Tree", "getObjTagNat")
    no_edge("Fold.Dir", "getObjTagNat")

    # ---- C39 reserved-name members: statement only
    C.case("C39", "equation lemmas / induct contribute their statement, not their proof")
    no_edge("fib", "Eq.mpr")
    no_edge("Fold.gcd'", "WellFounded.Nat.fix_eq")
    edge("Flags.simpDef", "Eq", side=2, pos=0)  # the statement of simpDef.eq_1

    # ---- C40 Prop instance declared with def
    C.case("C40", "a Prop-valued instance declared with def is a prop_instance")
    node("Fold.nonemptyMoney", "instance", instance=True, prop_instance=True)
    node("Fold.instOpP2", "instance", prop_instance=False)

    # ---- C41 simp variants
    C.case("C41", "simp flag for @[simp ←] and @[simp↓]")
    node("Flags.newName_eq", "theorem", simp=True)
    node("Flags.newName_zero", "theorem", simp=True)
    folds("Flags.newName_eq._simp_1", "Flags.newName_eq", "aux", "aux:_simp_")

    # ---- C42 scoped instances / simp lemmas
    C.case("C42", "scoped instance / scoped simp")
    node("Flags.instHasMPhantom", "instance", instance=True)
    node("Flags.plainHasM", "instance", instance=True)
    node("Flags.newName_one", "theorem", simp=True)
    node("Flags.newName_two", "theorem", simp=True)

    # ---- C43 cross-module members
    C.case("C43", "a member realized in a later module folds but contributes no dependencies")
    row = raw.member.get("Fold.isZero.eq_def")
    C.check(row is not None and t.rep_name(row) == "Fold.isZero" and raw.module_names[int(row[5])] == "Toy.Flags",
            f"Fold.isZero.eq_def folds into Fold.isZero and is listed in Toy.Flags: {row}")
    C.check(set(t.out_edges.get("Fold.isZero", {})) == set(t.out_edges.get("Flags.f1", {})),
            f"Fold.isZero has the same edges as the identical Flags.f1: {t.out_edges.get('Fold.isZero')}")
    edge("Flags.isZero_zero", "Fold.isZero", side=3, pos=0)

    # ---- C44 Verso module docs
    C.case("C44", "doc_title from Verso module docs (set_option doc.verso true)")
    for mod, title in {
        "Toy.Verso": "Verso module docs keep emphasis text, `code` and link text in titles.",
        "Toy.VersoHead": "Verso notes on `List.map` and $x^2$",
        "Toy.VersoEdge": "Verso edge title",
    }.items():
        m = t.module(mod)
        got = None if m is None else m["doc_title"]
        C.check(m is not None and got == title, f"{mod}: doc_title {got!r}, expected {title!r}")

    # ---- C34 unit.json
    C.case("C34", "unit.json metadata, deps from ATLAS_MANIFEST, counts")
    u = raw.unit
    toolchain = TOY_TOOLCHAIN_FILE.read_text().strip().split(":")[-1].lstrip("v")
    for k, v in RUN_META.items():
        C.check(u.get(k) == v, f"unit.{k}={u.get(k)!r}, expected {v!r} (ATLAS_{k.upper()})")
    C.check(u.get("deps") == EXPECTED_DEPS, f"unit.deps={u.get('deps')}")
    for k, v in (("schema", "atlas-raw/1"), ("toolchain", toolchain), ("roots", ["Toy"]),
                 ("olean_level", "private"), ("edges_mode", "all"), ("subterm_cap", 1000000),
                 ("max_depth", 10000)):
        C.check(u.get(k) == v, f"unit.{k}={u.get(k)!r}, expected {v!r}")
    c = u.get("counts", {})
    C.check(u.get("sanity", {}).get("ok") is True and u["sanity"].get("threshold") == 1000
            and u["sanity"].get("checked") is True, f"unit.sanity={u.get('sanity')}")
    C.check(c.get("axioms") == sum(1 for n in raw.nodes if n["kind"] == "axiom"),
            f"counts.axioms={c.get('axioms')} equals the number of axiom nodes")
    C.check(c.get("capped_nodes") == 0 and c.get("capped_transparent") == 0, "nothing hits the default cap")
    C.check(c.get("roles", {}).get("alias", 0) >= 7, f"aliases counted: {c.get('roles')}")
    C.check(len(t.toy_members) == sum(raw.modules[i]["n_const"] for i in t.toy_mods), "Toy n_const sums")


# ---------------------------------------------------------------- snapshot

def snapshot(t: Toy) -> dict[str, str]:
    raw = t.raw
    names, mnames = raw.node_names, raw.module_names
    mods = []
    for i in t.toy_mods:
        m = dict(raw.modules[i])
        m.pop("i")
        m["imports"] = [[mnames[j], e, x] for j, e, x in m["imports"]]
        mods.append(m)
    mods.sort(key=lambda m: m["name"])
    nodes = []
    for i in t.toy_nodes:
        n = {k: v for k, v in raw.nodes[i].items() if k != "i"}
        n["m"] = mnames[n["m"]]
        if "parents" in n:
            n["parents"] = [names[p] for p in n["parents"]]
        n["fl"] = dict(n["fl"])
        nodes.append(n)
    nodes.sort(key=lambda n: n["name"])
    members = sorted([r[0], t.rep_name(r) or "-", r[2], r[3], r[4], mnames[int(r[5])]] for r in t.toy_members)
    edges = sorted([s, d, str(side), str(pos)] for (s, d), (side, pos) in t.edges.items())
    unit = rawcheck.normalise_unit(raw.unit)
    unit.pop("slowest", None)  # subterm counts depend on olean sharing; checked structurally instead
    counts = {
        "modules": len(t.toy_mods),
        "nodes": len(nodes),
        "constants": len(members),
        "edges": len(edges),
        "roles": dict(sorted(Counter(r[2] for r in members).items())),
        "rules": dict(sorted(Counter(f"{r[2]} {r[3]}" for r in members).items())),
        "kinds": dict(sorted(Counter(n["kind"] for n in nodes).items())),
        "edges_side": dict(sorted(Counter(e[2] for e in edges).items())),
        "edges_pos": dict(sorted(Counter(e[3] for e in edges).items())),
        "flags": {k: sum(1 for n in nodes if n["fl"][k]) for k in rawcheck.FLAG_KEYS},
    }

    def jl(rows):
        return "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows)

    def tsv(rows):
        return "".join("\t".join(r) + "\n" for r in rows)
    return {
        "modules.jsonl": jl(mods),
        "nodes.jsonl": jl(nodes),
        "members.tsv": tsv(members),
        "edges.tsv": tsv(edges),
        "unit.json": json.dumps(unit, indent=1, sort_keys=True, ensure_ascii=False) + "\n",
        "toy_counts.json": json.dumps(counts, indent=1, ensure_ascii=False) + "\n",
    }


def compare_snapshot(snap: dict[str, str], expected: Path, C: Checker) -> None:
    C.case("SNAP", f"golden snapshot {expected}")
    if not expected.is_dir():
        C.check(False, f"no snapshot at {expected}; create it with: check_toy.py OUT --update")
        return
    for f in SNAPSHOT_FILES:
        p = expected / f
        old = p.read_text(encoding="utf-8") if p.exists() else ""
        if old == snap[f]:
            C.check(True, f)
            continue
        diff = list(difflib.unified_diff(old.splitlines(), snap[f].splitlines(),
                                         f"expected/toy/{f}", f"actual/{f}", lineterm="", n=1))
        shown = diff[:80]
        C.check(False, f"{f} differs from the snapshot ({sum(1 for d in diff if d[:1] in '+-')} changed lines):\n"
                       + "\n".join("      " + d for d in shown)
                       + ("\n      ..." if len(diff) > len(shown) else "")
                       + "\n    if the change is intended, run check_toy.py OUT --update and review the diff")


def write_snapshot(snap: dict[str, str], expected: Path) -> None:
    expected.mkdir(parents=True, exist_ok=True)
    for f in SNAPSHOT_FILES:
        (expected / f).write_text(snap[f], encoding="utf-8")
    print(f"wrote {len(SNAPSHOT_FILES)} snapshot files to {expected}")


# ---------------------------------------------------------------- variant runs

def edge_map(raw: rawcheck.Raw) -> dict[int, tuple[int, int]]:
    n = len(raw.nodes)
    return {s * n + t: (side, pos) for s, t, side, pos in raw.edges()}


def check_same_graph_files(full: rawcheck.Raw, other: rawcheck.Raw, C: Checker, drop_flag: str | None = None) -> None:
    C.check(rawcheck._same_bytes(full.dir / "members.tsv", other.dir / "members.tsv"), "members.tsv identical to the default run")
    C.check(rawcheck._same_bytes(full.dir / "modules.jsonl", other.dir / "modules.jsonl"), "modules.jsonl identical to the default run")
    diff = []
    for a, b in zip(full.nodes, other.nodes):
        a, b = dict(a), dict(b)
        a["fl"], b["fl"] = dict(a["fl"]), dict(b["fl"])
        if drop_flag:
            a["fl"].pop(drop_flag)
            b["fl"].pop(drop_flag)
        if a != b:
            diff.append(a["name"])
    C.check(len(full.nodes) == len(other.nodes) and not diff,
            f"nodes.jsonl equal to the default run{' except fl.' + drop_flag if drop_flag else ''}: {diff[:5]}")


def check_type_mode(out: rawcheck.Raw, full: rawcheck.Raw, C: Checker) -> None:
    C.case("TYPE", "ATLAS_EDGES=type: statement edges only")
    C.check(out.unit.get("edges_mode") == "type", f"edges_mode={out.unit.get('edges_mode')}")
    san = out.unit.get("sanity", {})
    C.check(san.get("checked") is False and san.get("ok") is True,
            f"the value-less-theorem sanity check does not apply to statement-only runs: {san}")
    check_same_graph_files(full, out, C, drop_flag="uses_sorry")
    fe, te = edge_map(full), edge_map(out)
    want = {k for k, (side, _) in fe.items() if side & 1}
    C.check(set(te) == want, f"edge set = side&1 edges of the default run ({len(te)} vs {len(want)}; "
                             f"{len(set(te) - want)} extra, {len(want - set(te))} missing)")
    bad_pos = [k for k, (_, p) in te.items() if k in fe and
               (p != fe[k][1] if fe[k][0] == 1 else p < fe[k][1])]
    C.check(not bad_pos, f"pos equals the default run for type-only edges, and is never stronger for "
                         f"side-3 edges ({len(bad_pos)} violations)")
    sorry = {n["name"] for n in out.nodes if n["fl"]["uses_sorry"]}
    C.check("Flags.sorried" not in sorry and "Flags.sorryProof" not in sorry,
            "uses_sorry reflects the statement only (Flags.sorried, Flags.sorryProof not flagged)")
    n = len(out.nodes)
    ids = out.node_id
    typeonly = {t for k in te if k // n == ids.get("Flags.typeOnly") for t in [out.node_names[k % n]]}
    C.check(typeonly == {"Flags.Phantom"}, f"Flags.typeOnly edges in type mode: {typeonly}")


def check_cap0_mode(out: rawcheck.Raw, full: rawcheck.Raw, C: Checker) -> None:
    C.case("CAP0", "ATLAS_SUBTERM_CAP=0: same edge set and sides, positions fall back to 3")
    C.check(out.unit.get("subterm_cap") == 0, f"subterm_cap={out.unit.get('subterm_cap')}")
    check_same_graph_files(full, out, C)
    fe, ce = edge_map(full), edge_map(out)
    C.check(set(fe) == set(ce), f"edge set identical ({len(ce)} vs {len(fe)})")
    C.check(all(ce[k][0] == fe[k][0] for k in ce if k in fe), "sides identical")
    C.check(all(ce[k][1] >= fe[k][1] for k in ce if k in fe), "positions never stronger than at the default cap")
    c = out.unit.get("counts", {})
    C.check(c.get("capped_nodes", 0) > 0 and c.get("edges_pos", {}).get("other", 0) > 0,
            f"capped_nodes={c.get('capped_nodes')}, pos=3 edges={c.get('edges_pos', {}).get('other')}")
    n, ids = len(out.nodes), out.node_id

    def pos(src, dst):
        return ce.get(ids.get(src, -1) * n + ids.get(dst, -1), (None, None))[1]
    # a bare constant expression needs no expansion, so it keeps its real position
    C.check(pos("Flags.typeOnly", "Flags.Phantom") == 0 and pos("Flags.typeOnly", "Unit.unit") == 0,
            "bare-constant type/value keep pos 0")
    C.check(pos("Flags.usesInst", "Flags.getM") == 3 and pos("Flags.usesInst", "Flags.instHasMMarker") == 3,
            "constants inside an application fall back to pos 3")


def check_exported_mode(out: rawcheck.Raw, C: Checker) -> None:
    C.case("EXPORTED", "ATLAS_LEVEL=exported: proof bodies of module-system files vanish, sanity fails")
    u = out.unit
    C.check(u.get("olean_level") == "exported", f"olean_level={u.get('olean_level')}")
    san = u.get("sanity", {})
    C.check(san.get("ok") is False and san.get("checked") is True
            and san.get("n_value_less_theorems", 0) > san.get("threshold", 0), f"sanity={san}")
    C.check(all(m["doc_title"] is None for m in out.modules), "every doc_title is null")
    C.check(u.get("roots") == ["Toy.Basic", "Toy.Fold"] and "Toy.Ext" in out.module_id,
            f"roots {u.get('roots')} (module-system files only: importing a classic file at the "
            f"exported level is an error)")
    ids = out.node_id
    sides: dict[str, set[int]] = {}
    want = {ids.get("Fold.Tree.size_pos"), ids.get("Fold.isZero")}
    for s, t, side, _ in out.edges():
        if s in want:
            sides.setdefault(out.node_names[s], set()).add(side)
    C.check(sides.get("Fold.Tree.size_pos") == {1},
            f"theorem Fold.Tree.size_pos has statement edges only: sides {sides.get('Fold.Tree.size_pos')}")
    C.check(2 in sides.get("Fold.isZero", set()),
            "exposed definition Fold.isZero keeps its value edges")


# ---------------------------------------------------------------- main

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path, help="atlas-extract output directory of the toy package")
    ap.add_argument("--mode", choices=["default", "type", "cap0", "exported"], default="default")
    ap.add_argument("--full", type=Path, help="default-run output (for --mode type/cap0)")
    ap.add_argument("--expected", type=Path, default=EXPECTED_DIR, help="snapshot directory")
    ap.add_argument("--update", action="store_true", help="rewrite the snapshot from OUT")
    args = ap.parse_args(argv)

    if args.mode in ("type", "cap0") and args.full is None:
        ap.error(f"--mode {args.mode} needs --full DEFAULT_OUT")
    try:
        raw = rawcheck.Raw(args.out)
        full = rawcheck.Raw(args.full) if args.mode in ("type", "cap0") else None
    except rawcheck.CheckFailed as e:
        print(f"FAIL {e}")
        return 1
    except rawcheck.InputError as e:
        print(f"check_toy: {e}", file=sys.stderr)
        return 2
    rep = rawcheck.Report(f"invariants {args.out}")
    try:
        rawcheck.check_invariants(raw, rep)
    except rawcheck.CheckFailed as e:
        rep.check(False, "format", str(e))
    ok = rep.finish()

    C = Checker(f"toy {args.mode} {args.out}")
    if args.mode == "default":
        t = Toy(raw)
        run_cases(t, C)
        snap = snapshot(t)
        if args.update:
            write_snapshot(snap, args.expected)
        else:
            compare_snapshot(snap, args.expected, C)
    elif args.mode == "exported":
        check_exported_mode(raw, C)
    else:
        assert full is not None
        (check_type_mode if args.mode == "type" else check_cap0_mode)(raw, full, C)
    ok &= C.finish()
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
