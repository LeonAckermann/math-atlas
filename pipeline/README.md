# atlas (pipeline)

Python 3.13 package that turns `atlas-extract` output into Parquet snapshots and web bundles
(PLAN.md §6). It is a placeholder until M2. Dependencies are pinned in `uv.lock`.

```bash
uv sync           # create .venv with polars, pyarrow, igraph, numpy, scipy, pyyaml
uv run atlas      # CLI entry point
uv run pytest
```
