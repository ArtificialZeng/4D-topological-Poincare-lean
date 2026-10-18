# Local reproducible checks and dependency preservation

The historical accepted toolchain/cache root is recorded in `coord/LOCAL_ENVIRONMENT.json`.
Do not edit it or any frozen historical cache. Sources in each worktree are real independent
Git checkouts. `tools/lean_check.py` compiles the selected sources FROM ITS OWN WORKTREE into
a new isolated `.lake/collaboration/` directory, using the pinned official Lean. It then
checks every target-owned constant, including generated/private declarations, for transitive
axioms and rejects own axioms, unsafe/partial or implemented-by substitutions. It writes
small tracked source/command/exit/audit evidence under `coord/milestones/<task>/`.

Example for a flat module:

```
python3 tools/lean_check.py --task CL-001 research/git_claude/locally_finite_pasting/LocallyFinitePasting.lean
```

For research imports, supply `--environment path/to/environment.json` whose `LEAN_PATH`
selects the recorded accepted or explicitly provisional dependencies. The driver does not
upgrade their acceptance status. Never report AUTHOR_KERNEL_PASS as independent review.
Do not run old absolute-path verification scripts unmodified: many point at the legacy
source directory and would test the wrong checkout. The new driver rejects target source
paths outside the owning worktree. Its current interface handles unique flat module names;
canonical package imports must retain their original module paths during integration.

A dependency-aware canonical package rebuild needs the actual `../differential-geometry`
source and native packages. They are excluded from Git as nested upstream repositories,
not lost. `coord/audit/existing-repositories.json`, exact HEADs and the binary working-tree
patch preserve provenance. For a fully fresh machine: obtain pinned upstream repositories,
apply the recorded DG compatibility patch, install the pinned official Lean, restore Lake
packages from the committed manifests, then build `stable435/formal`. This requires network
or local bundles and recompilation; a source checkout alone does not contain cached binaries.
On this host all original repositories and complete caches remain available. Do not point
writable `.lake/build` to the other engineer’s outputs. Do not claim the new worktree has
passed `lake build` until it actually has; scoped checks and historical full builds are
reported separately.

The driver also records actual loaded module paths and fresh target object hashes. It does not re-audit or lock all old dependency source/object pairs; that provenance must come from the cited accepted dependency receipts. A scoped author pass is insufficient by itself for canonical integration.
