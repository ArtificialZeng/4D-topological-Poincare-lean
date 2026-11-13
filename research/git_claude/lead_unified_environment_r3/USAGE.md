# USAGE — unified environment revision 3

Configuration: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_unified_environment_r3/environment/unified_r3.json`
(LEAN_PATH = this scope's `objects/` : `union_r3/`). `union_r3` is a per-module symlink union. Keep the supplier scopes it points to available,
because the environment is not a self-contained archive. Selections: `environment/module_selections_r3.json`. Differences from R2: `CONFLICTS_R3.md`.

Probe (from this scope; source and config must lie inside the scope; archived under `dev/probe/runs/NNN-<stem>/`; 240 s / 8 GiB):

```sh
python3 dev/probe/run.py dev/probe/X.lean --environment environment/unified_r3.json
```

To base a new scope on R3, follow the R2 recipe (`…/lead_unified_environment_r2/environment/USAGE.md`) with `base_scope` set to this scope,
`base_file = base_scope/'environment/unified_r3.json'`, and `LEAN_PATH = <new>/objects:<this scope>/union_r3`.
Do not prepend partial `Mathlib`/`DifferentialGeometry` package directories.

Regenerate or verify:

```sh
python3 setup_r3.py          # idempotent; rewrites union_r3 symlinks and environment/{unified_r3,environment,module_selections_r3}.json
python3 check_union_r3.py    # union_r3 vs union_r2: expect 1 changed (PlacementGeometry.olean), 52 added, 0 removed
python3 dev/probe/run.py dev/probe/Item3A.lean --environment environment/unified_r3.json     # roots + dangling scan, exit 0
python3 dev/probe/run.py dev/probe/Item3B.lean --environment environment/unified_r3.json     # beta roots, exit 0
python3 dev/probe/run.py dev/probe/RecheckR3Full.lean --environment environment/unified_r3.json  # kernel re-check, exit 0
python3 sweep_r3.py && python3 report_sweep_r3.py   # ~5 min, two Lean processes at a time
```

Files: `environment/probe_pgA.json` / `probe_pgB.json` (union_r2 with variant A/B overlaid; item-1 comparison only) and
`environment/control_r3_with_pgA.json` (control only) are not for use as bases. `dev/probe/run_legacy_prescaffold.py` is the pre-scaffolded
runner, kept unused.
