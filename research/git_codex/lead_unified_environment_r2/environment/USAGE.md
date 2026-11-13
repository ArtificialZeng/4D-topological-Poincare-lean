# Basing a new scope on unified R2

Use this immutable base configuration:

`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_unified_environment_r2/environment/unified_r2.json`

It selects a complete per-module union at:

`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_unified_environment_r2/union_r2`

Keep this scope and the external objects referenced by its symlinks available. The environment is not a self-contained archive. Refer to CONFLICTS.md for selected variants and inventory_r2.json for acceptance coverage.

In a new scope authorized by the lead, run the following from that scope. This creates only the new scope's directories, configuration and probe runner; it does not change the base or its suppliers.

```sh
python3 - <<'PY'
import json, shutil
from pathlib import Path
scope = Path.cwd().resolve()
base_scope = Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_unified_environment_r2')
base_file = base_scope / 'environment/unified_r2.json'
config = json.loads(base_file.read_text())
for name in ['environment', 'objects', 'source', 'build', 'dev/probe/runs', 'tmp']:
    (scope / name).mkdir(parents=True, exist_ok=True)
config.update(scope=str(scope), objects=str(scope / 'objects'),
              source_dir=str(scope / 'source'),
              LEAN_PATH=str(scope / 'objects') + ':' + str(base_scope / 'union_r2'),
              max_seconds=240, max_rss_gb=8,
              purpose='Lead-authorized consumer of unified R2',
              base_environment=str(base_file), no_dependency_rebuild=True)
(scope / 'environment/environment.json').write_text(json.dumps(config, indent=2) + '\n')
shutil.copyfile(base_scope / 'dev/probe/run.py', scope / 'dev/probe/run.py')
(scope / 'dev/probe/Smoke.lean').write_text(
    'import TopChunkTarget\nimport OneChunkTarget\n'
    'import RelativeCancellationAssemblyTarget\nimport CompactBlockStageCore\n')
PY
python3 dev/probe/run.py dev/probe/Smoke.lean --environment environment/environment.json
```

The copied runner derives its root from its own location. Always pass the new local environment explicitly as above. It retains source/configuration snapshots, a log and a receipt under the new scope's dev/probe/runs; it enforces Lean 4.35.0, 240 seconds and 8 GiB RSS. All probe input/configuration paths must be inside the new scope. The runner performs no module rebuild and produces no .olean.

For proof work, use the new scope's authorized build runner, its own source and objects directories, and this configuration. Preserve the pinned `lean` value. Do not rebuild suppliers merely to import them. Prepending a directory containing a partial `Mathlib` or `DifferentialGeometry` package hides the complete package behind it: Lean selects the first package directory and does not fall through per module. If a package module must change under a separate authorization, materialize a complete local per-file overlay with explicit variant selections.

To repeat the R2 validation from this existing scope:

```sh
python3 dev/probe/run.py dev/probe/CrossA.lean
python3 dev/probe/run.py dev/probe/CrossB.lean
python3 dev/probe/run.py dev/probe/CrossC.lean
python3 dev/probe/run.py dev/probe/CrossD.lean
python3 sweep_r2.py
python3 report_r2.py
```

These commands retain new attempt receipts. `sweep_r2.py` uses the frozen inventory, runs at most two Lean processes concurrently, and preserves the predecessor's explicit constant-closure walk. An import-only smoke test does not replace that closure check. To extend coverage, first refresh inventory_r2.json and regenerate with setup_r2.py, then rerun the four imports and all affected roots. Updating this published base requires the lead's assigned scope authorization.
