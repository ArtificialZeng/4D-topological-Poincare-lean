# Retained-frontier finite-component dispatch environment

PASS: the requested combined imports and existing API checks completed with exit 0 using official Lean 4.35.0. Standard error is empty. This is environment/API verification only; no retained-frontier theorem or mathematical proof was implemented or certified here.

## Reuse

Use this directory's `environment.json` for `lean`, `LEAN_PATH`, and `cwd`. Its complete path value is recorded in that file and is intentionally not reproduced in prose. Reproduce the exact stdin check with:

```sh
python3 /Users/zeng/Lean4D-worktrees/codex/research/git_codex/retained_frontier_finite_dispatch/probe.py 1
```

`API_PROBE.lean.txt` is the literal stdin source. `API-probe-001.json` binds its SHA256, the exact argv, cwd, environment file, driver, stdout, and stderr. No object output or dependency compilation was requested. The successful attempt was 001; no subsequent repair iteration was needed.

## Preserved object selection

The base is `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_closed_compact_component_deletion/environment.json`, the current original-R consumer environment. Its 436 prefixes already include all prefixes from the older boundary environment; no supplementary prefix was necessary.

The new first prefix `dependency_objects` contains only 1588 symbolic links to existing DifferentialGeometry `.olean` files. For each relative module path, the target is the first existing file in the unchanged base prefix order. Existing same-name original-R objects therefore retain priority. Neither an old bank nor any compiled dependency was changed, copied over, rebuilt, or downloaded. No Mathlib tree was merged or hashed. `overlay_manifest.json` records every selected target and the source-environment hashes.

Both formerly conflicting modules resolve to existing objects in the current `actual_selected_critical_slab_fields/dependency_objects` bank:

- `DifferentialGeometry/Topology/Manifold/Homeomorph/Transport.olean`
- `DifferentialGeometry/Topology/PiecewiseLinear/Approximation/Perturbation/SmallPerturbation.olean`

## Checked interfaces and next consumer

`import ActualClosedCompactComponentDeletion`, `import FullLevelTopologicalAtlas`, and `import Mathlib.Topology.Connected.LocallyConnected` succeed together.

`Poincare4D.ActualRegularMiddleLevelBoundary.fullLevelHalfspaceChartedSpace` produces a `ChartedSpace (EuclideanHalfSpace 4) (FullLevel U g c)` from the actual smooth original function and genuine interior/bottom/top regularity. The compiler's exact telescope is retained in stdout. In particular, it does not retain an unused `T2Space P` argument.

`ChartedSpace.locallyConnectedSpace` takes the model and manifold types explicitly: `ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 4) (FullLevel U g c)`. The model's `LocallyConnectedSpace` instance was synthesized successfully. `IsOpen.locallyConnectedSpace`, `IsCompact.of_isClosed_subset`, and `isCompact_iff_compactSpace` were also checked.

The next mathematical producer should derive the full level's local connectedness and compactness from the SAME original R,n; consume DS118's actual retained fiber and its derived clopen property; and return `CompactSpace`, `LocallyConnectedSpace`, and `Finite (ConnectedComponents ...)` for that actual retained subtype. Atlas, clopen, local connectedness, or a finite-components certificate must not be additional final inputs. Reuse Mathlib's existing compact locally connected finite-components instance rather than proving a new generic theorem. This report does not claim that next producer is already proved.

Lean version: Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
