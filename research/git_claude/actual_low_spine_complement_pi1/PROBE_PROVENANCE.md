# Probe provenance — CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

**Runner.** `build/probes/probe.py`:
- the same `lean` and `LEAN_PATH` as `environment/environment.json`;
- a self-watchdog: default 240 s (`PROBE_TIMEOUT` raised it to 300 s for the larger runs) and 6 GiB;
- no receipts. Every run is archived before it starts.

**Environment.** Run 001 and the freeze builds (`Target-001`/`Raw-001`, commit `5edbad90b`) used own objects + the
claude `actual_three_stage_meridian` LEAN_PATH verbatim. From run 002 on, the root-lineage directories were APPENDED:
root `3b361e753`'s committed path plus my `actual_positive_ray_open` objects. This was done after targeted byte checks:
- the 568-module non-Mathlib import closure of `PositiveRayOpen` resolves to identical bytes;
- the claude Mathlib overlay (3987 oleans) is identical to stable435.

`Target-002`/`Raw-002` are rebuilds of the unchanged frozen sources under this final environment, so every final receipt
shares one environment.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | Draft Target. The official Target is byte-identical. |
| 002-A | exit 1 | `Quotient.exact` was applied to a `FundamentalGroup` equality. It now goes through `congrArg toPath` first. |
| 003-A | exit 0 | Generic path-level criteria and nonemptiness. |
| 004-C | exit 1 (265 s) | `Nonempty.symm` dot-notation; unopened `square_boundary_homotopic`; `explicitAttachMap_mem_boundary _ _ _ a` HO-unification heartbeat timeout (explicit arguments fix it, as in 7dd3b6a1a); `rayHomeo_one` arguments. |
| 005-C | exit 0 | Ray homeomorphism, push, root/child overlap on the positive boundary. |
| 006-C | exit 1 (243 s) | `isDefEq` timeout on one composite continuity `exact`, split into named steps. `Plane` was unopened. |
| 007-C | exit 1 | Norm rewrite on `(z, w).2`. |
| 008-C | exit 0 | Deformation, Y-preservation (tube-base saturation), collar exit. |
| 009-C | exit 1 | `Path.map_symm` direction. |
| 010-C | exit 0 | Both reduction theorems. |
| 011-C | exit 1 | The `t = 1` cylinder case was written circuitously; it was replaced by `attachCylinder_one` plus `rootVertex_unique`. |
| 012-C | exit 0 | Collar-free spine characterization. |
| 013-LowSpineCollar | exit 0 | Source module. `LowSpineCollar-001` is byte-identical. |
| 014-LowSpinePi1 | exit 0 | First milestone (`LowSpinePi1-001`). |
| 015-GateProbe | exit 1 | The gate correctly rejected the missing `attachCylinder_one` use: the collar-free law was not yet in the milestone closure. |
| 016-LowSpinePi1 | exit 0 | Milestone extended with the collar-free law. `LowSpinePi1-002` is byte-identical. |
| 017-GateProbe | exit 0 | The generated gate. `GateLowSpinePi1-001` is byte-identical. |


## Milestone 2 (surjectivity): runs 018–039

| run | result | what failed / changed |
|---|---|---|
| 018-P | exit 1 | Generic pushoff: `rfl` on a non-variable range equation; `▸` across `v ∘ castSucc`; deprecated `dif_pos`/`dif_neg`. |
| 019-P | exit 0 | `path_pushoff` (Lebesgue subdivision, induction over `Path.concat`, whiskers). |
| 020-P | exit 1 | Missing normed-space/contractibility imports. |
| 021-P | exit 1 | `Path.Homotopic.map` wants a `C(_, _)`, not a continuity proof. |
| 022-P | exit 0 | Flat pieces give good neighbourhoods and whiskers; two unused `change` lints. |
| 023-P | exit 0, 0 warnings | Lints removed. `PathPushoff-001` is byte-identical. |
| 024-Q | exit 1 | A leftover `rfl` after `rw` closed the goal; deprecated `if_true`/`if_false`/`push_neg`. |
| 025-Q | exit 0 | `outside_core_iff`, `local_core_iff`, outside/local chart cores. |
| 026-Q | exit 0 | Seam chart core (`finiteSeamMap_low`/`_high`), `chartCore`. |
| 027-Q | exit 1 | `linarith` did not see through `let`-bound bounds in `exists_off_axes`. They were replaced by named equalities. |
| 028-Q | exit 0 | Connectivity/density helpers (2 deprecation lints). |
| 029-Q | exit 0 | Interior-chart flat pieces (deprecation lints). |
| 030-Q | exit 0 | Outer-band flat pieces at the core boundary circle. |
| 031-Q | exit 0 | `core_flatPiece`, `block_path_pushoff` ((P-S)); one deprecation lint. |
| 032-Q | exit 0, 0 warnings | Final block module. `BlockFlatPieces-001` is byte-identical. |
| 033-R | exit 0 | `explicit_open_tube` (canonical `interiorBoundaryTube` openness + `diskScale`). |
| 034-R | exit 1 (42 s) | Unopened `positiveRay`; untyped binder in the finite union; untyped anonymous constructor. |
| 035-R | exit 1 | `apply hxZ` on a non-`False` goal. It became `(hxZ (show _ ∈ Z from _)).elim`. |
| 036-R | exit 0 | (P-N) `childPiece_open`. |
| 037-R | exit 0, 0 warnings | Transported pieces, `collarSurjObligation_holds`, `lowSpineSurjectivityTarget_holds`. `CollarSurjectivity-001` is byte-identical. |
| 038-LowSpinePi1 | exit 0 | Milestone 2. `LowSpinePi1-003` is byte-identical. |
| 039-GateProbe | exit 0 | Gate revision 2. `GateLowSpinePi1-002` is byte-identical. |

No run was deleted.
