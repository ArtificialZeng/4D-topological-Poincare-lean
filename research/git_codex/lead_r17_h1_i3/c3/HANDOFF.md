# HANDOFF — LEAD-R17-H1-I3 Continuation 4 (`c3` scope, CLOSED)

Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r17_h1_i3/c3`
Prefix: `I3W`; namespace: `Poincare4D.H1.Handle.I3W`.
T1 attack report (from c3): [`TRUTH.md`](TRUTH.md).

## 1. Status and Gate Roots (PROVED, official exit 0)

Main target `i3GeometryW R`: **CLOSED** (**I3 open leaves: 1 → 0**).
The 13 modules accepted in `AcceptR17I3LeafR3` were left completely untouched (verified by SHA-256); 11 closing modules were added and officially built with `exit_code = 0`, closing `LinkedHalfCutUpdateLeafR3` and `i3GeometryW` unconditionally on arbitrary `R : OriginalRealization U`.

### Primary Closing Gate Roots (T2 — no hypothesis beyond `R`)
- **`Poincare4D.H1.Handle.I3W.linkedHalfCutUpdateLeafR3_holds`** (`I3WConclusion`, `build/I3WConclusion-001.json`, exit 0)
  - Exact type: `∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U), Poincare4D.H1.Handle.I3W.LinkedHalfCutUpdateLeafR3 R`
  - Axioms: `[propext, Classical.choice, Quot.sound]`
- **`Poincare4D.H1.Handle.I3W.i3GeometryW_holds`** (`I3WConclusion`, `build/I3WConclusion-001.json`, exit 0)
  - Exact type: `∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U), Poincare4D.H1.Handle.i3GeometryW R`
  - Axioms: `[propext, Classical.choice, Quot.sound]`

### All 24 Official Modules in `source/` (all ≤ 294 lines, exit 0, SHA-verified)

#### Accepted in `AcceptR17I3LeafR3` (13 modules, untouched)
| Module | Lines | Official Receipt | Exit | Key Exports |
|---|---:|---|---:|---|
| `I3WCocoreRetract` | 241 | `build/I3WCocoreRetract-001.json` | 0 | `halfCocore_frontier_setRetract`, `trace_subset_band_of_frontier`, `frontier_subset_band_of_outside` |
| `I3WTraceRetract` | 167 | `build/I3WTraceRetract-001.json` | 0 | `half_trace_setRetract_to_frontier`, `half_attach_compl_setRetract` |
| `I3WAttackPatch` | 163 | `build/I3WAttackPatch-002.json` | 0 | `attachHalfPatch_isEmpty`, `halfPatchCircleLeaf_conflicts_with_outward_cut` |
| `I3WAttackR2` | 183 | `build/I3WAttackR2-001.json` | 0 | `linkedHalfCutUpdateLeafR2_conflicts_with_missing_opposite_band` |
| `I3WReductionR3` | 190 | `build/I3WReductionR3-001.json` | 0 | `LinkedHalfCutUpdateLeafR3`, `i3GeometryW_of_linked_half_cut_updateR3`, `actual_initial_singleton_supplies_cutR3`, `linked_half_updateR3_yields_state` |
| `I3WCarrierCap` | 273 | `build/I3WCarrierCap-001.json` | 0 | `boundaryCutR2_schoenflies`, `boundaryCutR2_curved_is_component` |
| `I3WIsolatedHalf` | 202 | `build/I3WIsolatedHalf-001.json` | 0 | `boundaryCutR2_carrier_side`, `isolated_half_exchange_R3` |
| `I3WContourObstacles` | 219 | `build/I3WContourObstacles-001.json` | 0 | `cover_component_in_compact_interior`, `cover_surviving_contours_in_compact_interior` |
| `I3WOuterSideAux` | 282 | `build/I3WOuterSideAux-001.json` | 0 | `boundaryCutR2_outer_side_curved_interior`, `boundaryCutR2_outer_side_edge_open` |
| `I3WOuterSide` | 276 | `build/I3WOuterSide-001.json` | 0 | `boundaryCutR2_outer_opposite_side` |
| `I3WSharpMove1` | 160 | `build/I3WSharpMove1-001.json` | 0 | `oppSide`, `isolated_half_exchange_R3_sharp`, `half_result_boundary_mark` |
| `I3WShiftArith` | 203 | `build/I3WShiftArith-001.json` | 0 | `shiftCenter`, `shiftRadius`, `shiftRadius_bounds`, `shift_homotopy_bounds` |
| `I3WCoreRetract` | 120 | `build/I3WCoreRetract-001.json` | 0 | `coreSideClosed`, `half_coreSideClosed_retract` |

#### Closing Chain Added in Continuation 4 (11 modules, all official exit 0)
| Module | Lines | Official Receipt | Exit | Key Exports |
|---|---:|---|---:|---|
| `I3WShiftedDisk` | 286 | `build/I3WShiftedDisk-001.json` | 0 | `half_result_shifted_patch` |
| `I3WMove2Circle` | 223 | `build/I3WMove2Circle-001.json` | 0 | `move2_avoiding_circle` |
| `I3WCollarNull` | 271 | `build/I3WCollarNull-001.json` | 0 | `push_sphere_nullhomotopy_to_interior`, `collar_push_nullhomotopy` |
| `I3WSignedRadial` | 140 | `build/I3WSignedRadial-001.json` | 0 | `signed_radial_candidate` |
| `I3WSignedCollar` | 251 | `build/I3WSignedCollar-001.json` | 0 | `signed_collar_seed` |
| `I3WSignedSite` | 251 | `build/I3WSignedSite-001.json` | 0 | `interiorSite_avoiding_disks` |
| `I3WArcCancel` | 197 | `build/I3WArcCancel-001.json` | 0 | `arc_cancelled_of_circle_filling` |
| `I3WMove2Exchange` | 236 | `build/I3WMove2Exchange-001.json` | 0 | `isolated_move2_exchange` |
| `I3WPatchCont` | 139 | `build/I3WPatchCont-001.json` | 0 | `post_move2_continuous_patch` |
| `I3WPostMove2Patch` | 294 | `build/I3WPostMove2Patch-001.json` | 0 | `post_move2_patched_disk` |
| `I3WConclusion` | 215 | `build/I3WConclusion-001.json` | 0 | `linkedHalfCutUpdateLeafR3_holds`, `i3GeometryW_holds` |

### Audit Verification (`dev/probe/AuditAll.lean`, run `089-AuditAll`, exit 0)
- All 24 official modules imported together under `environment/environment.json`: **PASS** (8 s).
- Exact frozen types of `linkedHalfCutUpdateLeafR3_holds` and `i3GeometryW_holds` verified by `example` declarations.
- Constant walker across all 24 `I3W*` modules: **`OWNED_MODULES=24 OWNED_CONSTANTS=200 BAD=0`** (zero `_unsafe_rec`, zero `isUnsafe`, zero `isPartial`, zero `implemented_by`, zero non-standard axioms).
- Python audit: **`AUDIT_PYTHON_OK=True`** (all 24 receipts exit 0, source & `.olean` SHA-256 match, all 13 c3 SHAs unchanged, all ≤ 294 lines, zero forbidden tokens).

## 2. Non-Vacuity Labels and Producers

- **`I3W.i3GeometryW_holds`** (`I3WConclusion-001`): **UNCONDITIONAL** on arbitrary `R : OriginalRealization U` (the canonical realization of H1). Every demonic `∀ r : M.Result` / `∀ r' : M'.Result` step in the exchange scheduler is inhabited by `handleNeatTargetR2_holds` (`I3V.half_exchange_has_admissible_result`, `I3V.interior_exchange_has_admissible_result`).
- **`I3W.linkedHalfCutUpdateLeafR3_holds`** (`I3WConclusion-001`): **UNCONDITIONAL** on arbitrary `R : OriginalRealization U`; non-vacuity of its inputs and universal quantifiers is proved by `I3W.actual_initial_singleton_supplies_cutR3` and `I3W.linked_half_updateR3_yields_state` (`I3WReductionR3-001`). Both modes (`.subtract` and `.attach`), both sides (`.bottom` and `.top`), and every complexity `≥ 1` are handled uniformly on every opaque `HandleResultR2`.

## 3. REDUCED Results

None. Both targets (`LinkedHalfCutUpdateLeafR3` and frozen `i3GeometryW`) are unconditionally PROVED (`I3 open leaves: 1 → 0`).

## 4. REFUTED Statements (carried from c3, details in `TRUTH.md`)

- `I3V.AttachHalfPatch`: REFUTED unconditionally by `I3W.attachHalfPatch_isEmpty` (`I3WAttackPatch-002`); `I3V.HalfPatchCircleLeaf` refuted by criterion `I3W.halfPatchCircleLeaf_conflicts_with_outward_cut`.
- `I3V.LinkedHalfCutUpdateLeafR2`: REFUTED by criterion `I3W.linkedHalfCutUpdateLeafR2_conflicts_with_missing_opposite_band` (`I3WAttackR2-001`).
- Both were retired by the lead prior to continuation 4.

## 5. NOT BUILT Material

None in `source/` (all 24 modules in `source/` are officially built exit 0). Only probe drafts and `dev/probe/AuditAll.lean` remain in `dev/probe/`.

## 6. Next Step and Lead Decisions

- **Lead action**: run the acceptance gate on `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r17_h1_i3/c3` for the 11 new modules (`I3WShiftedDisk` through `I3WConclusion`) and the two closing gate roots `Poincare4D.H1.Handle.I3W.linkedHalfCutUpdateLeafR3_holds` and `Poincare4D.H1.Handle.I3W.i3GeometryW_holds`, closing lane I3 (`I3 open leaves: 1 → 0`).
- **Root cause of earlier `P12c_ShiftedDisk` 240 s timeout** (resolved): pointfree `Continuous.smul`/`Continuous.add` unification on `Disk 2 = EuclideanSpace ℝ (Fin 2)` plus nested `let` bindings for `y₀, a, c, R`; replacing with `fun_prop` and parameterized helper lemmas cut compilation from >240 s to 32 s.
