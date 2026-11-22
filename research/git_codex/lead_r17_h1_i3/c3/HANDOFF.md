# HANDOFF — LEAD-R17-H1-I3 Continuation 3 (`c3`)

Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r17_h1_i3/c3`
Prefix: `I3W`; namespace: `Poincare4D.H1.Handle.I3W`.
T1 attack report: [`TRUTH.md`](TRUTH.md).

## 1. Status and Gate Roots (PROVED, official exit 0)

Main target `i3GeometryW R`: **REDUCED** (open leaves: `1 → 1`, moved from the refuted `I3V.LinkedHalfCutUpdateLeafR2` / `I3V.HalfPatchCircleLeaf` to the repaired, adoption-ready leaf `I3W.LinkedHalfCutUpdateLeafR3`).
T1 verdicts: **step semantics: demonic; wild result: not found; I3 open leaves: 1.**

All 13 modules in `source/` have official exit-0 receipts matching current source and `.olean` SHA-256 hashes, all ≤ 282 lines, zero forbidden tokens, and only standard axioms `[propext, Classical.choice, Quot.sound]`:

| Module | Lines | Official Receipt | Exit | Key Exported Theorems (`Poincare4D.H1.Handle.I3W.*`) |
|---|---:|---|---:|---|
| `I3WCocoreRetract` | 241 | `build/I3WCocoreRetract-001.json` | 0 | `halfCocore_frontier_setRetract`, `trace_subset_band_of_frontier`, `frontier_subset_band_of_outside` |
| `I3WTraceRetract` | 167 | `build/I3WTraceRetract-001.json` | 0 | `half_trace_setRetract_to_frontier`, `half_attach_compl_setRetract` |
| `I3WAttackPatch` | 163 | `build/I3WAttackPatch-002.json` | 0 | `attachHalfPatch_isEmpty`, `halfPatchCircleLeaf_conflicts_with_outward_cut` |
| `I3WAttackR2` | 183 | `build/I3WAttackR2-001.json` | 0 | `linkedHalfCutUpdateLeafR2_conflicts_with_missing_opposite_band` |
| `I3WReductionR3` | 190 | `build/I3WReductionR3-001.json` | 0 | `LinkedHalfCutUpdateLeafR3`, `terminalRouting_of_linked_half_cut_updateR3`, `i3GeometryW_of_linked_half_cut_updateR3`, `actual_initial_singleton_supplies_cutR3`, `linked_half_updateR3_yields_state` |
| `I3WCarrierCap` | 273 | `build/I3WCarrierCap-001.json` | 0 | `boundaryCutR2_schoenflies`, `boundaryCutR2_curved_is_component` |
| `I3WIsolatedHalf` | 202 | `build/I3WIsolatedHalf-001.json` | 0 | `boundaryCutR2_carrier_side`, `isolated_half_exchange_R3` |
| `I3WContourObstacles` | 219 | `build/I3WContourObstacles-001.json` | 0 | `cover_component_in_compact_interior`, `cover_surviving_contours_in_compact_interior` |
| `I3WOuterSideAux` | 282 | `build/I3WOuterSideAux-001.json` | 0 | `boundaryCutR2_outer_side_curved_interior`, `boundaryCutR2_outer_side_edge_open` |
| `I3WOuterSide` | 276 | `build/I3WOuterSide-001.json` | 0 | `boundaryCutR2_outer_opposite_side` |
| `I3WSharpMove1` | 160 | `build/I3WSharpMove1-001.json` | 0 | `oppSide`, `oppSide_mono_of_nested`, `core_done_in_oppSide`, `isolated_half_exchange_R3_sharp`, `half_result_boundary_mark` |
| `I3WShiftArith` | 203 | `build/I3WShiftArith-001.json` | 0 | `shiftCenter`, `shiftRadius`, `shiftRadius_bounds`, `shift_ball_upper_lt_one`, `shift_out_ball_near_upper_arc`, `shift_sphere_mid_near_upper_arc`, `shift_sphere_lower_gt_one`, `shift_homotopy_bounds` |
| `I3WCoreRetract` | 120 | `build/I3WCoreRetract-001.json` | 0 | `coreSideClosed`, `half_coreSideClosed_retract` |

Primary proved gate roots (unconditional on arbitrary `R : OriginalRealization U` or arbitrary `M`/`r`):
- `Poincare4D.H1.Handle.I3W.attachHalfPatch_isEmpty` (`I3WAttackPatch`, `build/I3WAttackPatch-002.json`)
- `Poincare4D.H1.Handle.I3W.halfPatchCircleLeaf_conflicts_with_outward_cut` (`I3WAttackPatch`, `build/I3WAttackPatch-002.json`)
- `Poincare4D.H1.Handle.I3W.linkedHalfCutUpdateLeafR2_conflicts_with_missing_opposite_band` (`I3WAttackR2`, `build/I3WAttackR2-001.json`)
- `Poincare4D.H1.Handle.I3W.half_trace_setRetract_to_frontier` (`I3WTraceRetract`, `build/I3WTraceRetract-001.json`)
- `Poincare4D.H1.Handle.I3W.half_attach_compl_setRetract` (`I3WTraceRetract`, `build/I3WTraceRetract-001.json`)
- `Poincare4D.H1.Handle.I3W.i3GeometryW_of_linked_half_cut_updateR3` (`I3WReductionR3`, `build/I3WReductionR3-001.json`)
- `Poincare4D.H1.Handle.I3W.actual_initial_singleton_supplies_cutR3` (`I3WReductionR3`, `build/I3WReductionR3-001.json`)
- `Poincare4D.H1.Handle.I3W.linked_half_updateR3_yields_state` (`I3WReductionR3`, `build/I3WReductionR3-001.json`)
- `Poincare4D.H1.Handle.I3W.isolated_half_exchange_R3_sharp` (`I3WSharpMove1`, `build/I3WSharpMove1-001.json`)
- `Poincare4D.H1.Handle.I3W.half_coreSideClosed_retract` (`I3WCoreRetract`, `build/I3WCoreRetract-001.json`)

## 2. Non-Vacuity Labels and Producers

- **`I3W.LinkedHalfCutUpdateLeafR3` (READY FOR ADOPTION, rule 3.5)**:
  - **(a) Non-vacuity of inputs**: `I3W.actual_initial_singleton_supplies_cutR3` (`I3WReductionR3-001`) shows every actual initial singleton state from `OriginalDisks` (with `h < b` as supplied in `terminalRouting_of_linked_half_cut_updateR3`) satisfies `ExchangeGeometry.MarkedReads S.geometry`, `frontier X ⊆ H1.band R m b`, and supplies `Nonempty (BoundaryCutR2 S.geometry)` when complexity > 0 and no interior circle cut exists.
  - **(a') Non-vacuity of universal result quantifiers**: `I3W.linked_half_updateR3_yields_state` (`I3WReductionR3-001`) instantiates BOTH `∀ r : M.Result` and `∀ r' : M'.Result` via the accepted producers `I3V.half_exchange_has_admissible_result` and `I3V.interior_exchange_has_admissible_result` (`handleNeatTargetR2_holds`), yielding an actual decreased-complexity state with `frontier Y ⊆ H1.band R m b`.
  - **(b) Re-proved consumer**: `I3W.i3GeometryW_of_linked_half_cut_updateR3 (R : OriginalRealization U) : LinkedHalfCutUpdateLeafR3 R → i3GeometryW R` (`I3WReductionR3-001`), exact frozen type `i3GeometryW R`.
- **`I3W.half_trace_setRetract_to_frontier`, `I3W.half_attach_compl_setRetract`, `I3W.half_coreSideClosed_retract`**: inhabited on every `HalfExchange` and every `r : M.Result` produced by `I3V.half_exchange_has_admissible_result` (`handleNeatTargetR2_holds`).
- **`I3W.isolated_half_exchange_R3_sharp`, `I3W.boundaryCutR2_outer_opposite_side`, `I3W.cover_surviving_contours_in_compact_interior`, `I3W.boundaryCutR2_schoenflies`, `I3W.boundaryCutR2_curved_is_component`**: inhabited on every `BoundaryCutR2` produced by `I3V.innermost_cut_or_boundaryCutR2` and `I3W.actual_initial_singleton_supplies_cutR3`.

## 3. REDUCED Results and Exact Remaining Hypotheses

- **`i3GeometryW R`** is **REDUCED** to the single open leaf **`Poincare4D.H1.Handle.I3W.LinkedHalfCutUpdateLeafR3 R`** via `Poincare4D.H1.Handle.I3W.i3GeometryW_of_linked_half_cut_updateR3` (`build/I3WReductionR3-001.json`).
- Exact statement of the remaining open hypothesis (`source/I3WReductionR3.lean` lines 31–46):
  - For every `(m b n : ℕ)`, `(X : Set (W U))`, `(N : NeatFrontier U X)`, `(S : ExchangeState (H1.band R m b) n N)` with `ExchangeGeometry.MarkedReads S.geometry`, `frontier X ⊆ H1.band R m b`, and `C : BoundaryCutR2 S.geometry`:
  - There exists `M : HalfExchange (H1.band R m b) N` with `M.side = (S.geometry.presentation.mark C.i).side`, `M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d`, `closure M.window ⊆ H1.band R m b`, such that for every `r : M.Result` with `InvUpTo 2 n r.tail`, there exists `M' : InteriorExchange (H1.band R m b) r.neat` with `M'.mode = M.mode` and `closure M'.window ⊆ H1.band R m b`, such that for every `r' : M'.Result` with `InvUpTo 2 n r'.tail`, there exists `S' : ExchangeState (H1.band R m b) n r'.neat` with `S'.complexity < S.complexity` and `ExchangeGeometry.MarkedReads S'.geometry`.
- Every step up through Move 1 (`isolated_half_exchange_R3_sharp`, `half_result_boundary_mark`, `boundaryCutR2_schoenflies`, `boundaryCutR2_curved_is_component`, `boundaryCutR2_outer_opposite_side`, `cover_surviving_contours_in_compact_interior`, `half_coreSideClosed_retract`, `I3WShiftArith`) is already PROVED and officially built.

## 4. REFUTED Statements (T1 Attack Summary — details in `TRUTH.md`)

1. **`I3V.AttachHalfPatch` — REFUTED (unconditionally empty on EVERY `.attach` result, even standard!)**:
   - Compiled theorem: `I3W.attachHalfPatch_isEmpty` (`I3WAttackPatch-002`) proves `IsEmpty (I3V.AttachHalfPatch S C M r A)` with zero extra hypotheses.
   - Offending clause: `AttachHalfPatch.arc_cancelled` requires `ArcHomotopicIntoOld A` inside `(X ∪ M.site.disk) ∪ request.seed '' cutDisk`, where `M.site.disk ⊆ interior r.tail` is disjoint from `request.seed '' cutDisk` (which lies in `r.tailᶜ ∪ frontier r.tail`).
   - Compiled refutation criterion on `I3V.HalfPatchCircleLeaf`: `I3W.halfPatchCircleLeaf_conflicts_with_outward_cut` (`I3WAttackPatch-002`) derives `¬ I3V.HalfPatchCircleLeaf R` from any outward `BoundaryCutR2` (geometric realization at complexity 1 in `TRUTH.md` §3.2 is prose, so this is a compiled refutation criterion).
2. **`I3V.LinkedHalfCutUpdateLeafR2` — REFUTED (compiled refutation criterion at complexity ≥ 1, both sides, `.attach` mode)**:
   - Compiled theorem: `I3W.linkedHalfCutUpdateLeafR2_conflicts_with_missing_opposite_band` (`I3WAttackR2-001`) derives `¬ I3V.LinkedHalfCutUpdateLeafR2 R` from any state with an outward `BoundaryCutR2` where `Disjoint (X ∩ sideSet U s') (H1.band R m b)` for the opposite side `s'`. (Geometric complexity-1 contractible realization `X = W U \ (H_top ∪ H_bot)` is prose in `TRUTH.md` §3.2, so this is a compiled refutation criterion.)
   - Offending clause: `I3VReductionR2.lean` line 126 demands a full intermediate `E' : ExchangeGeometry (H1.band R m b) r.neat` on the `.attach` intermediate tail `r.tail` (which its own consumer discards).
3. **Wild `HandleResultR2` / frozen `i3GeometryW` — SURVIVES (no wild-result obstruction found)**:
   - Step semantics (`iterProg`, `stepW`, `AfterBatchW`, `i3GeometryW`) is **DEMONIC** (`TRUTH.md` §Q1).
   - Compiled lemmas `I3W.half_trace_setRetract_to_frontier`, `I3W.half_attach_compl_setRetract`, and `I3W.half_coreSideClosed_retract` show the existing fields of `HandleResultR2` ALREADY force strong deformation retractions of `trace` onto `frontier r.tail`, `(interior X)ᶜ` onto `(interior r.tail)ᶜ`, and `coreSideClosed X` onto `coreSideClosed r.tail` inside `B` for every opaque result. The frozen H1 frame is NOT threatened.

## 5. NOT BUILT Material (Zero Credit — Drafts in `dev/probe/`)

Complete unbuilt draft modules for closing `I3W.LinkedHalfCutUpdateLeafR3` → `I3W.i3GeometryW_holds` live ONLY in `dev/probe/` (NOT in `source/`, zero credit until probed and officially built):
- `dev/probe/P12c_ShiftedDisk.lean` (242 lines) — `half_result_shifted_patch`: timed out at 240s kernel-check on run 048 after fixing the last elaboration errors; needs splitting into two ~120-line lemmas (the shifted-disk exclusion properties vs. the straight-line homotopy `H_shift`).
- `dev/probe/P13b_CollarNull.lean` (258 lines) — `push_sphere_nullhomotopy_to_interior` and `collar_push_nullhomotopy` (reusable closed-side collar-push null-homotopy off `frontier` and `∂W U`).
- `dev/probe/P14a_SignedRadial.lean` (140 lines) — `signed_radial_candidate` (both modes).
- `dev/probe/P14b_SignedCollar.lean` (239 lines) — `signed_collar_seed` (`InteriorDiskRequest` for both modes with outer shell inside `O_rad`).
- `dev/probe/P14b_SignedSite.lean` (250 lines) — `interiorSite_avoiding_disks` (smooth embedded interior 2-handle `HandleSiteR2` avoiding all other disks via `DGP.smooth_disk_by_finite_charts` + `DGP.embed_compact_region_by_finite_charts`).
- `dev/probe/P13a_Move2Circle.lean` (226 lines) — `move2_avoiding_circle` (Move 2 embedded frontier circle avoiding surviving contours + trace & core-side tracks).
- `dev/probe/P15a_ArcCancel.lean` (173 lines) — `arc_cancelled_of_circle_filling` (`.attach` mode `ArcHomotopicIntoOld A` inside `r'.tail`).
- `dev/probe/P15b_Move2Exchange.lean` (224 lines) — `isolated_move2_exchange`.
- `dev/probe/P16a_PatchCont.lean` (137 lines) — `post_move2_continuous_patch`.
- `dev/probe/P16b_PatchDisk.lean` (288 lines) — `post_move2_patched_disk` (DGP smoothing/embedding + contour erasure + `DiskRegularAt`).
- `dev/probe/P16b_Conclusion.lean` (211 lines) — `linkedHalfCutUpdateLeafR3_holds` and `i3GeometryW_holds`.

## 6. Next Step and Lead Decisions

- **Lead decision needed**:
  1. Retire `I3V.HalfPatchCircleLeaf` (refuted by `I3W.attachHalfPatch_isEmpty`) and `I3V.LinkedHalfCutUpdateLeafR2` (refuted by `I3W.linkedHalfCutUpdateLeafR2_conflicts_with_missing_opposite_band`).
  2. **Adopt `Poincare4D.H1.Handle.I3W.LinkedHalfCutUpdateLeafR3`** (`I3WReductionR3-001`, READY FOR ADOPTION with non-vacuity and re-proved consumer `I3W.i3GeometryW_of_linked_half_cut_updateR3`) as the single open leaf of I3.
  3. Confirm no revision to frozen `HandleResultR2` / `stepW` / `i3GeometryW` is needed.
- **Next continuation (c4)**:
  1. Split `dev/probe/P12c_ShiftedDisk.lean` into 2 smaller lemmas so it compiles well under 90s (`I3WShiftedDisk`).
  2. Probe and officially build the remaining 10 modules (`I3WCollarNull`, `I3WSignedRadial`, `I3WSignedCollar`, `I3WSignedSite`, `I3WMove2Circle`, `I3WArcCancel`, `I3WMove2Exchange`, `I3WPatchCont`, `I3WPostMove2Patch`, `I3WConclusion`) to close `Poincare4D.H1.Handle.I3W.i3GeometryW_holds` (`open leaves: 1 → 0`).
