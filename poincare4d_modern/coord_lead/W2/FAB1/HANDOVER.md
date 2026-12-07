# W2-FAB1 — handover (rewritten by FAB1 at 2026-12-05T18:03Z)

Lane: Claude (this session). Project `poincare4d_modern`, Lean 4.35.0, toolchain
`../toolchains/lean-4.35.0-darwin_aarch64`. Unsupervised long run under
`coord_lead/W2/FAB1/GOALS.md` (goals G1..G5, in order).

Working directory: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern`.

## Goal status

| Goal | Statement | Status |
|---|---|---|
| G1 | stationary F-branch push bookkeeping: `P1AFAB1BranchPushBookkeeping` / `P1AFAB1SupportedDiscEditPreservesMixed` | **PROVED** (compiled, 2026-12-05T15:52Z) |
| G2 | frontier residual 1: `Poincare4DModern.Core.P1ACassonSequentialPendingHyp` (`Core/BKKPR15_16Stage3SequentialPendingCancellation4D.lean:20`) | **PARTIAL** — the residual itself is now *compiled-reduced* to the single geometric hypothesis `P1AFAB1_pendingMoveAvailable` (17:36Z), and one of the two geometric inputs of the owner's actual-master producer (the guide equalities `hF`, `hG`) is now **proved**, not hypothesised (17:56Z). Still open: `hNoF`, `htrG`, `hnoDp`, `harc`, `hfinite` and the foreign patch family `β`, `L` of `exists_stage3_actual_master_local`, plus the wiring of its output into `P1AFAB1_pendingMoveAvailable`. |
| G3 | frontier residual 3: `Poincare4DModern.Core.P1AStage4TorusAttachments_piece` (`Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:29`) | **OPEN** (not started; A3 handover read) |
| G4 | frontier residual 2: `Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece` (same file, line 126) | **OPEN** (not started; A4 handover/report read) |
| G5 | `theorem fab1_closed : Poincare4DModern.Core.hP1A_v3` in `Poincare4DModern/Accept/FAB1.lean`, from G2–G4 via `Poincare4DModern.Accept.p1a_closed` | **OPEN** (blocked on G2–G4) |

## Files of this lane and their compile status

| File | Compile status |
|---|---|
| `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D.lean` | **COMPILED CLEAN** (G1, 15:52Z) |
| `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_SequentialPending4D.lean` | **COMPILED CLEAN** (G2 local move, 16:45Z) |
| `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_PendingGeometryActualMaster4D.lean` | **COMPILED CLEAN** (17:18Z; repair of the owner's non-compiling file) |
| `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_PendingRule4D.lean` | **COMPILED CLEAN** (17:23Z; G2 rule assembly) |
| `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_SequentialPendingResidual4D.lean` | **COMPILED CLEAN** (17:36Z; the residual reduced to one hypothesis) |
| `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_PendingGuides4D.lean` | **COMPILED CLEAN** (17:56Z; the guide equalities proved) |
| `Poincare4DModern/Accept/FAB1.lean` | not created yet (G5 only) |
| `coord_lead/W2/FAB1/PROGRESS.md` | append-only trail, current |
| `coord_lead/W2/FAB1/HANDOVER.md` | this file |
| `coord_lead/W2/FAB1/REPORT.md` | written, first line `STATUS: REDUCED (...)` |

No file outside the FAB1 lane has been created, edited, moved or deleted. The only shared file touched is
`coord_lead/W2/INTERFACE_NOTES.md`, append-only, under the header `### W2-FAB1 — <UTC> — <subject>`.

## Exact build command and last result

```
cd /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_PendingGuides4D
```

Last result (2026-12-05T17:56Z): **Build completed successfully (3775 jobs)**.
Only linter warnings (unused section variables, deprecated `if_pos`/`if_neg` names).
`ps -axo comm | grep -c -E '/lean$'` was checked before each build (below 10).

## What IS proved (compiled, standard axioms only)

Every declaration below has `#print axioms` = `[propext, Classical.choice, Quot.sound]`. There is no `sorry`,
`admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, or weakening `set_option` in any FAB1 file.

### G1 — `BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D.lean`

`p1a_fab1_sign_eq_pm_one`, `P1AFAB1_mixed_preserved_of_supported_edit`,
`P1AFAB1_excessMixed_eq_of_supported_edit`, `P1AFAB1_signed_insert_opposite_pair`,
`P1AFAB1_PushData` (+ `.crossingParams_ne`, `.signs_pm_one`, `.of_push`, `.newPair_balanced`),
`P1AFAB1BranchPushBookkeeping`, `P1AFAB1SupportedDiscEditPreservesMixed`.

### G2 — `BKKPR15_16Stage3_FAB1_SequentialPending4D.lean` (the one-label move)

* `P1AFAB1_pendingLabelPoints_signs (k)` — the two labelled mixed crossings carry `fgLocalSign = 1` and `= -1`.
* `P1AFAB1_pendingLabelPoints_mem (k)` — both lie in `D.labelPoints k` and are distinct.
* `P1AFAB1_mixedCut_eq_labelPoints` — the moving-sphere patch's mixed cut on the label's pair is *literally*
  `D.labelPoints k`.
* `P1AFAB1_mixedCut_eq_empty` — the mixed cut is empty on every other pair.
* `P1AFAB1_pendingLabelDeletion` — the owner's compiled `exists_after_moving_sphere_patch`, restated.
* `P1AFAB1_pendingLabelMove` — the exact `V'` clause of the rule.
* `P1AFAB1_pendingLabelMove_ready` — hence `V'.excessMixed i j = D.pendingMixed (L \ {k}) i j`.

### G2 — `BKKPR15_16Stage3_FAB1_PendingRule4D.lean` (the rule assembly)

* `P1AFAB1_pendingCarrier_subset_envelope (k)`, `P1AFAB1_pendingCarrier_nonempty (k)`,
  `P1AFAB1_pendingMixed_remove_cases (L k i j)`.
* `P1AFAB1_pendingLabelCancellationRule (hMove)` — the **full**
  `Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`, from the single hypothesis
  `P1AFAB1_pendingMoveAvailable`.

### G2 — `BKKPR15_16Stage3_FAB1_PendingGeometryActualMaster4D.lean` (repair)

* `P1AFAB1_pending_geometry_local_of_actual_master` — the owner's statement
  `stage3_pending_geometry_local_of_actual_master`, re-proved verbatim. The owner's own file
  `Core/BKKPR15_16Stage3PendingGeometryActualMaster4D.lean` **does not compile** (syntax errors at 76:6 and
  99:16/99:29; no `.olean`), so the statement was unavailable to every lane until now.

### G2 — `BKKPR15_16Stage3_FAB1_SequentialPendingResidual4D.lean` (the residual reduction)

* `P1AFAB1_casson_sequential_pending_of_move` — the **exact** statement
  `Poincare4DModern.Core.P1ACassonSequentialPendingHyp`, from the single hypothesis
  `P1AFAB1_pendingMoveAvailable`. The residual's own six hypotheses (actualWholeGenericity,
  mixed-hit finiteness, W–W transversality, W–W-vs-mixed separation, no-triple, foreign finiteness)
  are **not used**: the residual is strictly stronger than needed.
* `P1AFAB1_casson_sequential_pending_at` — the same at a single fixed system.

### G2 — `BKKPR15_16Stage3_FAB1_PendingGuides4D.lean` (the guide equalities)

* `P1AFAB1_pendingGuideEqualities (k)` — the two guide equalities
  `T.collar k (parabSheetF q) = D.clearDiscCore k (T.flip k) q` and
  `T.collar k (parabSheetG q) = D.sphereStripCore k q` on the window `d/8`, read off the selected
  family's own `T.disc_eq` / `T.sphere_eq`.
* `P1AFAB1_actualMasterLocal_guides (k) (W) (hd)` — the same in the exact shape in which the owner's
  `exists_stage3_actual_master_local` consumes them as `hF` and `hG`
  (with `W := T.framed k`, `Φ := T.collar k`, `b := T.flip k`, `d := T.radius k`).
* `P1AFAB1_pendingMoveWidth (k)` — `0 < T.radius k`, `T.radius k < 1/4`, `0 < D.stripRadius k`.

## What is NOT proved

* **G2 is not closed.** `Poincare4DModern.Core.P1ACassonSequentialPendingHyp` is *compiled* as a
  function of `P1AFAB1_pendingMoveAvailable`; that hypothesis is still open. It is the existence, at the
  *actual* pending Whitney disc `k`, of a moving-sphere patch that deletes exactly the two labelled
  crossings of `k`. The owner's compiled `exists_stage3_actual_master_local` and
  `Stage3ActualMasterLocalOutput.exists_next_balanced_state` are the candidates. Of that producer's
  inputs, `hF`/`hG` are now **proved** (17:56Z). Still open: `hNoF` (no-F-hit clearance), `htrG`
  (transversality of the G sheet against the foreign sheets), `hnoDp` (no double point), `harc`
  (the guiding arc is a genuine arc), `hfinite` (mixed-hit finiteness), and the foreign Whitney patch
  family `β`/`L` together with `hβ`/`hLF`/`htr`/`hint`/`hunique`/`hclear`.
* **G3, G4 — not started.** A3 has 5 compiled `_A3_` modules (`BKKPR15_16_A3_EuclideanHeight2Model4D.lean`,
  `_A3_Height2Model4D.lean`, `_A3_ScaleObstruction4D.lean`, `_A3_UnitHandleGrope4D.lean`,
  `_A3_V3FixedBaseObstruction4D.lean`); the target `P1AStage4TorusAttachments_piece` is open with 4 audited
  gaps. A4 compiled `Accept/A4.lean` with `a4_refuted_prepared`, `a4_refuted_fineTorus` and 5 `_A4_` core
  modules; `P1ARelativeCollarExcision` is resolved (A4's `a4ModelRetract`).
* **G5 — not started.**
* The *global* FF uniqueness of the stationary push (that the two new crossings are the only F–F crossings
  created) is **not** proved by FAB1; the local primitive is proved and the guide identification
  `Φ (parabSheetF q) = D.orientedDiscStripMap k b (…)` is the owner's compiled
  `Core/BKKPR15_16Stage3ClearGuidingStrips4D.lean:146`.

## Exact next step

G2, final piece. Connect the owner's *actual master* machinery to the pending disc:

1. take the current pending state `V` and the current pending Whitney disc `k` with its actual framed map
   `(T.framed k).wCore` and its actual guide sheets `D.clearDiscCore k (flip k)`, `D.sphereStripCore k`;
2. apply the owner's compiled `exists_stage3_actual_master_local` at that `k` with
   `W := T.framed k`, `Φ := T.collar k`, `b := T.flip k`, `d := T.radius k`
   — the guide equalities `hF`, `hG` are discharged by `P1AFAB1_actualMasterLocal_guides`;
   the remaining inputs are `hNoF`, `htrG`, `hnoDp`, `harc`, `hfinite` and the foreign patch family
   `β`, `L`;
3. feed the produced `Stage3ActualMasterLocalOutput` into the owner's compiled
   `Stage3ActualMasterLocalOutput.exists_next_balanced_state` to obtain `Gm` and the next state `V'`;
4. discharge the hypotheses of `P1AFAB1_pendingMoveAvailable` for that `V'`: the `Stage3InitialCarrier V' i ⊆ E i`
   clause from the owner's `exists_after_moving_sphere_patch` (which already returns it), and the exact deletion
   from `P1AFAB1_pendingLabelMove`;
5. conclude `P1ACassonSequentialPendingHyp` by applying `P1AFAB1_casson_sequential_pending_of_move`.

For step 2, the following compiled owner declarations are the candidates for each remaining input:

* `hNoF` — the owner's `Stage3ActualMasterLocalOutput.noF`, and the owner's compiled
  `Core/BKKPR15_16Stage3WholeWhitney4D.lean` / `…WholeWhitneyFiniteChoice4D.lean` producers supply the
  weaker "no sheet double point" clause; the *strict* `hNoF` (`∀ i x, W.wCore p ≠ (S.F₁ i).core x`)
  is the gap to be closed.
* `hfinite` — the owner's `exists_whole_generic_mixed_whitney_finite` supplies the mixed-hit finiteness.
* `htrG`, `hnoDp`, `harc` — the owner's compiled transversality / no-double-point / arc-avoidance clauses in
  the whole-generic producer, at the *current* state.
* `β`, `L` — the foreign Whitney patch family; the owner's compiled
  `Core/BKKPR15_16Stage3PendingActiveWhitneyClearance4D.lean`
  (`exists_pending_active_whitney_clearance`) and `Core/BKKPR15_16Stage3PendingFiniteHits4D.lean`
  (`stage3_pending_strict_hits_finite`) are the local inputs; the global
  `Core/BKKPR15_16Stage3StationaryClearingInduction4D.lean`
  (`stage3_finite_stationary_clearing`) is the descent that consumes a local one-hit F push.

If step 2 cannot be discharged from compiled declarations at a *current* pending disc, compile the strongest
local statement that does close under a FAB1 name and record in `REPORT.md` exactly which hypotheses remain
open (a theorem with hypotheses is a reduction, not a closure).

**G3/G4 remain behind G2** but are independent of it and can be started in parallel; G3 is the larger of the two.

## Trail discipline

* `PROGRESS.md` — one appended line per milestone (last: 2026-12-05T17:56Z, G2 guide equalities).
* `INTERFACE_NOTES.md` — entries at 14:35Z (CLAIM), 15:52Z (G1 done), 16:45Z (G2 local move), 17:18Z (repair),
  17:23Z (G2 rule assembly), 17:36Z (residual reduction), 17:56Z (guide equalities).
* `REPORT.md` — first line is `STATUS: …` and is kept strictly true.
