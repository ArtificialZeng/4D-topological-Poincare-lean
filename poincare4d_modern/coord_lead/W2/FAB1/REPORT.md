STATUS: REDUCED (3 residuals: P1ACassonSequentialPendingHyp, P1AWhitneyCompletionHyp_piece, P1AStage4TorusAttachments_piece)

# W2-FAB1 — report

Lane: Claude. Unsupervised long run under `coord_lead/W2/FAB1/GOALS.md`.
Current handover: `coord_lead/W2/FAB1/HANDOVER.md` (kept current).
Trail: `coord_lead/W2/FAB1/PROGRESS.md` (append-only).

## Summary

The global frontier theorem `hP1A_v3` is still **OPEN**. FAB1 has closed the piece it
owns (G1, the stationary F-branch push bookkeeping) and is working on G2.

The three residuals above are the ones P1A itself reported
(`coord_lead/W2/P1A/REPORT.md`, `STATUS: REDUCED (3 residuals: …)`). FAB1 has not yet
changed that list: G2/G3/G4 are still open, so no residual has been discharged.

## G1 — stationary F-branch push bookkeeping — PROVED (compiled)

File: `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D.lean`

Build command:

```
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D
```

Result: **Build completed successfully (3648 jobs)** (2026-12-05T15:52Z).

Compiled declarations, each with `#print axioms` = `[propext, Classical.choice, Quot.sound]`:

* `p1a_fab1_sign_eq_pm_one`
* `P1AFAB1_mixed_preserved_of_supported_edit`
* `P1AFAB1_excessMixed_eq_of_supported_edit`
* `P1AFAB1_signed_insert_opposite_pair`
* `structure P1AFAB1_PushData` (+ `P1AFAB1_PushData.crossingParams_ne`,
  `P1AFAB1_PushData.signs_pm_one`, `P1AFAB1_PushData.of_push`,
  `P1AFAB1_PushData.newPair_balanced`)
* `P1AFAB1BranchPushBookkeeping`
* `P1AFAB1SupportedDiscEditPreservesMixed`

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`.

Content: `P1AFAB1_PushData.of_push` consumes the owner lane's compiled Fig. 15.9 move
`fig15_9_push_disc_off_whitney_isolated_source_4d` with no added hypothesis and records
its exact output; the two new crossings of the pushed disc sheet with the guide F sheet
are shown to have opposite transverse signs `±1` and to form an algebraically balanced
pair; `P1AFAB1BranchPushBookkeeping` shows the edited F family keeps the *same* mixed
coincidence sets, the *same* mixed signs and the *same* `excessMixed` sets as the
pre-edit state. That is the exact Stage-2 content of the stationary branch push, and it
is the piece P1A needs for the global FF accounting.

What this does **not** give: the global FF uniqueness statement (that the two new
crossings are the only F–F crossings the push creates). FAB1 proves the local primitive
and leaves the guide identification
`Φ (parabSheetF q) = D.orientedDiscStripMap k b (…)`
(owner's compiled `Core/BKKPR15_16Stage3ClearGuidingStrips4D.lean:146`) to the owner.

## G2 — `Poincare4DModern.Core.P1ACassonSequentialPendingHyp` — PARTIAL (one geometric hypothesis left)

**Not proved.** What *is* compiled (all with `#print axioms` =
`[propext, Classical.choice, Quot.sound]`, no `sorry`/`admit`/`axiom`/`native_decide`/
`implemented_by`/`unsafe`/`opaque`):

* `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_SequentialPending4D.lean` — the one-label move:
  the two labelled mixed crossings of a pending label carry signs `+1`/`-1` and are distinct;
  the moving-sphere patch's mixed cut is *literally* `D.labelPoints k` on the label's pair and empty
  elsewhere; the patch yields a state whose `excessMixed` sets are the old ones minus
  `D.labelPoints k` on that pair and unchanged elsewhere, hence exactly `D.pendingMixed (L \ {k})`.
  Declarations: `P1AFAB1_pendingLabelPoints_signs`, `P1AFAB1_pendingLabelPoints_mem`,
  `P1AFAB1_mixedCut_eq_labelPoints`, `P1AFAB1_mixedCut_eq_empty`,
  `P1AFAB1_pendingLabelDeletion`, `P1AFAB1_pendingLabelMove`, `P1AFAB1_pendingLabelMove_ready`.
* `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_PendingRule4D.lean` — the **full**
  `Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`, assembled from the one-label move:
  `P1AFAB1_pendingLabelCancellationRule`, with `P1AFAB1_pendingCarrier_subset_envelope`,
  `P1AFAB1_pendingCarrier_nonempty`, `P1AFAB1_pendingMixed_remove_cases`.
* `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_PendingGeometryActualMaster4D.lean` — a *repair*: the
  owner's `Core/BKKPR15_16Stage3PendingGeometryActualMaster4D.lean` does not compile (syntax errors at
  76:6 and 99:16/99:29, no `.olean`), so its statement
  `stage3_pending_geometry_local_of_actual_master` was unavailable to every lane. FAB1 re-proved it
  verbatim as `P1AFAB1_pending_geometry_local_of_actual_master`. The owner's file was not edited.

* `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_SequentialPendingResidual4D.lean` — the **exact** residual
  `Poincare4DModern.Core.P1ACassonSequentialPendingHyp` compiled from the single hypothesis
  `P1AFAB1_pendingMoveAvailable`: `P1AFAB1_casson_sequential_pending_of_move` (and the fixed-system variant
  `P1AFAB1_casson_sequential_pending_at`). The residual's own six hypotheses (actualWholeGenericity,
  mixed-hit finiteness, W–W transversality, W–W-vs-mixed separation, no-triple, foreign finiteness) are
  **not used**: the rule is assembled from the exact mixed bookkeeping plus the carrier containment, so the
  residual is strictly stronger than needed.
* `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_PendingGuides4D.lean` — the **guide equalities** `hF`, `hG`
  that the owner's `exists_stage3_actual_master_local` demands are *not* extra geometric input: they are the
  selected family's own `T.disc_eq` / `T.sphere_eq` read at `b = T.flip k`, `d = T.radius k`.
  Compiled: `P1AFAB1_pendingGuideEqualities`, `P1AFAB1_actualMasterLocal_guides`,
  `P1AFAB1_pendingMoveWidth`.

**The exact remaining gap.** The residual is reduced to the single hypothesis
`P1AFAB1_pendingMoveAvailable`: the existence, at the *actual* pending Whitney disc `k`, of a
moving-sphere patch that deletes exactly the two labelled crossings of `k`. Everything else of
`P1ACassonSequentialPendingHyp` — the one-label deletion, the exact `excessMixed` bookkeeping, the
`ready` predicate with its three clauses, the fixity clause, and the pending-geometry update — is
compiled. A theorem with hypotheses is a reduction, not a closure: this is stated as PARTIAL, not PROVED.

Of the geometric inputs of the owner's `exists_stage3_actual_master_local`, the two guide equalities are now
**proved** (`P1AFAB1_actualMasterLocal_guides`); what remains open is the strict-interior clearance `hNoF`
(`∀ i x, W.wCore p ≠ (S.F₁ i).core x` — the whole-generic producer only supplies the weaker "no sheet double
point" clause), the transversality `htrG`, the no-double-point clause `hnoDp`, the arc clause `harc`, the
mixed-hit finiteness `hfinite`, and the foreign Whitney patch family `β`/`L` with its `hβ`/`hLF`/`htr`/
`hint`/`hunique`/`hclear` bundle.

Build commands and results:

```
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_SequentialPending4D
  → Build completed successfully (3773 jobs)   (2026-12-05T16:45Z)
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_PendingGeometryActualMaster4D
  → Build completed successfully (3771 jobs)   (2026-12-05T17:18Z)
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_PendingRule4D
  → Build completed successfully (3774 jobs)   (2026-12-05T17:23Z)
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_SequentialPendingResidual4D
  → Build completed successfully (3775 jobs)   (2026-12-05T17:36Z)
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_PendingGuides4D
  → Build completed successfully (3775 jobs)   (2026-12-05T17:56Z)
```

## G3 / G4 / G5 — OPEN

`P1AStage4TorusAttachments_piece` (A3's piece; A3 has 5 compiled `_A3_` modules, target open with 4
audited gaps), `P1AWhitneyCompletionHyp_piece` (A4's piece; A4 compiled `Accept/A4.lean` with two
compiled refutations of the earlier forms and 5 `_A4_` core modules), and
`Accept/FAB1.lean : fab1_closed : hP1A_v3` are not started. G5 is blocked on G2–G4.

Both A-lane handovers and A4's report have been read; no A-lane work has been duplicated.

## Honesty statement

Nothing in this report is claimed without a compiled Lean theorem whose `#print axioms`
shows only `propext, Classical.choice, Quot.sound`. The residuals listed in the STATUS
line are exactly the ones that are still open.
