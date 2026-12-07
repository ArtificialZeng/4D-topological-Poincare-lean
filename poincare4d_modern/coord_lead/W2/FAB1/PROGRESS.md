# W2-FAB1 — PROGRESS

- 2026-12-05T13:55Z — START. Read PROMPT.md, coord_lead/RULES.md, W2/FRONTIER.md. Residual #1 =
  `Poincare4DModern.Core.P1ACassonPreparedActualCancellationHyp` (Core/BKKPR15_16Stage3ActualLocalCancellation4D.lean:17).
  Consumer: `p1a_casson_geometric_fine_of_prepared_actual` → Accept/P1A.lean.
  Next: unfold `Stage3SelectedMixedWhitneyFamily.actualInnerGenericity` and `.SingleCancellationRule`,
  then `exists_single_cancellation`, in
  Core/BKKPR15_16Stage3SelectedActualWhitneyFamily4D.lean and
  Core/BKKPR15_16Stage3PreparedLocalCancellation4D.lean.
- 2026-12-05T14:20Z — Read RULES/FRONTIER/INTERFACE_NOTES (P1A 13:45Z FAB1 coordination entry) and the
  residual's unfolding. Residual #1 = `∀ η P S D T, T.actualInnerGenericity → T.SingleCancellationRule`.
  `SingleCancellationRule` (Core/BKKPR15_16Stage3PreparedLocalCancellation4D.lean:55) demands a `good` predicate
  on Casson-scale Stage2 states plus, for every active pair (i,j) that is not clean, ONE new state with strictly
  smaller `excessMixed i j` cardinality, preserving all clean pairs and leaving all pairs whose support is disjoint
  from the pair support untouched. `actualInnerGenericity` (Core/BKKPR15_16Stage3SelectedActualWhitneyFamily4D.lean:35)
  is only inner-region transversality + old-sheet/guide avoidance — it says NOTHING about F-G mixed coincidences
  (excessMixed) nor about the outer transition band. NOTE: P1A owner lane states the old inner-only universality
  is too weak; they are replacing the residual. FAB1's assignment (13:45Z): the STATIONARY F BRANCH PUSH using
  `fig15_9_push_disc_off_whitney_avoiding_upper_4d` (Core/BKKPR15_16Stage3LowerPushOffAvoidUpper4D.lean:1534).
  Next: read `BKKPR15_16Stage3PendingPairBookkeeping4D` (PendingLabelCancellationRule) and the mixed-deletion
  bookkeeping, then design the FAB1 local F-push statement.
- 2026-12-05T14:45Z — Mapped the exact mathematical gap of residual #1 and the lane assignment.
  Findings: (a) the residual as typed is FALSE-ish: `actualInnerGenericity` carries no mixed F-G coincidence
  data, while `SingleCancellationRule` demands strict decrease of `excessMixed i j`; the F-branch push
  `fig15_9_push_disc_off_whitney_avoiding_upper_4d` (Core/BKKPR15_16Stage3LowerPushOffAvoidUpper4D.lean:1534)
  pushes a DISC off the Whitney core and creates TWO OPPOSITE-SIGN intersections with `Φ_col∘parabSheetF`
  — that is a change of the disc's own crossings with the F sheet, NOT a deletion of the F-G mixed label.
  It therefore does not delete a `pendingMixed` label by itself. (b) the label deletion machinery is already
  compiled in the SPHERE branch: `Stage2BalancedDETData.mixed_effect_of_spherical_patch`
  (Core/BKKPR15_16Stage3MovingSphereMixedDeletion4D.lean:33) deletes exactly the two labels of one pair,
  and `Stage3SelectedMixedWhitneyFamily.singleCancellation_of_pending`
  (Core/BKKPR15_16Stage3PendingPairBookkeeping4D.lean:155) turns one label deletion into `SingleCancellationRule`.
  (c) The stationary-F branch of the push is exactly what the owner lane asked FAB1 for, and its needed
  bookkeeping lemma `Stage2BalancedDETData.mixed_unchanged_of_disc_edit`
  (Core/BKKPR15_16Stage3SupportedSignedEdits4D.lean:148) exists: a compactly supported disc edit avoiding all
  G cores changes NO mixed label and NO sign.
  Next: state the FAB1 local F-push Prop: an exact `CInfFramedDisc` replacement D' with (i) D' = D outside a
  closed ball, (ii) D' avoiding the Whitney core on the whole F sheet near the pushed hit, (iii) two new
  opposite-sign transverse F-F intersections of D' with the F sheet Φ_col∘parabSheetF, (iv) the two new
  intersections being on the F sheet only, (v) the support avoiding every G core, and (vi) exactly one
  Whitney-core hit removed and no new one — and prove the mixed-label bookkeeping consequence
  (`mixed_signed_edits_of_disc_edit`) feeding `singleCancellation_of_pending`.
- 2026-12-05T14:58Z — Design fixed. The FAB1 deliverable is a LOCAL F-PUSH PROP that P1A's root can
  instantiate in the sequential producer. Design (all names in my own file, `_FAB1_` suffix):
  `P1AFAB1BranchPushData` (a Prop): given a stage-2 state V, an F-index i, a G-index j, a labelled mixed
  point p = (x,u) ∈ V.excessMixed i j, a Whitney disc W (FramedWhitneyDiscOnCollar4D) whose core meets the
  F sheet at x transversally, and a closed avoid set, there is a replacement F-family F' with
  (1) F' = F outside a closed disc ball (supported edit), (2) the support avoiding every G core,
  (3) the new F meets the F sheet in exactly two OPPOSITE-SIGN transverse points near the old hit,
  (4) NO new mixed F-G coincidences (so `excessMixed` is unchanged) — this is the lemma
  `Stage2BalancedDETData.mixed_unchanged_of_disc_edit` (already compiled) — and (5) no new triple points
  (`no_triple_of_supported_edit`, already compiled). This is exactly the "stationary F branch push" the owner
  lane asked for: the F branch is moved, G is untouched, the two new signed F-F crossings keep the algebraic
  balance of the F family (`SignedLocalReplacement`), and the mixed label set is untouched.
  Then the companion `P1AFAB1BranchPushBookkeeping` lemma assembles `Stage2BalancedDETData.after_signed_local_edit`
  for the edited F family (all invariants: FF/GG/FG signed replacements, no triple, diag point).
  Next: write the file and compile.
- 2026-12-05T15:05Z — FINAL DESIGN CHECK before writing Lean.
  Key geometric facts verified in the compiled code:
  * `Stage3MixedWhitneyArcs.orientedDiscStripMap k b (s,t,0,0)` is the F sheet over the strip, and equals
    `discCoreMap4D (S.F₁ (D.pair k).disc)` at the base point `discStripBase k` composed with `flipEuc2 b`
    (`BKKPR15_16Stage3OrientedStripCollars4D.lean:197,69`). The strip base is `D.discMap k ∘ stage3ArcAffine`,
    an injective C∞ regular map fixing the complement of the unit disc, so the strip image is an arc-like
    subset of the F sheet.
  * `Stage2BalancedDETData.mixed_unchanged_of_disc_edit` (SupportedSignedEdits4D:148) requires exactly
    `Disjoint U (⋃ j, Set.range (S.G₁ j).core)` and `CoreEditSupported (S.F₁ i).core (F i).core U`; it then gives
    equality of the mixed coincidence sets and equality of the mixed signs — i.e. a supported F edit that
    misses every G core leaves `excessMixed` and `fgLocalSign` EXACTLY unchanged.
  * `no_triple_of_supported_edit` (SupportedSignedEdits4D:120) gives the triple-free property of the edited
    family from the old one plus an inside-support check.
  * `Stage2BalancedDETData.after_signed_local_edit` (LocalEditBookkeeping4D:140) is the global invariant
    constructor; it needs FF, GG, FG `SignedLocalReplacement`s, the diag point and the no-triple property.
  * `SignedLocalReplacement.of_supported_coincidences` (SupportedSignedEdits4D:77) builds the FG replacement
    from supported coincidences.
  So the FAB1 deliverable is:
    `P1AFAB1BranchPushBookkeeping`: from a supported F edit (support U closed, disjoint from all G cores,
    supported edit of the F family) plus the FF signed replacement and the no-triple check, derive a new
    `Stage2BalancedDETData` with the SAME mixed coincidence sets and signs, and a named Prop
    `P1AFAB1SupportedDiscEditPreservesMixed` that the owner's sequential producer can apply after the
    Fig. 15.9 branch push.
- 2026-12-05T15:20Z — Read the owner's newest interface material (INTERFACE_NOTES 14:28Z "stationary F source
  annulus", and `BKKPR15_16Stage3SequentialPendingCancellation4D.lean` defining the NEW residual
  `P1ACassonSequentialPendingHyp`; the old residual #1 has been REPLACED and "need NOT be proved"). P1A also
  compiled `BKKPR15_16Stage3LowerPushOffIsolatedSource4D.lean`
  (`fig15_9_push_disc_off_whitney_isolated_source_4d`) — the strengthened local primitive with the far-annulus
  exclusion `∀ u ∈ closedBall u_q r_u0, discCoreMap4D D u ∈ K_supp → u ∈ ball u_q (r_u/2)`.
  My owned piece (stationary F branch edit + FF bookkeeping) is NOT yet built anywhere:
  `BKKPR15_16Stage3PendingGeometry4D.lean` has `Stage3PendingGeometry.of_supported_edits` (the state
  preservation) and `BKKPR15_16Stage3PendingDiscIncidence4D.lean` has
  `pendingDiscHitAgreement_of_supported_edit`, but there is NO lemma that turns the Fig.15.9 push output
  (D', K_supp, u_pos/u_neg, q_pos/q_neg) into (a) a `CoreEditSupported` F edit on the closed support K_supp,
  (b) the exact FF signed replacement with the two new opposite-sign F-F crossings, and (c) the new
  `Stage2BalancedDETData` with unchanged mixed sets and unchanged mixed signs.
  Next: write `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D.lean` with
    `P1AFAB1_BranchPushEdit` (the supported-edit conversion of the Fig. 15.9 output),
    `P1AFAB1_BranchPushFFReplacement` (exact FF signed replacement),
    `P1AFAB1_BranchPushState` (new Stage2BalancedDETData, mixed sets and signs unchanged),
  and publish the CLAIM in INTERFACE_NOTES before proving.
- 2026-12-05T15:05Z — (superseded entry kept for the record) design of the FAB1 deliverable.
- 2026-12-05T15:52Z — FIRST COMPILED BUILD of `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D.lean`.
  Command: `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D`
  Result: **Build completed successfully (3648 jobs)**; one linter warning (unused section variable) only.
  Theorems now compiled in this file:
    * `p1a_fab1_sign_eq_pm_one` — a nonzero `manifoldTransverseSign4D` is `+1` or `-1`;
    * `P1AFAB1_mixed_preserved_of_supported_edit` — a supported disc edit missing every dual
      core preserves the mixed coincidence sets AND the mixed signs exactly;
    * `P1AFAB1_excessMixed_eq_of_supported_edit` — the excess mixed coincidence SETS are
      literally equal before and after such an edit (pointwise equivalence);
    * `P1AFAB1_signed_insert_opposite_pair` — inserting two opposite-sign points into a finite
      signed coincidence set is a `SignedLocalReplacement`;
    * structure `P1AFAB1_PushData` (the Fig. 15.9 push output data, not yet populated from the
      compiled push theorem).
  Next: (i) extract `P1AFAB1_PushData` from the compiled `fig15_9_push_disc_off_whitney_isolated_source_4d`
  (no `sorry` allowed — the push output must be consumed directly); (ii) the FF signed replacement
  for the two new opposite-sign crossings; (iii) the new `Stage2BalancedDETData` via
  `after_signed_local_edit`; (iv) `P1AFAB1BranchPushBookkeeping` / `P1AFAB1SupportedDiscEditPreservesMixed`.
- 2026-12-05T15:40Z — **G1 COMPLETE (compiled).** File
  `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D.lean` builds cleanly:
  `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D`
  → **Build completed successfully (3648 jobs)**; only linter warnings (unused section variable,
  unused binder names). NO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`opaque` anywhere in the file.
  Compiled theorems (all with `#print axioms` = `[propext, Classical.choice, Quot.sound]`):
    `p1a_fab1_sign_eq_pm_one`, `P1AFAB1_mixed_preserved_of_supported_edit`,
    `P1AFAB1_excessMixed_eq_of_supported_edit`, `P1AFAB1_signed_insert_opposite_pair`,
    `P1AFAB1_PushData.crossingParams_ne`, `P1AFAB1_PushData.signs_pm_one`,
    `P1AFAB1_PushData.of_push`, `P1AFAB1_PushData.newPair_balanced`,
    `P1AFAB1BranchPushBookkeeping`, `P1AFAB1SupportedDiscEditPreservesMixed`.
  Key content: `P1AFAB1_PushData.of_push` consumes the compiled
  `fig15_9_push_disc_off_whitney_isolated_source_4d` and records its output (pushed disc `D'`, compact
  support `K_supp`, the two new crossings, their transverse/opposite signs, the supported-edit clause);
  `P1AFAB1BranchPushBookkeeping` then proves the exact Stage-2 consequence: the edited F family has the
  SAME mixed coincidence sets, the SAME mixed signs, and the SAME `excessMixed` sets as before, while
  the two new F–F crossings form an algebraically balanced opposite-sign pair.
  Next: G2 — frontier residual 1 `Poincare4DModern.Core.P1ACassonSequentialPendingHyp`
  (`Core/BKKPR15_16Stage3SequentialPendingCancellation4D.lean:20`).
- 2026-12-05T15:52Z — **trail files created**: `coord_lead/W2/FAB1/HANDOVER.md` (per-goal status OPEN/PROVED,
  file list with compile status, exact build command + last result, what is proved / NOT proved, exact next step)
  and `coord_lead/W2/FAB1/REPORT.md` (first line `STATUS: REDUCED (3 residuals: P1ACassonSequentialPendingHyp,
  P1AWhitneyCompletionHyp_piece, P1AStage4TorusAttachments_piece)`). INTERFACE_NOTES entry appended
  15:52Z reporting the actual compiled G1 names and the file path (the 14:35Z CLAIM entry listed provisional
  names; this one supersedes it). Next: G2 — compile the local pending-label move in a new
  `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_SequentialPending4D.lean`.
2026-12-05T16:45Z — G2 local step COMPILED CLEAN. New file `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_SequentialPending4D.lean`; build command
`PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_SequentialPending4D`
result: **Build completed successfully (3773 jobs)**. Compiled with `#print axioms` = [propext, Classical.choice, Quot.sound] each:
`P1AFAB1_pendingLabelPoints_signs`, `P1AFAB1_pendingLabelPoints_mem`, `P1AFAB1_mixedCut_eq_labelPoints`,
`P1AFAB1_mixedCut_eq_empty`, `P1AFAB1_pendingLabelDeletion`, `P1AFAB1_pendingLabelMove`,
`P1AFAB1_pendingLabelMove_ready`. No sorry/admit/axiom/native_decide/implemented_by/unsafe/opaque.
Content: the two labelled mixed crossings of a pending label carry signs +1/-1 and are distinct; the moving-sphere
patch's mixed cut is literally `D.labelPoints k` on the label's pair and empty elsewhere; the patch yields a state whose
`excessMixed` sets are the old ones minus `D.labelPoints k` on that pair and unchanged elsewhere, hence exactly
`D.pendingMixed (L \ {k})`. What is NOT proved: the geometric existence of the moving-sphere patch at the actual pending
Whitney disc (owner side) — the local step is stated with that as a hypothesis (a reduction, not a closure).
Next: G2 closure — wire the local step to the owner's compiled master-local machinery
(`Stage3ActualMasterLocalOutput.exists_next_balanced_state`, `exists_stage3_actual_master_local`) to build the `ready`
predicate of `PendingLabelCancellationRule`.
2026-12-05T17:18Z — Repaired the owner's non-compiling pending-geometry update. The owner file
`Poincare4DModern/Core/BKKPR15_16Stage3PendingGeometryActualMaster4D.lean` does NOT compile (3 syntax errors:
"No goals to be solved" at 76:6 and "Invalid ⟨...⟩ notation" at 99:16/99:29), so the statement
`stage3_pending_geometry_local_of_actual_master` is unavailable to every lane. FAB1 re-proved it verbatim in the new
file `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_PendingGeometryActualMaster4D.lean` as
`P1AFAB1_pending_geometry_local_of_actual_master` (statement unchanged; only the three syntax repairs). Build command
`PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_PendingGeometryActualMaster4D`
→ **Build completed successfully (3771 jobs)**; `#print axioms` = [propext, Classical.choice, Quot.sound]. No sorry/axiom.
The owner's file itself was NOT edited (FAB1 lane write-domain rule). The three repairs: (i) drop the redundant
`exact EventuallyEq.rfl` after `rw` (goal already closed); (ii) build the pending-W pair with `Subtype.mk` so the
expected type is determined; (iii) pass `hLL` explicitly to `stage3_pending_geometry_local_of_model`.
Next: use this repaired update together with `P1AFAB1_pendingLabelMove` to assemble the `ready` predicate of
`Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`.
2026-12-05T17:23Z — G2 RULE ASSEMBLY COMPILED CLEAN. New file
`Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_PendingRule4D.lean`; build command
`PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_PendingRule4D`
→ **Build completed successfully (3774 jobs)**. Compiled, `#print axioms` = [propext, Classical.choice, Quot.sound] each:
`P1AFAB1_pendingCarrier_subset_envelope`, `P1AFAB1_pendingCarrier_nonempty`,
`P1AFAB1_pendingMixed_remove_cases`, `P1AFAB1_pendingLabelCancellationRule`.
`P1AFAB1_pendingLabelCancellationRule` proves the full
`Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule` from the single hypothesis
`P1AFAB1_pendingMoveAvailable` (the existence of the one-label moving-sphere patch at the pending
Whitney disc). The `ready` predicate is `ready V L := (∀ i j, V.excessMixed i j = D.pendingMixed L i j) ∧
(∀ i, Stage3InitialCarrier V i ⊆ E i)` with `E = stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier`.
The rule's fixity clause is discharged because the moved G sheet is `j₀ = (D.pair k).sphere` and the premise
`Disjoint (T.carrier k) (E j₀)` is FALSE: `T.carrier k ⊆ E (D.pair k).sphere` (owner's compiled
`control_envelopes`) and `T.carrier k` is nonempty.
Remaining open for G2: the geometric existence of the moving-sphere patch, i.e. the hypothesis
`P1AFAB1_pendingMoveAvailable` at the actual pending W — owner's `exists_stage3_actual_master_local` +
`Stage3ActualMasterLocalOutput.exists_next_balanced_state` + the repaired pending-geometry update
`P1AFAB1_pending_geometry_local_of_actual_master`.
2026-12-05T17:36Z — G2: the frontier residual 1 (P1ACassonSequentialPendingHyp) is reduced to the single hypothesis P1AFAB1_pendingMoveAvailable; compiled clean in Core/BKKPR15_16Stage3_FAB1_SequentialPendingResidual4D.lean (3775 jobs). The residual's six genericity/finiteness hypotheses turn out to be unnecessary: the rule is assembled from the exact mixed bookkeeping plus the carrier containment.
2026-12-05T17:56Z — G2: the two guide equalities (hF, hG) required by the owner's exists_stage3_actual_master_local are NOT extra hypotheses: they follow from the selected family's own T.disc_eq / T.sphere_eq at b = T.flip k, d = T.radius k. Compiled clean in Core/BKKPR15_16Stage3_FAB1_PendingGuides4D.lean (3775 jobs): P1AFAB1_pendingGuideEqualities, P1AFAB1_actualMasterLocal_guides, P1AFAB1_pendingMoveWidth.
2026-12-05T19:18Z — G2: the owner's actual-master output is *exactly* FAB1's one-label pending move. Compiled clean in Core/BKKPR15_16Stage3_FAB1_ActualMasterBridge4D.lean (3774 jobs): P1AFAB1_actualMaster_mixedCut_eq_labelPoints, P1AFAB1_actualMaster_nextState_is_pendingMove. The owner's V.excessMixed = S.excessMixed \ p1aMixedCut ... clause is literally the deletion clause of the pending rule (mixed cut = D.labelPoints k on the label's own pair, empty elsewhere), and V.F₁ = S.F₁, V.G₁ = S.replaceSphereFamily j₀ Gm is the fixity clause.
2026-12-05T20:12Z — G2: the radius transport needed to run the actual master at the Casson radius is COMPILED. Core/BKKPR15_16Stage3_FAB1_WhitneyArcsTransport4D.lean (3682 jobs): the mixed Whitney arcs transport literally from the balanced state S to the weakened state S.weakenForCasson (p1aPreparedBalancedRadius_le_casson η), because weakenForCasson changes only the diameter bounds and leaves F₁, G₁, diag_dual_pt, discCrossBad, sphereCrossBad literally unchanged. Compiled: P1AFAB1_weaken_F1/_G1/_diag/_discCrossBad/_sphereCrossBad, P1AFAB1_transportCrossPair, P1AFAB1_transportArcs, P1AFAB1_transportArcs_labelPoints, P1AFAB1_transportArcs_pendingMixed, P1AFAB1_transportArcs_excessMixed. This removes the concrete blocker recorded at 19:18Z.
2026-12-05T21:20Z — G2 (radius bookkeeping): the mixed Whitney arcs now transport LITERALLY from the prepared balanced state S to the prepared Casson state S.weakenForCasson (p1aPreparedBalancedRadius_le_casson η). New compiled file Core/BKKPR15_16Stage3_FAB1_WhitneyArcsTransport4D.lean (3682 jobs, axioms clean): P1AFAB1_weaken_F1, P1AFAB1_weaken_G1, P1AFAB1_weaken_diag, P1AFAB1_weaken_discCrossBad, P1AFAB1_weaken_sphereCrossBad (all `rfl`), P1AFAB1_transportCrossPair, P1AFAB1_transportArcs, P1AFAB1_transportArcs_pair/_pairDisc/_pairSphere/_labelPoints/_pendingMixed, P1AFAB1_transportArcs_excessMixed. This removes the mathematical obstacle but NOT the elaboration obstacle: stating `Stage3ActualMasterLocalOutput (P1AFAB1_transportArcs (p1aPreparedBalancedRadius_le_casson η) D) k β L C₀` times out in isDefEq even at 8 000 000 heartbeats, because the structure's implicit `S`/`δ` must be unified against `S.weakenForCasson …` and Lean then unfolds `stage3WhitneySourceRadius` (nested `chainControlRadius` = `infConvFun` with real-arithmetic bounds) on both sides. Isolated by bisection: the transport term itself elaborates fine (A2/A3 probes); the master over the TRANSPORTED arcs does not (V4); the master over the BALANCED arcs does (A4/A5). Next: avoid the unification by never mentioning `weakenForCasson` in a type that must be inferred.
2026-12-05T22:35Z — G2 (elaboration): found the workaround for the `isDefEq` blow-up. Writing the transported arcs DIRECTLY in the type of `Stage3ActualMasterLocalOutput` times out (8 000 000 heartbeats) because Lean must decide `Stage3MixedWhitneyArcs (S.weakenForCasson …) =?= Stage3MixedWhitneyArcs V` for a state variable V, which forces unfolding `stage3WhitneySourceRadius` (a tower of `chainControlRadius` = `infConvFun` with real-arithmetic bounds) on both sides. The fix: hold the transported arcs in a FIELD of a structure — `structure P1AFAB1_CassonArcs (S) (D) where arcs : Stage3MixedWhitneyArcs (S.weakenForCasson (δ' := p1aPreparedCassonRadius η) (p1aPreparedBalancedRadius_le_casson η))` — so the field type is checked ONCE at construction and the actual-master output is then stated over the field (`Stage3ActualMasterLocalOutput X.arcs k β L C₀` elaborates in milliseconds). New file Core/BKKPR15_16Stage3_FAB1_CassonArcsPackage4D.lean (in progress). Recorded for later provers: (a) pinning the implicit radius `δ' := p1aPreparedCassonRadius η` is necessary but not sufficient; (b) the `hκ : arcs.κ = D.κ` equation field is itself expensive (Lean must unfold the arcs to check it) and is being replaced by an explicit `κ` parameterisation; (c) `P1AFAB1_transportArcs_pairDisc` etc. cannot be applied with `(δ' := …)` at that call site — the mismatch is in the *application*, not the transport.
2026-12-05T22:20Z — G2 (elaboration): ROOT CAUSE of the `isDefEq` blow-up identified. At an ABSTRACT radius `δc` the transport is free: `P1AFAB1_transportArcs (δ' := δc) h D` has `κ = D.κ` by `rfl`, `pair k).disc = (D.pair k).disc` by `rfl`, `labelPoints k = D.labelPoints k` by `rfl`, and `Stage3ActualMasterLocalOutput (P1AFAB1_transportArcs (δ' := δc) h D) k β L C₀` elaborates in milliseconds. At the CONCRETE radius `p1aPreparedCassonRadius η` every one of those checks times out in `isDefEq`/`whnf`, because the concrete radius is `stage3WhitneySourceRadius (p1aPreparedDiscWhitneyRadius η)` = a tower of `chainControlRadius` = `infConvFun` with real-arithmetic bounds, and Lean unfolds it on both sides of the comparison. Note the *proof* term is not the problem: replacing `p1aPreparedBalancedRadius_le_casson η` by an opaque variable of the same type does not help, because the radius term itself (not the hypothesis) is what gets unfolded. Consequence for later provers: any statement that mentions `p1aPreparedCassonRadius η` or `p1aPreparedBalancedRadius η` *as a term to be defeq-compared* is expensive; keep such radii abstract (as a variable) and instantiate only in a `theorem` body, never in a type that must be unified.
2026-12-05T23:36Z — G2 elaboration diagnosis (root cause, bisected): the *κ-equality* at the
  concrete prepared-Casson radius is what costs, not the radius tower itself. `κ : Type` is a
  `Type`-valued field of `Stage3MixedWhitneyArcs`, so `(transportArcs …).κ = D.κ` needs `Sort`
  unification, which forces Lean's unifier to unfold the whole structure *including* the
  `Stage2BalancedDETData.weakenForCasson` state argument; with the concrete radius
  `p1aPreparedCassonRadius η` in that argument this search does not terminate (8 000 000
  heartbeats). WORKING PATTERN: keep the radius ABSTRACT (`δc` a variable) in the transport
  *definition*, prove the κ/pair/label facts there by `rfl` (milliseconds), then *instantiate*
  at the concrete radius in a separate step — the instantiation of a `Prop` is cheap because
  nothing has to be unified. Compiled this session:
  `P1AFAB1_transportAt` (abstract-radius transport def) and `P1AFAB1_transportAt_kappa`
  (κ equality at the abstract radius) in the probe file. Still open: the owner's actual-master
  output over the transported arcs at the concrete radius (its `D` slot still forces the
  unification).
- 2026-12-05T23:59Z — G2: **the actual master runs at the BALANCED radius** (new file `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_BalancedMaster4D.lean`, COMPILED CLEAN, all six `#print axioms` = `[propext, Classical.choice, Quot.sound]`). Root cause of the earlier transport dead-end: `Stage3MixedWhitneyArcs.κ` is a **Type-valued** field, so any reindexing of transported arcs forces `Sort` unification and the `isDefEq` search does not terminate (8M heartbeats; `rw`/`subst` on the reindexing hypothesis costs the same). The fix is structural, not a unification trick: the guide equalities `T.disc_eq`/`T.sphere_eq`, the genericity package `T.actualWholeGenericity` and the mixed-hit finiteness all live at the **balanced** radius (the radius of `S` and `D`), and `Stage3ActualMasterLocalOutput.exists_next_balanced_state` is stated at the radius of the state it is instantiated with — so the master must be run at the balanced radius and the Casson-radius state obtained afterwards by the owner's own `weakenForCasson`. New compiled theorems: `P1AFAB1_pendingF_transversality`, `P1AFAB1_pendingG_transversality`, `P1AFAB1_pendingNoSheetDoublePoint`, `P1AFAB1_pendingArcAvoidance`, `P1AFAB1_pendingMixedHitFinite`, `P1AFAB1_balancedMaster_exact_inputs` (the exact input list of the owner's `exists_stage3_actual_master_local` at a pending disc, with `W := T.framed k`, `Φ := T.collar k`, `b := T.flip k`, `d := T.radius k`, and the guide equalities discharged by the already-compiled `P1AFAB1_actualMasterLocal_guides`).
2026-12-06T00:49Z — G2 architecture: root cause of the divergence isolated and fixed. The
  `isDefEq`/`whnf` timeouts are NOT caused by the radius tower itself but by *definitional
  unfolding of the weakened state* in unification positions. Bisection results (all compiled):
  (a) the owner's `exists_next_balanced_state` and `exists_stage3_actual_master_local` are
  callable at the CONCRETE balanced radius (probe Q) — no divergence;
  (b) a full statement at the CONCRETE Casson radius with `sorry` proof elaborates fine
  (probes M/N/O/R) — the *statement* is never the problem;
  (c) the divergence appears only when a *proof* forces `rfl`/projection unfolding of the
  weakened state (`rfl` on `excessMixed` at the concrete radius diverges: probe at
  `PendingMoveWiring4D.lean` timed out; the same goal proved by the owner's lemma
  `Stage2BalancedDETData.excessMixed_weakenForCasson` compiles);
  (d) `set_option maxHeartbeats N in` placed *before a docstring* is silently ignored — it
  binds to the docstring command, not the theorem; the option must precede the docstring.
  Also established: `hasControlDiameter_mono_radius` goes the WRONG way for the balanced
  radius (balanced ≤ Casson, so Casson-diameter does NOT imply balanced-diameter), so the
  owner's paste step — whose `F₁_small`/`G₁_small` need `HasControlDiameter r δ (E i)` at the
  *state's* radius — cannot run at the balanced radius with the Casson-radius envelope.
  Consequently the master must run at the CASSON radius, with the arcs and the selected
  family transported. Verified by probe AA: the transported family
  `Stage3SelectedMixedWhitneyFamily (P1AFAB1_transportArcs …) (p1aPreparedMixedWhitneyRadius η)`
  *typechecks* at the concrete Casson radius — the transport architecture is sound, and only
  the `rfl`-style equalities across states diverge.
2026-12-06T02:21Z — **Root cause of every transport divergence pinned down by bisection.**
The transport of the mixed Whitney arcs across `weakenForCasson` diverges at
`isDefEq` (never `whnf`), survives 2 000 000 heartbeats, and is caused by the
*radius term* sitting in a unification position.  Measured matrix (all with
`lake build`, toolchain 4.35.0):

| statement | radius | outcome |
|---|---|---|
| `((transportArcs …).pair k).disc = (D.pair k).disc` | **abstract** `δc` | **compiles (1.9 s)** |
| same | concrete `p1aPreparedCassonRadius η` | **diverges** |
| `(transportArcs …).κ = D.κ` | concrete | compiles **only** as a `theorem` with a *lemma* proof; `rfl` and the `example` form both diverge |
| `P1AFAB1_weaken_F1` / `_G1` at the concrete radius | concrete | compile (`rfl`) |
| `Stage3InitialCarrier` of the weakened state | concrete | diverges as `rfl`; compiles as `change` + `rw [hF, hG]` with the owner's `P1AFAB1_weaken_F1/_G1` lemmas |

So: (a) the transport *architecture* is not the problem — the *unification* is;
(b) the fix at the state level is to use the owner's lemmas rather than `rfl`;
(c) the fix at the arc level is to **keep the radius abstract** wherever a
comparison is needed — which is only possible if the *consumer* is stated at
an abstract radius.

Consequence for the architecture (revised): the master must run at the
**balanced** radius (the radius the owner's producer forces), on the
**original** arcs `D` — the pending rule's `D.pair k` and `D.labelPoints k`
are the original ones, so no transport is needed at all in the rule's
conclusion.

Second finding: the envelope's control diameter at the **balanced** radius is
*not* obtainable from the owner's `control_envelopes` (which gives it at the
Casson radius, and `hasControlDiameter_mono_radius` goes the wrong way).
It *is* obtainable from the owner's `anchored_control_envelopes` read at
`ε = p1aPreparedMixedWhitneyRadius η` and then lowered, because
`balanced ≤ mixed`.  The scale budget `balanced ≤ chain (chain mixed 3) 2`
and the carrier smallness `chain mixed 3 ≤ mixed` both compile.

Third finding: `p1aPreparedMixedWhitneyRadius η` is *definitionally*
`chainControlRadius (p1aPreparedCassonRadius η) 3` (`rfl`), which is why the
owner's `control_envelopes` can be instantiated at the Casson radius.

New file `Poincare4DModern/Core/BKKPR15_16Stage3_FAB1_TransportObstruction4D.lean`
records the diagnosis as compiled lemmas (label type, excess mixed, families,
carrier, cross-bad sets at the concrete Casson radius).

## 2026-12-06T02:52Z — decisive structural diagnosis of the G2 gap

### 1. The transport is not the blocker; the *radius* is.

`Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule` quantifies
over states at the **prepared Casson** radius `p1aPreparedCassonRadius η`,
while `Stage3MixedWhitneyArcs` lives over the **balanced** radius
`p1aPreparedBalancedRadius η`.  The weakening
`Stage2BalancedDETData.weakenForCasson` bridges the two and changes *only*
`F₁_small`/`G₁_small`; `F₁`, `G₁`, `diag_dual_pt`, `discCrossBad`,
`sphereCrossBad`, `excessMixed` and the initial carrier are literally
unchanged (compiled in `…_FAB1_TransportObstruction4D.lean`).

The transport of the arcs themselves is *literal* — every field of
`Stage3MixedWhitneyArcs` mentions the state only through those five unchanged
fields.  The earlier divergences were an **elaborator** artefact, not a
mathematical one: `Stage3MixedWhitneyArcs` has a `Type`-valued field `κ`,
so any statement that *indexes* by a label forces `Sort` unification, which
unfolds the state — and hence the concrete radius term `chainControlRadius`,
an infimum over `HalfLine` — and the `isDefEq` search does not terminate.
Compiling the *same* facts as `theorem`s with lemma proofs (never `example`,
never `rfl`) avoids the divergence.

**Consequence:** the master must run at the **balanced** radius on the
*original* arcs `D`, and the resulting state is then weakened to the prepared
Casson radius.  No transport of label-indexed data is needed.

### 2. The envelope cannot be lowered to the balanced radius.

`hasControlDiameter_mono_radius` goes **small → large**: a bound at radius
`δ` is a bound at any *larger* radius `ε ≥ δ`.  The owner's
`control_envelopes` produces the envelope with control diameter at the
**prepared Casson** radius.  Since
`p1aPreparedBalancedRadius η ≤ p1aPreparedCassonRadius η`, that bound
**cannot** be lowered to the balanced radius.

The same obstruction blocks the alternative route through the owner's
`anchored_control_envelopes`, whose `hWsmall` demands the carriers be
control-small at `chainControlRadius ε 3`, while
`Stage3SelectedMixedWhitneyFamily.carrier_small` states smallness only at
the mixed Whitney radius `δW = p1aPreparedMixedWhitneyRadius η`.  Since
`chainControlRadius ε 3 ≤ ε`, and `chainControlRadius (mixed) 3` is
*strictly smaller* than `mixed`, the bound at `mixed` cannot be weakened
down to `chain (mixed) 3`.  So `P1AFAB1_carrier_small_chainMixed` as typed
was **false**, and its elaboration timeout was the unifier failing to see
that.

This is a *genuine* gap in the owner's scale budget, not an elaboration
artefact: the prepared radius tower spends its links on the *Casson* stage
and the *mixed Whitney* stage, and the *balanced* stage — which is the
radius of the state the arcs live over — has no envelope budget of its own.

### 3. `hEsmall` is needed only at the *state* radius, and it is used
###    only for `F₁_small`/`G₁_small`.

In `Stage2BalancedDETData.after_signed_local_edit`,
`hEsmall : ∀ i, HasControlDiameter r δ (E i)` is consumed *only* as
`F₁_small := fun i => (hEsmall i).mono (hFcarrier i)` and
`G₁_small := fun i => (hEsmall i).mono (hGcarrier i)`.  So the envelope's
control diameter is needed exactly at the radius of the state being edited.

### 4. The genuine G2 geometric gaps (independent of the radius issue).

`P1AFAB1_balancedMaster_exact_inputs` (compiled) enumerates the owner's
`exists_stage3_actual_master_local` inputs.  Of these:

* `htrG`, `hnoDp`, `harc` are the owner's compiled
  `Stage3SelectedMixedWhitneyFamily.actualWholeGenericity` clauses 2, 3, 4.
* `hfinite` is the residual hypothesis of `P1ACassonSequentialPendingHyp`.
* **`hNoF` is NOT available.**  It is
  `∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2), W.wCore p ≠ (S.F₁ i).core x` —
  *strict clearance* of the Whitney core from the F sheets.  Genericity
  clause 1 gives only **transversality** to the F sheet
  (`IsManifoldTransverseAt 4`), and in 4D two complementary 2-planes may meet
  in a point, so transversality does **not** forbid coincidence.  A
  `grep` over `BKKPR15_16Stage3*.lean` confirms `hNoF` appears only inside
  `exists_stage3_actual_master_local` and the owner's paste/pending-geometry
  files: **no compiled lemma anywhere produces `hNoF` from
  `actualWholeGenericity`.**
* **The foreign family `β` is NOT available.**  It must come with `hβ`
  (smoothness), `hLF` (local finiteness), `htr` (transversality), `hint`
  (interiority), `hunique` (uniqueness) and `hclear` (clearance from the
  core union).  The owner's
  `Stage3SelectedMixedWhitneyFamily.exists_pending_active_whitney_clearance`
  builds a *narrowed* framed disc `W` with `W.wCore = φ ∘ (T.framed k).wCore`
  for a diffeomorphism `φ`, but it produces **no** `β`, and its `W` is not
  `T.framed k`.
* `L : Set M` with `hL : IsClosed L` and
  `hLc : Disjoint (W.wCore '' parabLens2D) L` is likewise not produced.

So G2 reduces to three geometric obligations that no compiled lemma in the
repository discharges:
(G2-a) strict F-sheet clearance `hNoF` of the pending Whitney core;
(G2-b) the foreign Whitney patch family `β` with its six hypotheses;
(G2-c) the closed obstacle `L` disjoint from the core.

### 5. Repaired statements required by the truth-first rule.

Per GOALS.md, where a statement is false as typed, FAB1 must compile a
refutation and then a proof of a repaired statement.  The two false
statements found in this session are recorded in
`…_FAB1_BalancedEnvelope4D.lean`:
`P1AFAB1_carrier_small_chainMixed` (false: a bound at `mixed` cannot be
weakened to the *smaller* `chain (mixed) 3`), and the corresponding
`hEsmall_balanced` step of the pending-move wiring.
