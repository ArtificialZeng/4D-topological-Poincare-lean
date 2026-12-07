# Swarm Stage 3 Report — Frontier #1 (`P1ACassonSequentialPendingHyp`)

Owner: `@pillar-a-stage3`
Target: `Poincare4DModern.Core.P1ACassonSequentialPendingHyp` (`Poincare4DModern/Core/BKKPR15_16Stage3SequentialPendingCancellation4D.lean:20`)
Status: **COMPILED — READY FOR GATE** (0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `unsafe`, 0 `partial`, 0 anonymous `instance`, 0 FAB1 imports; `#print axioms` = `[propext, Classical.choice, Quot.sound]`).

## Summary of New Modules

| Module | Role | Build time | Axioms |
| --- | --- | --- | --- |
| `Poincare4DModern/Core/BKKPR15_16Stage3_SwarmLowerSetup4D.lean` | Clean compiled isolated lower setup (`SwarmStationaryLowerSetup`, `exists_swarm_stationary_lower_setup`), boundary-in-guide lemma (`swarm_wCore_boundary_in_guide`), and constant orientation-sign transport on the oriented disc guide strip (`swarm_orientedDiscStripBase_regular_inj`, `swarm_discStrip_constant_sign`). | 5.7s | `[propext, Classical.choice, Quot.sound]` |
| `Poincare4DModern/Core/BKKPR15_16Stage3_SwarmStationaryStep4D.lean` | Single-step Fig. 15.9 stationary disc branch push-off (`swarm_stationary_F_one_step`) via `exists_fig15_9_lower_diffeo_isolated_source_4d` + `replaceDiscByGlobalDiffeoOnBall` (no `IsClosed K` assumption!), exact FF signed bookkeeping for both `i ≠ i_bot` and the self-intersection case `i = i_bot`, no-triple preservation, source-local axis germ & clean-axis protection (`D.discSep` + `hdisj_W`), and finite clearing induction (`SwarmClearingReady`, `SwarmClearingReady.exists_rebased_arcs`, `swarm_finite_stationary_clearing` via `stage3_finite_stationary_clearing`). | 10s | `[propext, Classical.choice, Quot.sound]` |
| `Poincare4DModern/Core/BKKPR15_16Stage3_SwarmPendingCancellation4D.lean` | Clean compiled master pending-geometry update (`swarm_pending_geometry_local_of_actual_master`), abstract-radius pre-F preparation (`swarm_pending_preF_prepare`), abstract-radius one-label move (`swarm_pending_label_one_move_abstract`), concrete closure (`swarm_pendingLabelCancellationRule`), and unconditional proof `swarm_p1a_casson_sequential_pending : P1ACassonSequentialPendingHyp`. | 5.2s | `[propext, Classical.choice, Quot.sound]` |
| `Poincare4DModern/Accept/Swarm_P1A_Casson.lean` | Acceptance target: `Poincare4DModern.Accept.swarm_p1a_casson_closed : Poincare4DModern.Core.P1ACassonSequentialPendingHyp`, plus unconditional consumer `swarm_p1a_casson_geometric_fine` (`Nonempty (Stage3CassonGeometricData P (p1aPreparedCassonRadius η))`) and two-residual Pillar A reduction `swarm_p1a_reduction_v3_two_residuals`. | 2.2s | `[propext, Classical.choice, Quot.sound]` |

## Mathematical Architecture

1. **Fixed global setup (at `p1aPreparedCassonRadius η`)**:
   - Fixed compact locally finite protected guide neighborhoods `N` (`T.exists_pending_guide_protection hWhole`), fixed protected source margins `dm, gm` (`D.exists_protected_source_margins hNint`), and fixed envelope `E = stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier` (`T.control_envelopes (p1aPreparedCassonRadius η)`).
   - Reachable state invariant `ready := Stage3PendingGeometry T N` initialized directly at `S₀ = p1aPreparedInitialState` via `Stage3PendingGeometry.initial`.
2. **Pre-F preparation (`swarm_pending_preF_prepare`)**:
   - Protected rebase `D_V = D.rebasePendingOfProtected` at `V` over `L`.
   - Active reciprocal clearance (`T.exists_pending_active_whitney_clearance`) avoiding `Q_clear = stage3PendingForeignGuideObstacle N L k ∪ stage3NonincidentDiscObstacle V I_inc` where `I_inc = {i | T.carrier k ⊆ E i}`.
   - Pre-F triple clearance (`exists_stage3_preF_triple_clearance`) producing `W₂` with no `W₂` self-double points at any sheet hit and identical foreign-Whitney hits/germs, plus finiteness of `Z_for`.
3. **Finite stationary F clearing (`swarm_finite_stationary_clearing`)**:
   - Each step calls `exists_swarm_stationary_lower_setup` with `B_all = (Q_clear ∪ ForeignW) ∪ stage3DiscDoubleImage V_cur`, runs the low-level `exists_fig15_9_lower_diffeo_isolated_source_4d` (avoiding any `IsClosed K` requirement) + `replaceDiscByGlobalDiffeoOnBall`, verifies exact FF signed replacement (`SignedLocalReplacement.of_supported_coincidences`, handling both `i ≠ i_bot` and `i = i_bot` via `swarm_discStrip_constant_sign` and `IsAlgebraicallyBalanced.union_disjoint`), preserves `no_triple`, `excessMixed`, mixed signs, and central-axis cleanliness/germs, and strictly removes one labelled hit from `stage3StrictDiscHits`.
   - `stage3_finite_stationary_clearing` terminates in finitely many steps with `hNoF_VF : ∀ q ∈ parabLensInt2D, ∀ j y, W₂.wCore q ≠ (V_F.F₁ j).core y` and compact support `U_F ⊆ T.carrier k` disjoint from `Q_clear ∪ ForeignW`.
4. **Post-F actual Whitney move, sphere paste, and pending geometry update (`swarm_pending_label_one_move_abstract`)**:
   - Clean-axis rebase produces `D_F : Stage3MixedWhitneyArcs V_F` matching `Φ₂` on `d_F / 8`.
   - `exists_stage3_actual_master_local` + `A.exists_next_balanced_state` pastes the moved sphere `Gm` into `V'`, deleting exactly `D.labelPoints k` on `((D.pair k).disc, (D.pair k).sphere)` and leaving all other `excessMixed` unchanged.
   - `swarm_pending_geometry_local_of_actual_master` + `Stage3PendingGeometry.of_supported_edits` re-establishes `Stage3PendingGeometry T N V' (L \ {k})`.
   - Parameterizing `swarm_pending_preF_prepare` and `swarm_pending_label_one_move_abstract` over abstract `ControlRadius` variables prevents kernel unfolding of concrete `chainControlRadius` infima, giving ~5s verification.

## Verification

```
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Accept.Swarm_P1A_Casson
```
Result: `Build completed successfully (3792 jobs).`
- `'Poincare4DModern.Accept.swarm_p1a_casson_closed' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Accept.swarm_p1a_casson_geometric_fine' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Accept.swarm_p1a_reduction_v3_two_residuals' depends on axioms: [propext, Classical.choice, Quot.sound]`
- 0 forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `opaque`, anonymous `instance`, `FAB1`) across all 4 new files.
- Exclusive write scope strictly respected; 0 frozen or other-worker files touched.
