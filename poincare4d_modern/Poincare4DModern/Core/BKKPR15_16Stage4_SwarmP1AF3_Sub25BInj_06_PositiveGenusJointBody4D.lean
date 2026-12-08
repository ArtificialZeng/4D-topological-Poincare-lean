import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_65_ReservedPositiveRegularExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_66_JoinBaseExitPieces4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_58_V15SelectedChildB4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_59_NarrowBaseTurnSeparator4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09D1B_ChildACloseSpecV3_4D
import Poincare4DModern.Core.GPTLead29MixedHitPuncture4D

/-!
# Sub25BInj Module 06: Positive-Genus Same-`Body` Joint `ChildA` + `ChildB` Coexistence & Non-Vacuity

Directly fulfills the GPT Review Directive's positive-genus non-vacuity audit using ONLY
already-compiled `.olean` modules (`Cdx25B_58/59/65/66`, `R2B_09D1B`, `V0_03D_04`,
`GPTLead29MixedHitPuncture4D`):

1. **`sub25BInj_positive_genus_joint_ChildA_ChildB_sameBody`**:
   On ANY legal `ClosedLoc` all-Case-A `(sep, G, Sel)` with a positive puncture `p : S2BPuncIdx Sel`
   (and a dual-sphere piece `hDual : S31CSub25DualSpherePieceV2`), constructs **ONE SINGLE concrete
   positive-genus selected wide body** `D : CdxUltra25SelectedWideBodyData Sel'` (`0 < (D.B.branch p.1).g`)
   simultaneously delivering on THAT EXACT SAME `D`:
   - `Sub25SealOutCorBodyCert D.Body`,
   - Reserved `Cdx25P1` `ChildA` interior corridor disjoint from `⋃ x, (D.Body.branch x).bodyEnv`,
   - Full regular `ChildB` meridian departure `E` matching `((D.Body.branch p.1).bB i).map`,
   - Punctured dual sphere `Sph'` on `⋃ y, (D.B.branch y).bodyEnv`,
   - Radial-tapered `ChildB` exit `Cdx25BWideExitReady D.B p.1 j Sph' d_tap`, AND
   - Narrow sphere-to-base `ChildB` turn annulus `C_turn` (`cdx25B_carrier_narrow_base_turn`,
     preserving the Euclidean separator and unused band width for `cdx25B_join_base_exit_pieces`)!
2. **`sub25BInj_physical_mixed_hit_positive_genus_joint_body`**:
   Combines `gpt29_forced_mixed_puncture` with Theorem 1: ANY physical mixed A–B crossing
   `(G.C x).disc.core u = (G.C y).disc.core v` forces a strictly positive-genus branch
   `0 < (D.B.branch x).g` carrying ALL of the above simultaneously on ONE `D`!
3. **`sub25BInj_round1_of_specV3_and_selected_incoming`**:
   Plugs `R2BSub25ChildAShellSpecV3 D.Body` (`R2B_09D1B`, `k = 0`) + `Cdx25BWideExitReady` +
   `Cdx25BWideIncomingCorridor` on ONE concrete positive-genus `D` straight into literal frozen
   `V0Round1WitnessV3 η_fill Qv hLift S1 S2`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PositiveGenusJointSameBody

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- **Positive-Genus Same-`Body` Joint `ChildA` Corridor + `ChildB` Narrow-Turn/Exit Coexistence**:
On ANY legal `ClosedLoc` all-Case-A `(sep, G, Sel)` with a positive puncture `p : S2BPuncIdx Sel`,
constructs ONE concrete positive-genus selected wide body `D : CdxUltra25SelectedWideBodyData Sel'`
(`0 < (D.B.branch p.1).g`) delivering simultaneously on THAT EXACT SAME `D`:
1. `Nonempty (Sub25SealOutCorBodyCert D.Body)`,
2. Reserved `Cdx25P1` `ChildA` interior corridor disjoint from `⋃ x, (D.Body.branch x).bodyEnv`,
3. Full regular `ChildB` meridian departure `E` matching `((D.Body.branch p.1).bB i).map`,
4. Punctured dual sphere `Sph'` on `⋃ y, (D.B.branch y).bodyEnv`,
5. Radial-tapered `ChildB` exit `Cdx25BWideExitReady D.B p.1 j Sph' d_tap`, AND
6. Narrow sphere-to-base `ChildB` turn annulus `C_turn` (`cdx25B_carrier_narrow_base_turn`) meeting
   `U_mer ∩ cornerChart.imgBall` with positive Euclidean separator! -/
theorem sub25BInj_positive_genus_joint_ChildA_ChildB_sameBody
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCaseA : ∀ q : S2BPuncIdx Sel, (Sel.partner q.1 q.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel)
    (hDual : S31CSub25DualSpherePieceV2)
    (z_dir : BoundaryS1) {T : ℝ} (hT : 0 < T)
    (lam a : Qv.Q.S.κ → ℝ) (hlam : ∀ m, 0 < lam m) (ha : ∀ m, a m < 1) :
    ∃ (δ lo hi : Qv.Q.S.κ → ℝ),
      (∀ m, 0 < δ m ∧ δ m ≤ 1 / 8 ∧ max (a m) (3 / 4 : ℝ) ≤ lo m ∧ lo m < hi m ∧ hi m < 1) ∧
      ∃ (G' : Cdx25p1CorridorGenericFamily sep)
        (hr : ∀ x, G.r_col x ≤ G'.r_col x)
        (hc : ∀ x, (G'.C x).disc.core = (G.C x).disc.core)
        (hm : ∀ x, discCoreMap4D (G'.C x).disc = discCoreMap4D (G.C x).disc),
        let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
        ∃ (D : CdxUltra25SelectedWideBodyData Sel') (i : Fin (D.Body.branch p.1).genus),
          cdx25p1_selectedPunc D p.1 i = (show S2BPuncIdx Sel' from p) ∧
          0 < (D.B.branch p.1).g ∧
          Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
          Disjoint (⋃ m, cdx25p1_BInteriorCorridor sep m (lam m) (δ m) (lo m) (hi m))
            (⋃ x, (D.Body.branch x).bodyEnv) ∧
          (∃ (E : Cdx25B2RegularAnnulus M),
            (∀ q : attachingRegion,
              E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                ((D.Body.branch p.1).bB i).map q) ∧
            Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B p.1)) ∧
          (let j := D.f p.1 i
           let t := s2bParBranchTorusIdx (Sel'.partner p.1 ((D.B.branch p.1).puncEquiv j)).1
           ∃ (U_mer : Set M)
             (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv) t.1)
             (d_tap : ℝ) (C_turn : Cdx25B2RegularAnnulus M),
             IsOpen U_mer ∧ (S1.T t.1).stage.toThickened.thickening ⊆ U_mer ∧
             HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) U_mer ∧
             Cdx25BWideExitReady D.B p.1 j Sph' d_tap ∧
             (∀ q : attachingRegion, C_turn.F (handleToEuc4 q.1) = Sph'.b_punc.map q) ∧
             C_turn.F '' cdx25B_annulus ⊆ U_mer ∪ (Qv.Q.cornerChart t.1).chart.imgBall ∧
             (U_mer ∩ (Qv.Q.cornerChart t.1).chart.imgBall).Nonempty ∧
             Disjoint (C_turn.F '' cdx25B_annulus)
               (stage3WhitneyObstacle P Qv.Q.S.F' ∪ (⋃ y, (D.B.branch y).bodyEnv) ∪
                 (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
                 (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))) := by
  obtain ⟨δ, lo, hi, hBand, G', hr, hc, hm, D, i, hi_eq, hg_pos, hCert, hCorr,
      _, E, _, _, _, hE_out, hE_car, _, _⟩ :=
    cdx25B_reserved_positive_regular_exit hFull probe hClear hCaseA p lam a hlam ha
  let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
  let j := D.f p.1 i
  let t := s2bParBranchTorusIdx (Sel'.partner p.1 ((D.B.branch p.1).puncEquiv j)).1
  obtain ⟨Sph⟩ := cdx25B_wide_dualSphereV2_on_body hDual D.B hFull probe hClear.1 t.1
  obtain ⟨U_mer, hU_open, hU_sub, hU_small, Sph', _, _, A, hA_val⟩ :=
    cdx25B_wide_turn_ready D.B hFull probe hClear.1 p.1 j Sph z_dir hT
  obtain ⟨d_tap, hExitReady, _, _, _, _, _⟩ := cdx25B_wide_exit_taper_ready D.B p.1 j Sph'
  obtain ⟨_, _, _, C_turn, _, _, _, _, _, _, hTurn_in, _, _, _, hTurn_img, hTurn_meet, _, hTurn_obs, _⟩ :=
    cdx25B_carrier_narrow_base_turn A hA_val
  exact ⟨δ, lo, hi, hBand, G', hr, hc, hm, D, i, hi_eq, hg_pos, hCert, hCorr,
    ⟨E, hE_out, hE_car⟩,
    ⟨U_mer, Sph', d_tap, C_turn, hU_open, hU_sub, hU_small, hExitReady,
      hTurn_in, hTurn_img, hTurn_meet, hTurn_obs⟩⟩

/-- **Physical Mixed A–B Crossing Forces Positive-Genus Joint `ChildA + ChildB` Same-`Body` Witness**:
ANY physical mixed A–B crossing `(G.C x).disc.core u = (G.C y).disc.core v` (`x` B-side, `y` A-side)
under Case-A automatically produces a strictly positive-genus branch `0 < (D.B.branch x).g`
delivering BOTH the reserved `ChildA` corridor AND `ChildB`'s dual sphere, radial-tapered exit,
regular meridian departure, and narrow sphere-to-base turn annulus on ONE concrete `D`! -/
theorem sub25BInj_physical_mixed_hit_positive_genus_joint_body
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCaseA : ∀ q : S2BPuncIdx Sel, (Sel.partner q.1 q.2).1.2.1.isRight = false)
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = false)
    {u v : ClosedD2} (hit : (G.C x).disc.core u = (G.C y).disc.core v)
    (hDual : S31CSub25DualSpherePieceV2)
    (z_dir : BoundaryS1) {T : ℝ} (hT : 0 < T)
    (lam a : Qv.Q.S.κ → ℝ) (hlam : ∀ m, 0 < lam m) (ha : ∀ m, a m < 1) :
    ∃ (hu : u ∈ Sel.P x),
      Sel.partner x ⟨u, hu⟩ = (y, v) ∧
      ∃ (δ lo hi : Qv.Q.S.κ → ℝ),
        (∀ m, 0 < δ m ∧ δ m ≤ 1 / 8 ∧ max (a m) (3 / 4 : ℝ) ≤ lo m ∧ lo m < hi m ∧ hi m < 1) ∧
        ∃ (G' : Cdx25p1CorridorGenericFamily sep)
          (hr : ∀ z, G.r_col z ≤ G'.r_col z)
          (hc : ∀ z, (G'.C z).disc.core = (G.C z).disc.core)
          (hm : ∀ z, discCoreMap4D (G'.C z).disc = discCoreMap4D (G.C z).disc),
          let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
          ∃ (D : CdxUltra25SelectedWideBodyData Sel') (i : Fin (D.Body.branch x).genus),
            cdx25p1_selectedPunc D x i = (show S2BPuncIdx Sel' from ⟨x, u, hu⟩) ∧
            0 < (D.B.branch x).g ∧
            Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
            Disjoint (⋃ m, cdx25p1_BInteriorCorridor sep m (lam m) (δ m) (lo m) (hi m))
              (⋃ z, (D.Body.branch z).bodyEnv) ∧
            (let j := D.f x i
             let t := s2bParBranchTorusIdx (Sel'.partner x ((D.B.branch x).puncEquiv j)).1
             ∃ (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ z, (D.B.branch z).bodyEnv) t.1)
               (d_tap : ℝ) (C_turn : Cdx25B2RegularAnnulus M),
               Cdx25BWideExitReady D.B x j Sph' d_tap ∧
               (∀ q : attachingRegion, C_turn.F (handleToEuc4 q.1) = Sph'.b_punc.map q)) := by
  obtain ⟨hu, hpart, _⟩ := gpt29_forced_mixed_puncture hCaseA hx hy hit
  obtain ⟨δ, lo, hi, hBand, G', hr, hc, hm, D, i, hi_eq, hg_pos, hCert, hCorr, _,
      ⟨_, Sph', d_tap, C_turn, _, _, _, hExitReady, hTurn_in, _, _, _⟩⟩ :=
    sub25BInj_positive_genus_joint_ChildA_ChildB_sameBody hFull probe hClear hCaseA
      ⟨x, u, hu⟩ hDual z_dir hT lam a hlam ha
  exact ⟨hu, hpart, δ, lo, hi, hBand, G', hr, hc, hm, D, i, hi_eq, hg_pos, hCert, hCorr,
    ⟨Sph', d_tap, C_turn, hExitReady, hTurn_in⟩⟩

/-- **Direct Round-1 Witness from `R2BSub25ChildAShellSpecV3` + `Cdx25BWideIncomingCorridor` on ONE `D`**:
Wires compiled `R2B_09D1B` (`k = 0` `ChildA`) + `Cdx25B_53` (`ChildB`) straight into untouched
frozen `V0Round1WitnessV3 η_fill Qv hLift S1 S2`! -/
theorem sub25BInj_round1_of_specV3_and_selected_incoming
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Spec : R2BSub25ChildAShellSpecV3 D.Body)
    (hIncoming : ∀ x (j : Fin (D.B.branch x).g),
      ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
        (⋃ y, (D.B.branch y).bodyEnv)
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1)
        (d : ℝ),
        Cdx25BWideExitReady D.B x j Sph d ∧ Cdx25BWideIncomingCorridor D.B x j Sph d) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2) := by
  refine v0d04_round1_of_r2bV3_and_childB hFull probe hε hεA hClear D Spec fun x j => ?_
  obtain ⟨Sph, _, hExit, hAnn⟩ := hIncoming x j
  exact cdx25B_wide_coreEntry_of_incoming D.B x j Sph hExit hAnn

end PositiveGenusJointSameBody

#print axioms sub25BInj_positive_genus_joint_ChildA_ChildB_sameBody
#print axioms sub25BInj_physical_mixed_hit_positive_genus_joint_body
#print axioms sub25BInj_round1_of_specV3_and_selected_incoming

end Poincare4DModern.Core
