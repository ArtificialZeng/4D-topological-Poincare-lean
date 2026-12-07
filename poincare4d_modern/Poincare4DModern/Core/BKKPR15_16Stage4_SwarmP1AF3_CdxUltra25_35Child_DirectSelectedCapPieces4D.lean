import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_SelectedBodyLimit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_09_JointExteriorCorridor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_10A_CloseChildAPiece2_4D

/-! Direct construction at the literal selected-body level, with separate
model taper, punctured dual sphere and exterior framed annulus inputs.
The two abstract universal child factories are not used. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- Local, geometry-dependent model taper and local exterior annuli
suffice for the literal frozen witness. The residual geometric hypotheses
are restricted to the selected wide body, not arbitrary abstract bodies. -/
theorem cdxUltra25_round1_of_selectedLimit_tapers_annuli
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hTaper : ∀ D : CdxUltra25SelectedWideBodyData Sel,
      ∃ Spec : R2BSub25ChildAShellSpec D.Body,
        ∀ x j δ_t δ_w, 0 < δ_t → δ_t < Spec.δ_t_max x j →
          0 < δ_w → δ_w ≤ 1/8 → Nonempty (R2BChildAModelTaperData Spec x j δ_t δ_w))
    (hAnn : ∀ D : CdxUltra25SelectedWideBodyData Sel,
      ∀ x (j : Fin (D.Body.branch x).genus),
        ∃ Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
          (⋃ y, (D.Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((D.Body.branch x).target j)).1,
          Nonempty (Cdx25BExteriorAnnulusData D.Body x j Sph.D_sph)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  apply cdxUltra25_round1_of_selectedLimit_and_selectedChildren hFull probe hClear Sel hGuard hCaseA
  intro D
  obtain ⟨Spec,hF⟩ := hTaper D
  obtain ⟨chA⟩ := r2b_10a_childAPiece2_uncond (fun _ => le_rfl)
    Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep G D.Body Spec hF
  obtain ⟨chB⟩ := cdx25B_childB_of_exteriorAnnuli D.Body (hAnn D)
  exact ⟨chA,chB⟩

/-- The sphere existence may instead be supplied by the existing V2
sphere piece. Then the exact local annulus to any such sphere suffices. -/
theorem cdxUltra25_round1_of_selectedLimit_tapers_dual_annuli
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hTaper : ∀ D : CdxUltra25SelectedWideBodyData Sel,
      ∃ Spec : R2BSub25ChildAShellSpec D.Body,
        ∀ x j δ_t δ_w, 0 < δ_t → δ_t < Spec.δ_t_max x j →
          0 < δ_w → δ_w ≤ 1/8 → Nonempty (R2BChildAModelTaperData Spec x j δ_t δ_w))
    (hDual : S31CSub25DualSpherePieceV2)
    (hAnn : ∀ D : CdxUltra25SelectedWideBodyData Sel,
      ∀ x (j : Fin (D.Body.branch x).genus)
        (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
          (⋃ y, (D.Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((D.Body.branch x).target j)).1),
          Nonempty (Cdx25BExteriorAnnulusData D.Body x j Sph.D_sph)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  apply cdxUltra25_round1_of_selectedLimit_tapers_annuli hFull probe hε hεA hClear Sel
    hGuard hCaseA hTaper
  intro D x j
  obtain ⟨Sph⟩ := cdx25B_dualSphereV2_on_body hDual hFull probe hClear D.Body
    (s2bParBranchTorusIdx ((D.Body.branch x).target j)).1
  exact ⟨Sph,hAnn D x j Sph⟩

#print axioms cdxUltra25_round1_of_selectedLimit_tapers_annuli
#print axioms cdxUltra25_round1_of_selectedLimit_tapers_dual_annuli
end Poincare4DModern.Core
