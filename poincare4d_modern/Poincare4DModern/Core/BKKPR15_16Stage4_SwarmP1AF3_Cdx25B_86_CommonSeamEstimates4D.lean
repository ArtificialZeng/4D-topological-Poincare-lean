import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A0_SeamTransition4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_78_CommonNativeSeamChart4D

/-! The quantitative transition estimates are now instantiated in
the *same* native chart domain as the actual incoming base annulus.
The exact transition across the Stage-1 seam remains intact. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}


theorem cdx25B_common_seam_transition_estimates
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (isB : Bool)
    {U_nat : Set Euc4} (hU : IsOpen U_nat)
    (hSub : cdx25B_nativeRetProduct (S1 := S1) k 1 ⊆ U_nat) :
    let z := ((S1.t k).seamParam j).symm (s31cMerTubeSeamPt isB)
    let a := (S1.C k).u j + (S1.δ k).1 j • z.1
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha,0]
    ∃ (W : Set Euc4) (T : Euc4 → Euc4) (δ₀ ε₀ c_A M_T M_st : ℝ),
      IsOpen W ∧ s31cSeamDisc4D ⊆ W ∧
      ContDiffOn ℝ ∞ T W ∧
      (∀ p ∈ W, Function.Bijective (fderiv ℝ T p)) ∧ InjOn T W ∧
      (∀ p ∈ W, T p ∈ U_nat ∧
        (S1.B.base k).F (S1.ρ k) (T p) = (S1.t k).torusMap j (s31cMerTubeChart4D isB p)) ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1 → T (euc2ProdToEuc4 (p₀,v)) = euc2ProdToEuc4 (a,v)) ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1 →
        let q₀ := euc2ProdToEuc4 (p₀,v)
        (∀ dv : Euc 2, fderiv ℝ T q₀ (euc2ProdToEuc4 (0,dv)) = euc2ProdToEuc4 (0,dv)) ∧
        Function.Bijective (s31cSeamBlockU T q₀) ∧
        inner ℝ (s31cSeamBlockU T q₀ (WithLp.toLp 2 ![0,1])) z.1 = 0 ∧
        0 < inner ℝ (s31cSeamBlockU T q₀ (WithLp.toLp 2 ![1,0])) z.1) ∧
      0 < δ₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1/4 ∧ 0 < c_A ∧ 1 ≤ M_T ∧ 1 ≤ M_st ∧
      (∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st) ∧
      childBAnnProdBox p₀ (2*δ₀) (1+2*ε₀) ⊆ W ∧
      (∀ q ∈ childBAnnProdBox p₀ δ₀ (1+ε₀),
        (∀ h : Euc 2, c_A*‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
        Function.Bijective (euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)) ∧
        ‖fderiv ℝ T q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T) ∧
      (∀ q₁ ∈ Metric.closedBall p₀ δ₀, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1+ε₀),
        ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q₁,v))).comp childBAnnInr4)‖ ≤
          M_T*(‖q₁-p₀‖+max 0 (‖v‖-1)) ∧
        ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q₁,v))).comp childBAnnInr4) -
          ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T*(‖q₁-p₀‖+max 0 (‖v‖-1)) ∧
        ‖euc4FstCLM (T (euc2ProdToEuc4 (q₁,v)))-a‖ ≤
          2*M_T*(‖q₁-p₀‖+(max 0 (‖v‖-1))^2) ∧
        ‖euc4SndCLM (T (euc2ProdToEuc4 (q₁,v)))-v‖ ≤
          2*M_T*(‖q₁-p₀‖+(max 0 (‖v‖-1))^2)) := by
  intro z a p₀
  obtain ⟨W,T,hW,hDisc,hcd,hbij,hinj,hCompat,hSeam,hJac⟩ :=
    cdx25B_common_native_seam_chart k j isB hU hSub
  obtain ⟨_,δ₀,ε₀,c_A,M_T,hδ,hε,hε',hc,hM,hBox,hEst,hDeriv⟩ :=
    childBAnn_seamTransition_estimates T hW p₀ a hDisc hcd hbij
      (fun v hv => hSeam v (mem_closedBall_zero_iff.mp hv))
  obtain ⟨M_st,hSt,hStderiv⟩ := childBAnn_smoothTransition_deriv_bound
  exact ⟨W,T,δ₀,ε₀,c_A,M_T,M_st,hW,hDisc,hcd,hbij,hinj,hCompat,hSeam,hJac,
    hδ,hε,hε',hc,hM,hSt,hStderiv,hBox,hEst,hDeriv⟩

end
#print axioms cdx25B_common_seam_transition_estimates
end Poincare4DModern.Core
