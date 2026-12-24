import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B1_SeamTransitionChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_76_WideNativeRadialExit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Embed the existing full seam transition in the *same* native
injective base chart used by the actual sphere-to-base annulus.
Two separately injective chart domains are not implicitly identified. -/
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


theorem cdx25B_native_seam_retProduct (k : Qv.Q.S.κ)
    (j : Fin (S1.C k).g) (z : BoundaryS1) {v : Euc 2} (hv : ‖v‖ ≤ 1) :
    euc2ProdToEuc4 ((S1.C k).u j + (S1.δ k).1 j • z.1,v) ∈
      cdx25B_nativeRetProduct (S1 := S1) k 1 := by
  let a := (S1.C k).u j + (S1.δ k).1 j • z.1
  have hδ := (S1.C k).size_pos (S1.δ k) j
  have h1 : ‖a‖ < 1 := by
    calc
      ‖a‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • z.1‖ := norm_add_le _ _
      _ = ‖(S1.C k).u j‖ + (S1.δ k).1 j := by
        rw [norm_smul,Real.norm_of_nonneg hδ.le,norm_eq_one_of_boundaryS1 z,mul_one]
      _ < 1 := (S1.C k).size_in (S1.δ k) j
  have hj : ‖a-(S1.C k).u j‖ = (S1.δ k).1 j := by
    dsimp [a]
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hδ.le,norm_eq_one_of_boundaryS1 z,mul_one]
  refine ⟨(a,v),⟨⟨h1.le,?_⟩,mem_closedBall_zero_iff.mpr hv⟩,rfl⟩
  intro m
  by_cases hm : m = j
  · subst m; exact hj.ge
  · have hgap := (S1.C k).size_gap (S1.δ k) hm
    have htri := norm_sub_norm_le ((S1.C k).u m-(S1.C k).u j) (a-(S1.C k).u j)
    rw [show ((S1.C k).u m-(S1.C k).u j)-(a-(S1.C k).u j) = (S1.C k).u m-a by abel,
      norm_sub_rev ((S1.C k).u m) a,hj] at htri
    linarith

theorem cdx25B_common_native_seam_chart
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (isB : Bool)
    {U_nat : Set Euc4} (hU : IsOpen U_nat)
    (hSub : cdx25B_nativeRetProduct (S1 := S1) k 1 ⊆ U_nat) :
    let z := ((S1.t k).seamParam j).symm (s31cMerTubeSeamPt isB)
    let a := (S1.C k).u j + (S1.δ k).1 j • z.1
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha,0]
    ∃ (W : Set Euc4) (T : Euc4 → Euc4),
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
        0 < inner ℝ (s31cSeamBlockU T q₀ (WithLp.toLp 2 ![1,0])) z.1) := by
  intro z a p₀
  obtain ⟨V_F,W,T,hV,hVF,hRet,hFinj,hW,hDisc,hcd,hbij,hinj,hCompat,hSeam,hJac⟩ :=
    s31c_seam_transition_chart S1 k j isB
  let W' := W ∩ T ⁻¹' U_nat
  have hW' : IsOpen W' := hcd.continuousOn.isOpen_inter_preimage hW hU
  refine ⟨W',T,hW',?_,hcd.mono inter_subset_left,fun p hp => hbij p hp.1,
    hinj.mono inter_subset_left,fun p hp => ⟨hp.2,(hCompat p hp.1).2⟩,hSeam,hJac⟩
  rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
  change u = p₀ at hu
  subst u
  refine ⟨hDisc ⟨(p₀,v),⟨rfl,hv⟩,rfl⟩,?_⟩
  change T (euc2ProdToEuc4 (p₀,v)) ∈ U_nat
  rw [hSeam v (mem_closedBall_zero_iff.mp hv)]
  exact hSub (cdx25B_native_seam_retProduct (S1 := S1) k j z (mem_closedBall_zero_iff.mp hv))

end

/-- A uniform radial inequality in a common injective chart separates
the whole second annulus from the entire open first annulus. -/
theorem cdx25B_native_radial_separation {M : Type} {F : Euc4 → M} {U : Set Euc4}
    (hInj : InjOn F U) {a : ℝ} {A B : Set M}
    (hA : A ⊆ F '' (U ∩ {p | a < ‖(euc4ToEuc2Prod p).2‖}))
    (hB : B ⊆ F '' (U ∩ {p | ‖(euc4ToEuc2Prod p).2‖ ≤ a})) :
    Disjoint A B := by
  rw [Set.disjoint_left]
  intro y hy hz
  obtain ⟨p,hp,hyp⟩ := hA hy
  obtain ⟨q,hq,hyq⟩ := hB hz
  have heq := hInj hp.1 hq.1 (hyp.trans hyq.symm)
  have hlt : a < ‖(euc4ToEuc2Prod p).2‖ := hp.2
  have hle : ‖(euc4ToEuc2Prod q).2‖ ≤ a := hq.2
  rw [heq] at hlt
  exact (not_lt_of_ge hle) hlt

#print axioms cdx25B_native_seam_retProduct
#print axioms cdx25B_common_native_seam_chart
#print axioms cdx25B_native_radial_separation
end Poincare4DModern.Core
