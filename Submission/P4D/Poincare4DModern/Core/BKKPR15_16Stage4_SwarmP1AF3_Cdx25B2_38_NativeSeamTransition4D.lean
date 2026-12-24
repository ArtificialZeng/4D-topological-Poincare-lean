import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_76_WideNativeRadialExit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B1_SeamTransitionChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The torus transition is restricted to the very native base chart
used in the base turn. Compactness of its entire seam disk gives a
positive product box extending past unit normal radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Positive two-sided product neighborhood in the literal native
chart. No transition-chart existence assumption is used. -/
theorem cdx25B2_native_seam_transition
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (isB : Bool)
    {U : Set Euc4} (hU : IsOpen U)
    (hRet : cdx25B_nativeRetProduct (S1 := S1) k 1 ⊆ U) :
    let F := (S1.B.base k).F (S1.ρ k)
    let G := (S1.t k).torusMap j ∘ s31cMerTubeChart4D isB
    let z_s := ((S1.t k).seamParam j).symm (s31cMerTubeSeamPt isB)
    let a := (S1.C k).u j+(S1.δ k).1 j • z_s.1
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha,0]
    ∃ (V : Set Euc4) (T : Euc4 → Euc4) (d : ℝ),
      IsOpen V ∧ 0 < d ∧
      euc2ProdToEuc4 '' (Metric.closedBall p₀ d ×ˢ Metric.closedBall (0 : Euc 2) (1+d)) ⊆ V ∧
      ContDiffOn ℝ ∞ T V ∧ (∀ p ∈ V, Bijective (fderiv ℝ T p)) ∧ InjOn T V ∧
      (∀ p ∈ V, T p ∈ U ∧ F (T p) = G p) ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1 → T (euc2ProdToEuc4 (p₀,v)) = euc2ProdToEuc4 (a,v)) ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1 →
        let p := euc2ProdToEuc4 (p₀,v)
        (∀ w : Euc 2, fderiv ℝ T p (euc2ProdToEuc4 (0,w)) = euc2ProdToEuc4 (0,w)) ∧
        Bijective (s31cSeamBlockU T p) ∧
        inner ℝ (s31cSeamBlockU T p (WithLp.toLp 2 ![0,1])) z_s.1 = 0 ∧
        0 < inner ℝ (s31cSeamBlockU T p (WithLp.toLp 2 ![1,0])) z_s.1) := by
  intro F G z_s a p₀
  obtain ⟨V_F,W,T,hVF,hVFsub,hRetVF,hFinj,hW,hDisc,hTcd,hTbij,hTinj,hEq,hSeam,hDeriv⟩ :=
    s31c_seam_transition_chart S1 k j isB
  let V := W ∩ T ⁻¹' U
  have hV : IsOpen V := hTcd.continuousOn.isOpen_inter_preimage hW hU
  have hδ := (S1.C k).size_pos (S1.δ k)
  have hz := norm_eq_one_of_boundaryS1 z_s
  have ha_dist : ‖a - (S1.C k).u j‖ = (S1.δ k).1 j := by
    dsimp [a]
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hδ j).le,hz,mul_one]
  have ha1 : ‖a‖ ≤ 1 := by
    calc
      ‖a‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • z_s.1‖ := norm_add_le _ _
      _ = ‖(S1.C k).u j‖+(S1.δ k).1 j := by
        rw [norm_smul,Real.norm_of_nonneg (hδ j).le,hz,mul_one]
      _ ≤ 1 := by linarith [(S1.C k).size_half (S1.δ k) j]
  have haRet (l : Fin (S1.C k).g) : (S1.δ k).1 l ≤ ‖a-(S1.C k).u l‖ := by
    by_cases hl : l = j
    · subst l; exact ha_dist.ge
    · have hh := norm_add_le ((S1.C k).u j-a) (a-(S1.C k).u l)
      rw [sub_add_sub_cancel,show ‖(S1.C k).u j-a‖ = (S1.δ k).1 j by
        rw [norm_sub_rev,ha_dist]] at hh
      linarith [(S1.C k).size_gap (S1.δ k) (Ne.symm hl)]
  have hDiscV : s31cSeamDisc4D ⊆ V := by
    rintro _ ⟨⟨p,v⟩,⟨hp,hv⟩,rfl⟩
    have hp' : p = p₀ := hp
    subst p
    refine ⟨hDisc ⟨(p₀,v),⟨rfl,hv⟩,rfl⟩,?_⟩
    change T (euc2ProdToEuc4 (p₀,v)) ∈ U
    rw [hSeam v (mem_closedBall_zero_iff.mp hv)]
    exact hRet ⟨(a,v),⟨⟨ha1,haRet⟩,hv⟩,rfl⟩
  obtain ⟨e,he,hSub⟩ := s31cSeamDisc4D_isCompact.exists_thickening_subset_open hV hDiscV
  let d := e/4
  have hd : 0 < d := by positivity
  refine ⟨V,T,d,hV,hd,?_,hTcd.mono inter_subset_left,
    fun p hp => hTbij p hp.1,hTinj.mono inter_subset_left,?_,hSeam,hDeriv⟩
  · rintro _ ⟨⟨p,v⟩,⟨hp,hv⟩,rfl⟩
    apply hSub
    have hp' := mem_closedBall.mp hp
    rw [dist_eq_norm] at hp'
    have hv' := mem_closedBall_zero_iff.mp hv
    obtain ⟨w,hw,hdv⟩ : ∃ w : Euc 2, ‖w‖ ≤ 1 ∧ ‖v-w‖ ≤ d := by
      by_cases h : ‖v‖ ≤ 1
      · exact ⟨v,h,by simp [hd.le]⟩
      · have hn : 1 < ‖v‖ := lt_of_not_ge h
        let w := ‖v‖⁻¹ • v
        have hw : ‖w‖ = 1 := by
          dsimp [w]
          rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (by positivity)]
        refine ⟨w,hw.le,?_⟩
        have heq : v-w = (‖v‖-1) • w := by
          dsimp [w]
          rw [sub_smul,one_smul,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
        rw [heq,norm_smul,Real.norm_of_nonneg (by linarith),hw,mul_one]
        linarith
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p₀,w),⟨(p₀,w),
      ⟨rfl,mem_closedBall_zero_iff.mpr hw⟩,rfl⟩,?_⟩
    rw [dist_eq_norm]
    have hh := norm_euc2ProdToEuc4_sub_le p v p₀ w
    dsimp [d] at hp' hdv
    linarith
  · intro p hp
    exact ⟨hp.2,(hEq p hp.1).2⟩

omit [SecondCountableTopology M] in
/-- In the common native chart radial inequality proves separation of
the whole closed connector from the open base-turn annulus. -/
theorem cdx25B2_native_seam_radial_separation
    (F : Euc4 → M) {U : Set Euc4} (hF : InjOn F U)
    (A C : Cdx25B2RegularAnnulus M) (R : ℝ)
    (hA : A.F '' cdx25B_openAnnulus ⊆ F '' (U ∩ {p | R < ‖(euc4ToEuc2Prod p).2‖}))
    (hC : C.F '' cdx25B_annulus ⊆ F '' (U ∩ {p | ‖(euc4ToEuc2Prod p).2‖ ≤ R})) :
    Disjoint (A.F '' cdx25B_openAnnulus) (C.F '' cdx25B_annulus) := by
  rw [Set.disjoint_left]
  intro y hyA hyC
  obtain ⟨p,hp,hpy⟩ := hA hyA
  obtain ⟨q,hq,hqy⟩ := hC hyC
  have h := hF hp.1 hq.1 (hpy.trans hqy.symm)
  have ht : R < ‖(euc4ToEuc2Prod p).2‖ := hp.2
  have hqR : ‖(euc4ToEuc2Prod q).2‖ ≤ R := hq.2
  rw [h] at ht
  exact not_lt_of_ge hqR ht

#print axioms cdx25B2_native_seam_transition
#print axioms cdx25B2_native_seam_radial_separation
end Poincare4DModern.Core
