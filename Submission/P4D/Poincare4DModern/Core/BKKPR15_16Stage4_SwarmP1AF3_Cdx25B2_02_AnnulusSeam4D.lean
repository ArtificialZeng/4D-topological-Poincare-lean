import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_01_AnnulusReparam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Full framed annular seam composition with a prescribed smoothing room.
Both original boundary maps are preserved, with no framing-radius loss. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

structure Cdx25B2RegularAnnulus (M : Type) [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] where
  U : Set Euc4
  F : Euc4 → M
  hU : IsOpen U
  hSub : cdx25B_annulus ⊆ U
  hcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U
  hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)
  hinj : InjOn F cdx25B_annulus

lemma cdx25B2_precomp_regular
    {U V : Set Euc4} {F : Euc4 → M} {J : Euc4 → Euc4}
    (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F V)
    (hFbij : ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hJ : ContDiffOn ℝ ∞ J U)
    (hJbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ J z)) :
    let W := U ∩ J ⁻¹' V
    IsOpen W ∧ ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (F ∘ J) W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (F (J z)) ∘ F ∘ J) z)) := by
  intro W
  refine ⟨hJ.continuousOn.isOpen_inter_preimage hU hV,
    hF.comp (hJ.mono inter_subset_left).contMDiffOn (fun z hz => hz.2),?_⟩
  intro z hz
  let c := chartAt Euc4 (F (J z))
  have hc : DifferentiableAt ℝ (c ∘ F) (J z) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (hF.contMDiffAt (hV.mem_nhds hz.2)))).differentiableAt (by simp)
  have hj := (hJ.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ ((c ∘ F) ∘ J) z)
  rw [fderiv_comp _ hc hj]
  exact (hFbij _ hz.2).comp (hJbij _ hz.1)

lemma cdx25B2_at_radius (s : ℝ) {z : Euc4} (hs : 0 < s)
    (h : ‖(euc4ToEuc2Prod z).1‖ = s) (hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    ∃ q : attachingRegion, z = euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1) := by
  let u := s⁻¹ • (euc4ToEuc2Prod z).1
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),h,inv_mul_cancel₀ hs.ne']
  let q : attachingRegion := ⟨(⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,
    ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hw⟩),mem_sphere_zero_iff_norm.mpr hu⟩
  refine ⟨q,?_⟩
  change z = euc2ProdToEuc4 (s • (s⁻¹ • (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)
  rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul,euc2ProdToEuc4_euc4ToEuc2Prod]

lemma cdx25B2_param_mem {s : ℝ} (h₁ : 1 ≤ s) (h₂ : s ≤ 3/2) (q : attachingRegion) :
    euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1) ∈ cdx25B_annulus := by
  have hn : ‖s • q.1.1.1‖ = s := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith),mem_sphere_zero_iff_norm.mp q.2,mul_one]
  exact ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4,hn] using h₁,
    by simpa [euc4ToEuc2Prod_euc2ProdToEuc4,hn] using h₂,
    by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2⟩

set_option maxHeartbeats 1500000 in
/-- Join two regular annuli along their full attaching-region seam.
The smoothing stays in the specified room, and the open result does not
acquire points from the outer boundary of the second input. -/
theorem cdx25B2_join_annuli
    (A B : Cdx25B2RegularAnnulus M) {V : Set M}
    (hV : IsOpen V)
    (hSeam : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1)) = B.F (handleToEuc4 q.1))
    (hDisj : Disjoint (A.F '' cdx25B_openAnnulus) (B.F '' cdx25B_annulus))
    (hRoom : ∀ q : attachingRegion, B.F (handleToEuc4 q.1) ∈ V) :
    ∃ C : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = A.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, C.F (euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1)) =
        B.F (euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1))) ∧
      C.F '' cdx25B_annulus ⊆ (A.F '' cdx25B_annulus ∪ V) ∪ B.F '' cdx25B_annulus ∧
      C.F '' cdx25B_openAnnulus ⊆ (A.F '' cdx25B_annulus ∪ V) ∪ B.F '' cdx25B_openAnnulus := by
  let J := cdx25B2_radAffine (3/2) (2/3)
  let D := cdx25B2_radAffineDom (2/3)
  let U := D ∩ J ⁻¹' A.U
  let K := cdx25B2_annBand (1/2) 1
  let H := A.F ∘ J
  have hD := cdx25B2_radAffineDom_open (2/3)
  obtain ⟨hJcd,hJbij,hJinj⟩ := cdx25B2_radAffine_regular (by norm_num : 0 < (3/2:ℝ))
    (by norm_num : 0 < (2/3:ℝ))
  obtain ⟨hU,hHcd,hHbij⟩ := cdx25B2_precomp_regular hD A.hU A.hcd A.hbij hJcd hJbij
  have hJdata (z : Euc4) (hz : z ∈ K) : z ∈ D ∧ J z ∈ cdx25B_annulus ∧
      ‖(euc4ToEuc2Prod (J z)).1‖ = ‖(euc4ToEuc2Prod z).1‖+1/2 := by
    have h₁ : 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ := hz.1
    have h₂ : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := hz.2.1
    have hDz : z ∈ D := ⟨by linarith,by linarith⟩
    have hn := cdx25B2_radAffine_norm (by norm_num : 0 < (3/2:ℝ)) hDz
    have he : ‖(euc4ToEuc2Prod (J z)).1‖ = ‖(euc4ToEuc2Prod z).1‖+1/2 := by
      change ‖(euc4ToEuc2Prod (J z)).1‖ = _ at hn
      linarith
    exact ⟨hDz,⟨by linarith,by linarith,by rw [cdx25B2_radAffine_snd]; exact hz.2.2⟩,he⟩
  have hKU : K ⊆ U := fun z hz => ⟨(hJdata z hz).1,A.hSub (hJdata z hz).2.1⟩
  have hHinj : InjOn H K := fun z hz w hw he =>
    hJinj (hJdata z hz).1 (hJdata w hw).1 (A.hinj (hJdata z hz).2.1 (hJdata w hw).2.1 he)
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    · apply (Metric.isBounded_closedBall (x := (0:Euc4)) (r := 2)).subset
      intro z hz
      rw [mem_closedBall_zero_iff]
      have hs := v0_euc4_norm_sq_split z
      have h₁ : ‖euc4FstCLM z‖ ≤ 1 := hz.2.1
      have h₂ : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
      nlinarith [norm_nonneg z,norm_nonneg (euc4FstCLM z),norm_nonneg (euc4SndCLM z)]
  have hAgree (z : Euc4) (hz : ‖(euc4ToEuc2Prod z).1‖ = 1)
      (hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) : H z = B.F z := by
    obtain ⟨q,rfl⟩ := cdx25B2_at_radius 1 zero_lt_one hz hw
    change A.F (J _) = _
    unfold J
    rw [cdx25B2_radAffine_boundary _ _ zero_lt_one]
    norm_num only [sub_self,mul_zero,sub_zero,mul_one,one_smul]
    exact hSeam q
  have hDij : Disjoint (H '' (K ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (B.F '' cdx25B_annulus) := by
    apply hDisj.mono_left
    rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
    have ⟨hDz,hJa,hn⟩ := hJdata z hz
    refine ⟨J z,⟨hJa.1,?_,hJa.2.2⟩,rfl⟩
    change ‖(euc4ToEuc2Prod z).1‖ < 1 at hz'
    rw [hn]; linarith
  have hSeamV : B.F '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨q,rfl⟩ := cdx25B2_at_radius 1 zero_lt_one hz.1 hz.2
    simpa [handleToEuc4] using hRoom q
  have hnum : (1:ℝ) + 1/2 = 3/2 := by norm_num
  obtain ⟨δ,W,F,hδ,hδle,hW,_,hWsub,hFcd,hFbij,hEqIn,hEqOut,hFV,hFB,hFinj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1/2) (ε₀ := 1/2) (ρ := 1)
      (by norm_num) (by norm_num) (by norm_num) zero_lt_one le_rfl B.hU hU hV hKc hKU
      (fun z hz => hz.2.1) (fun z hz => hz.2.2) (fun z hz => hz)
      (by simpa only [cdx25B_annulus,hnum] using B.hSub) B.hcd B.hbij
      (by simpa only [cdx25B_annulus,hnum] using B.hinj) hHcd hHbij hHinj hAgree
      (by simpa only [cdx25B_annulus,hnum] using hDij) hSeamV
  let L := cdx25B2_radAffine (1/2) 4
  let E := cdx25B2_radAffineDom 4
  obtain ⟨hLcd,hLbij,hLinj⟩ := cdx25B2_radAffine_regular (by norm_num : 0 < (1/2:ℝ))
    (by norm_num : 0 < (4:ℝ))
  obtain ⟨hWC,hCcd,hCbij⟩ := cdx25B2_precomp_regular (cdx25B2_radAffineDom_open 4)
    hW hFcd hFbij hLcd hLbij
  have hLdata (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      z ∈ E ∧ L z ∈ K ∪ cdx25B_annulus := by
    have h₁ : 1 ≤ ‖(euc4ToEuc2Prod z).1‖ := hz.1
    have h₂ : ‖(euc4ToEuc2Prod z).1‖ ≤ 3/2 := hz.2.1
    have hzE : z ∈ E := ⟨by linarith,by linarith⟩
    have hn := cdx25B2_radAffine_norm (by norm_num : 0 < (1/2:ℝ)) hzE
    have hs : ‖(euc4ToEuc2Prod (L z)).2‖ ≤ 1 := by rw [cdx25B2_radAffine_snd]; exact hz.2.2
    refine ⟨hzE,?_⟩
    by_cases h : ‖(euc4ToEuc2Prod (L z)).1‖ ≤ 1
    · exact Or.inl ⟨by linarith, h,hs⟩
    · exact Or.inr ⟨le_of_not_ge h,by linarith,hs⟩
  have hLC (z : Euc4) (hz : z ∈ cdx25B_annulus) : L z ∈ W :=
    hWsub (by simpa only [cdx25B_annulus,hnum] using (hLdata z hz).2)
  let C : Cdx25B2RegularAnnulus M := {
    U := E ∩ L ⁻¹' W
    F := F ∘ L
    hU := hWC
    hSub := fun z hz => ⟨(hLdata z hz).1,hLC z hz⟩
    hcd := hCcd
    hbij := hCbij
    hinj := fun z hz w hw he => hLinj (hLdata z hz).1 (hLdata w hw).1
      (hFinj (by simpa only [cdx25B_annulus,hnum] using (hLdata z hz).2)
        (by simpa only [cdx25B_annulus,hnum] using (hLdata w hw).2) he) }
  have hIn (q : attachingRegion) : C.F (handleToEuc4 q.1) = A.F (handleToEuc4 q.1) := by
    let z := euc2ProdToEuc4 ((1:ℝ) • q.1.1.1,q.1.2.1)
    have hz := cdx25B2_param_mem (by norm_num : (1:ℝ) ≤ 1) (by norm_num) q
    have hzW := hLC z (by simpa [z] using hz)
    have heqz : handleToEuc4 q.1 = z := by simp [z,handleToEuc4]
    rw [heqz]
    change F (L z) = A.F z
    have hLz : L z = euc2ProdToEuc4 ((1/2:ℝ) • q.1.1.1,q.1.2.1) := by
      unfold L z
      rw [cdx25B2_radAffine_boundary _ _ zero_lt_one]
      norm_num
    have hn : ‖(euc4ToEuc2Prod (L z)).1‖ = 1/2 := by
      rw [hLz,euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,
        Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ)),mem_sphere_zero_iff_norm.mp q.2,mul_one]
    rw [hEqIn _ hzW (by linarith),hLz]
    change A.F (J _) = A.F z
    unfold J
    rw [cdx25B2_radAffine_boundary _ _ (by norm_num : 0 < (1/2:ℝ))]
    norm_num [z]
  have hOut (q : attachingRegion) : C.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
      B.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) := by
    let z := euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)
    have hz : z ∈ cdx25B_annulus := cdx25B2_param_mem (by norm_num) le_rfl q
    have hLz : L z = z := by
      unfold L z
      rw [cdx25B2_radAffine_boundary _ _ (by norm_num : 0 < (3/2:ℝ))]
      norm_num
    have hn : ‖(euc4ToEuc2Prod z).1‖ = 3/2 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,
        Real.norm_of_nonneg (by norm_num : 0 ≤ (3/2:ℝ)),mem_sphere_zero_iff_norm.mp q.2,mul_one]
    change F (L z) = B.F z
    rw [hEqOut _ (hLC z hz) (by rw [hLz,hn]; norm_num),hLz]
  have hRange : C.F '' cdx25B_annulus ⊆ (A.F '' cdx25B_annulus ∪ V) ∪ B.F '' cdx25B_annulus := by
    rintro _ ⟨z,hz,rfl⟩
    rcases (hLdata z hz).2 with hK | hB
    · by_cases h : ‖(euc4ToEuc2Prod (L z)).1‖ ≤ 1-δ
      · left; left
        change F (L z) ∈ A.F '' cdx25B_annulus
        rw [hEqIn _ (hLC z hz) h]
        exact ⟨J (L z),(hJdata _ hK).2.1,rfl⟩
      · exact Or.inl (Or.inr (hFV _ (le_of_not_ge h) hK.2.1 hK.2.2))
    · right
      change F (L z) ∈ B.F '' cdx25B_annulus
      have hh := hFB _ hB.1 (by rw [hnum]; exact hB.2.1) hB.2.2
      simpa only [cdx25B_annulus,hnum] using hh
  refine ⟨C,hIn,hOut,hRange,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hzA : z ∈ cdx25B_annulus := ⟨hz.1,hz.2.1.le,hz.2.2⟩
  rcases hRange ⟨z,hzA,rfl⟩ with h | ⟨w,hw,he⟩
  · exact Or.inl h
  · right
    refine ⟨w,⟨hw.1,?_,hw.2.2⟩,he⟩
    by_contra! hn
    have hEq : ‖(euc4ToEuc2Prod w).1‖ = 3/2 := le_antisymm hw.2.1 hn
    obtain ⟨q,rfl⟩ := cdx25B2_at_radius (3/2) (by norm_num) hEq hw.2.2
    have hp := cdx25B2_param_mem (by norm_num : (1:ℝ) ≤ 3/2) le_rfl q
    have h := C.hinj hp hzA ((hOut q).trans he)
    have hn' := congrArg (fun a : Euc4 => ‖(euc4ToEuc2Prod a).1‖) h
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (3/2:ℝ)),
      mem_sphere_zero_iff_norm.mp q.2,mul_one] at hn'
    exact (not_lt_of_ge hn'.le) hz.2.1

#print axioms cdx25B2_precomp_regular
#print axioms cdx25B2_at_radius
#print axioms cdx25B2_param_mem
#print axioms cdx25B2_join_annuli
end Poincare4DModern.Core
