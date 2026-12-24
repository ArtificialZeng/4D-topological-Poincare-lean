import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_52D_SelectedWideRegularExit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A meridian departure can be narrowed at its inner end whilst
preserving the entire original outer attaching framing and all
clearances of the actual annulus. The normal contraction has a
smooth inverse and is constant on neighborhoods of both ends. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdxUltra25_meridianWidth (s : ℝ) (u : Euc 2) : ℝ :=
  s + (1-s)*Real.smoothTransition (2*(‖u‖^2-5/4))

theorem cdxUltra25_meridianWidth_bounds {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (u : Euc 2) :
    0 < cdxUltra25_meridianWidth s u ∧ cdxUltra25_meridianWidth s u ≤ 1 := by
  unfold cdxUltra25_meridianWidth
  have h0 := Real.smoothTransition.nonneg (2*(‖u‖^2-5/4))
  have h1 := Real.smoothTransition.le_one (2*(‖u‖^2-5/4))
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hs1) h0]
  · linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs1)]

theorem cdxUltra25_meridianWidth_inner (s : ℝ) {u : Euc 2} (hu : ‖u‖^2 ≤ 5/4) :
    cdxUltra25_meridianWidth s u = s := by
  unfold cdxUltra25_meridianWidth
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero,add_zero]

theorem cdxUltra25_meridianWidth_outer (s : ℝ) {u : Euc 2} (hu : 7/4 ≤ ‖u‖^2) :
    cdxUltra25_meridianWidth s u = 1 := by
  unfold cdxUltra25_meridianWidth
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem cdxUltra25_meridianWidth_smooth (s : ℝ) :
    ContDiff ℝ ∞ (cdxUltra25_meridianWidth s) := by
  unfold cdxUltra25_meridianWidth
  exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const))))

def cdxUltra25_relativeMeridianThin (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      cdxUltra25_meridianWidth s (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
    invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      (cdxUltra25_meridianWidth s (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
    left_inv := by
      intro z
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul,
        inv_mul_cancel₀ (cdxUltra25_meridianWidth_bounds hs hs1 _).1.ne',
        one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    right_inv := by
      intro z
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul,
        mul_inv_cancel₀ (cdxUltra25_meridianWidth_bounds hs hs1 _).1.ne',
        one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z }
  contDiff_toFun := by
    exact euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
        (((cdxUltra25_meridianWidth_smooth s).comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).smul
          (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))
  contDiff_invFun := by
    exact euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
        ((((cdxUltra25_meridianWidth_smooth s).comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).inv
          (fun x => (cdxUltra25_meridianWidth_bounds hs hs1 _).1.ne')).smul
          (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))

theorem cdxUltra25_relativeMeridianThin_apply (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (u v : Euc 2) :
    (cdxUltra25_relativeMeridianThin s hs hs1).toEquiv (euc2ProdToEuc4 (u,v)) =
      euc2ProdToEuc4 (u,cdxUltra25_meridianWidth s u • v) := by
  change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).1,
      cdxUltra25_meridianWidth s (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).1 •
        (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

theorem cdxUltra25_relativeMeridianThin_mapsTo {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    MapsTo (cdxUltra25_relativeMeridianThin s hs hs1).toEquiv cdx25B_annulus cdx25B_annulus ∧
    MapsTo (cdxUltra25_relativeMeridianThin s hs hs1).toEquiv cdx25B_openAnnulus cdx25B_openAnnulus := by
  let T := cdxUltra25_relativeMeridianThin s hs hs1
  have hProj (z : Euc4) :
      (euc4ToEuc2Prod (T.toEquiv z)).1 = (euc4ToEuc2Prod z).1 ∧
      ‖(euc4ToEuc2Prod (T.toEquiv z)).2‖ ≤ ‖(euc4ToEuc2Prod z).2‖ := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      cdxUltra25_meridianWidth s (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2))).1 = _ ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      cdxUltra25_meridianWidth s (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2))).2‖ ≤ _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨rfl,?_⟩
    rw [norm_smul,Real.norm_of_nonneg (cdxUltra25_meridianWidth_bounds hs hs1 _).1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (cdxUltra25_meridianWidth_bounds hs hs1 _).2
  constructor
  · intro z hz
    exact ⟨by rw [(hProj z).1]; exact hz.1,by rw [(hProj z).1]; exact hz.2.1,
      (hProj z).2.trans hz.2.2⟩
  · intro z hz
    exact ⟨by rw [(hProj z).1]; exact hz.1,by rw [(hProj z).1]; exact hz.2.1,
      (hProj z).2.trans hz.2.2⟩

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- The same actual departure annulus, with the entire source framing
fixed and the opposite framing scaled by any prescribed positive s. -/
theorem cdxUltra25_relative_regularMeridianThin
    (A : Cdx25B2RegularAnnulus M) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ A' : Cdx25B2RegularAnnulus M,
      A'.F '' cdx25B_annulus ⊆ A.F '' cdx25B_annulus ∧
      A'.F '' cdx25B_openAnnulus ⊆ A.F '' cdx25B_openAnnulus ∧
      (∀ q : attachingRegion, A'.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1))) ∧
      (∀ q : attachingRegion, A'.F (handleToEuc4 q.1) = A.F
        (euc2ProdToEuc4 (q.1.1.1,s • q.1.2.1))) := by
  let T := cdxUltra25_relativeMeridianThin s hs hs1
  obtain ⟨hm,hm'⟩ := cdxUltra25_relativeMeridianThin_mapsTo hs hs1
  obtain ⟨hU,hcd,hbij⟩ := cdx25B2_precomp_regular (U := univ) (V := A.U)
    isOpen_univ A.hU A.hcd A.hbij T.contDiff_toFun.contDiffOn
      (fun z _ => T.bijective_fderiv z)
  let A' : Cdx25B2RegularAnnulus M := {
    U := univ ∩ T.toEquiv ⁻¹' A.U
    F := A.F ∘ T.toEquiv
    hU := hU
    hSub := fun z hz => ⟨mem_univ _,A.hSub (hm hz)⟩
    hcd := hcd
    hbij := hbij
    hinj := fun _ hz _ hw h => T.toEquiv.injective (A.hinj (hm hz) (hm hw) h) }
  refine ⟨A',?_,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨T.toEquiv z,hm hz,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨T.toEquiv z,hm' hz,rfl⟩
  · intro q
    change A.F (T.toEquiv _) = _
    rw [cdxUltra25_relativeMeridianThin_apply,cdxUltra25_meridianWidth_outer,
      one_smul]
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (3/2:ℝ)),
      mem_sphere_zero_iff_norm.mp q.2]
    norm_num
  · intro q
    change A.F (T.toEquiv (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))) = _
    rw [cdxUltra25_relativeMeridianThin_apply,cdxUltra25_meridianWidth_inner]
    rw [mem_sphere_zero_iff_norm.mp q.2]
    norm_num

#print axioms cdxUltra25_meridianWidth_bounds
#print axioms cdxUltra25_meridianWidth_inner
#print axioms cdxUltra25_meridianWidth_outer
#print axioms cdxUltra25_relativeMeridianThin_apply
#print axioms cdxUltra25_relativeMeridianThin_mapsTo
#print axioms cdxUltra25_relative_regularMeridianThin
end Poincare4DModern.Core
