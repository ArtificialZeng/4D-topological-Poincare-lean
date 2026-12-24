import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_80_NativeBridgeLift4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_64A_RelativeMeridianThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The opposite orientation of relative meridian thinning:
preserve the complete sphere-side (inner) frame and narrow only the
native-base outgoing (outer) face. Both radial support inclusions
and every closed-carrier clearance are inherited. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdx25B_baseOuterWidth (s : ℝ) (u : Euc 2) : ℝ :=
  s + (1-s)*(1-Real.smoothTransition (2*(‖u‖^2-5/4)))

theorem cdx25B_baseOuterWidth_bounds {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (u : Euc 2) :
    0 < cdx25B_baseOuterWidth s u ∧ cdx25B_baseOuterWidth s u ≤ 1 := by
  unfold cdx25B_baseOuterWidth
  have h0 := Real.smoothTransition.nonneg (2*(‖u‖^2-5/4))
  have h1 := Real.smoothTransition.le_one (2*(‖u‖^2-5/4))
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr h1)]
  · have h := mul_le_mul_of_nonneg_left (show 1-Real.smoothTransition (2*(‖u‖^2-5/4)) ≤ 1 by linarith) (sub_nonneg.mpr hs1)
    linarith

theorem cdx25B_baseOuterWidth_inner (s : ℝ) {u : Euc 2} (hu : ‖u‖^2 ≤ 5/4) :
    cdx25B_baseOuterWidth s u = 1 := by
  unfold cdx25B_baseOuterWidth
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem cdx25B_baseOuterWidth_outer (s : ℝ) {u : Euc 2} (hu : 7/4 ≤ ‖u‖^2) :
    cdx25B_baseOuterWidth s u = s := by
  unfold cdx25B_baseOuterWidth
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem cdx25B_baseOuterWidth_smooth (s : ℝ) :
    ContDiff ℝ ∞ (cdx25B_baseOuterWidth s) := by
  unfold cdx25B_baseOuterWidth
  exact contDiff_const.add (contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)))))

def cdx25B_baseOuterThin (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      cdx25B_baseOuterWidth s (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
    invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      (cdx25B_baseOuterWidth s (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
    left_inv := by
      intro z
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul,
        inv_mul_cancel₀ (cdx25B_baseOuterWidth_bounds hs hs1 _).1.ne',
        one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    right_inv := by
      intro z
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul,
        mul_inv_cancel₀ (cdx25B_baseOuterWidth_bounds hs hs1 _).1.ne',
        one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z }
  contDiff_toFun := by
    exact euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
        (((cdx25B_baseOuterWidth_smooth s).comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).smul
          (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))
  contDiff_invFun := by
    exact euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
        ((((cdx25B_baseOuterWidth_smooth s).comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).inv
          (fun x => (cdx25B_baseOuterWidth_bounds hs hs1 _).1.ne')).smul
          (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))

theorem cdx25B_baseOuterThin_apply (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (u v : Euc 2) :
    (cdx25B_baseOuterThin s hs hs1).toEquiv (euc2ProdToEuc4 (u,v)) =
      euc2ProdToEuc4 (u,cdx25B_baseOuterWidth s u • v) := by
  change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).1,
      cdx25B_baseOuterWidth s (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).1 •
        (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

theorem cdx25B_baseOuterThin_mapsTo {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    MapsTo (cdx25B_baseOuterThin s hs hs1).toEquiv cdx25B_annulus cdx25B_annulus ∧
    MapsTo (cdx25B_baseOuterThin s hs hs1).toEquiv cdx25B_openAnnulus cdx25B_openAnnulus := by
  let T := cdx25B_baseOuterThin s hs hs1
  have hProj (z : Euc4) :
      (euc4ToEuc2Prod (T.toEquiv z)).1 = (euc4ToEuc2Prod z).1 ∧
      ‖(euc4ToEuc2Prod (T.toEquiv z)).2‖ ≤ ‖(euc4ToEuc2Prod z).2‖ := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      cdx25B_baseOuterWidth s (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2))).1 = _ ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      cdx25B_baseOuterWidth s (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2))).2‖ ≤ _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨rfl,?_⟩
    rw [norm_smul,Real.norm_of_nonneg (cdx25B_baseOuterWidth_bounds hs hs1 _).1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (cdx25B_baseOuterWidth_bounds hs hs1 _).2
  constructor
  · intro z hz
    exact ⟨by rw [(hProj z).1]; exact hz.1,by rw [(hProj z).1]; exact hz.2.1,
      (hProj z).2.trans hz.2.2⟩
  · intro z hz
    exact ⟨by rw [(hProj z).1]; exact hz.1,by rw [(hProj z).1]; exact hz.2.1,
      (hProj z).2.trans hz.2.2⟩

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Keep the entire sphere-side source and scale only the base-side face. -/
theorem cdx25B_relative_regularBaseOuterThin
    (A : Cdx25B2RegularAnnulus M) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ A' : Cdx25B2RegularAnnulus M,
      A'.F '' cdx25B_annulus ⊆ A.F '' cdx25B_annulus ∧
      A'.F '' cdx25B_openAnnulus ⊆ A.F '' cdx25B_openAnnulus ∧
      (∀ q : attachingRegion, A'.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,s • q.1.2.1))) ∧
      (∀ q : attachingRegion, A'.F (handleToEuc4 q.1) = A.F (handleToEuc4 q.1)) := by
  let T := cdx25B_baseOuterThin s hs hs1
  obtain ⟨hm,hm'⟩ := cdx25B_baseOuterThin_mapsTo hs hs1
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
    rw [cdx25B_baseOuterThin_apply,cdx25B_baseOuterWidth_outer]
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (3/2:ℝ)),
      mem_sphere_zero_iff_norm.mp q.2]
    norm_num
  · intro q
    change A.F (T.toEquiv (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))) = _
    rw [cdx25B_baseOuterThin_apply,cdx25B_baseOuterWidth_inner,one_smul]
    · rfl
    · rw [mem_sphere_zero_iff_norm.mp q.2]
      norm_num

#print axioms cdx25B_baseOuterWidth_bounds
#print axioms cdx25B_baseOuterWidth_inner
#print axioms cdx25B_baseOuterWidth_outer
#print axioms cdx25B_baseOuterThin_apply
#print axioms cdx25B_baseOuterThin_mapsTo
#print axioms cdx25B_relative_regularBaseOuterThin
end Poincare4DModern.Core
