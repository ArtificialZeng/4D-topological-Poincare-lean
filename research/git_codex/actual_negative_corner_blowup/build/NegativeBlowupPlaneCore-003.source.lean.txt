import NegativeBlowupPlaneTarget
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNegativeCornerBlowup
open Set Function ThreeStageSmoothAtlas BoundaryPeriodicLocal
open scoped ContDiff

lemma radiusClamp_contDiff : ContDiff ℝ ∞ radiusClamp :=
  ActualC3NegativePieceCover.clamp_contDiff _ _ _ _ _

lemma radiusClamp_mem (r : ℝ) : |radiusClamp r|<Real.pi/2 := by
  have hh := ActualC3NegativePieceCover.clamp_mem 0 (Real.pi/8) (Real.pi/4)
    (by positivity) (by linarith [Real.pi_pos]) r
  change |radiusClamp r-0|<Real.pi/4 at hh
  simpa only [sub_zero] using hh.trans (by linarith [Real.pi_pos])

lemma radiusClamp_eq (r : ℝ) (hr : |r|≤Real.pi/8) : radiusClamp r=r :=
  ActualC3NegativePieceCover.clamp_eq (by simpa only [sub_zero] using hr)

lemma blowupPlane_eq (i r : Bool) (R A : ℝ) (h0 : 0≤R) (h1 : R≤Real.pi/8) :
    blowupPlane i r (⟨R,A⟩:ℂ)=rawBlowupPoint i r R A := by
  unfold blowupPlane
  rw [radiusClamp_eq R (by simpa only [abs_of_nonneg h0] using h1)]

lemma blowupPlane_smooth (i r : Bool) : ContDiff ℝ ∞ (blowupPlane i r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hc : ContDiff ℝ ∞ (fun z : ℂ => (radiusClamp z.re,z.im)) :=
    (radiusClamp_contDiff.comp Complex.reCLM.contDiff).prodMk Complex.imCLM.contDiff
  have hb : ContDiffAt ℝ ∞ (fun z : ℂ => blowupBase i r (radiusClamp z.re,z.im)) x :=
    (blowup_smooth i r _ (radiusClamp_mem x.re)).comp x hc.contDiffAt
  have hR : ContDiff ℝ ∞ (fun z : ℂ => radiusClamp z.re) :=
    radiusClamp_contDiff.comp Complex.reCLM.contDiff
  change ContDiffAt ℝ ∞ (fun z : ℂ =>
    (Complex.equivRealProdCLM.symm
      (((blowupBase i r (radiusClamp z.re,z.im)).1-leftParameter true)/
        (rightParameter true-leftParameter true)/2,-radiusClamp z.re*Real.sin z.im),
     Complex.equivRealProdCLM.symm ((blowupBase i r (radiusClamp z.re,z.im)).2,0))) x
  exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
    (((hb.fst.sub contDiffAt_const).div_const _ |>.div_const 2).prodMk
      (hR.contDiffAt.neg.mul (Complex.imCLM.contDiff.contDiffAt.sin)))).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
      (hb.snd.prodMk contDiffAt_const))

lemma rawBlowupPoint_realization (i r : Bool) (R A : ℝ) (hR : 0≤R) :
    crossParent true (rawBlowupPoint i r R A)=
      (collarRadius1 (R*Real.sin A) (phaseSigma i r R A).1 •
        (Circle.exp (phaseSigma i r R A).2:ℂ),
       collarRadius2 (R*Real.sin A) (phaseSigma i r R A).1 •
        (Circle.exp (phaseSigma i r R A).2:ℂ)) := by
  have hn : rightParameter true-leftParameter true≠0 := ne_of_gt (right_sub_left_pos true)
  have hs' : AffineMap.lineMap (leftParameter true) (rightParameter true)
      (2*(((blowupBase i r (R,A)).1-leftParameter true)/(rightParameter true-leftParameter true)/2))=
        (blowupBase i r (R,A)).1 := by
    rw [lineMap_real]
    field_simp
    ring
  unfold crossParent rawBlowupPoint collarReal
  dsimp only
  rw [show -(-R*Real.sin A)=R*Real.sin A by ring, hs']
  change (collarRadius1 (R*Real.sin A)
    (collarAngle true (R*Real.sin A) ((collarBase true (R*Real.sin A) (blowupBase i r (R,A))).1,
      (collarBase true (R*Real.sin A) (blowupBase i r (R,A))).2,0)).1 • _,_) = _
  rw [blowup_forward i r R A hR]
  simp only [collarAngle,epsilon,phaseConstant,ite_true,mul_zero,add_zero,neg_neg,one_mul]

lemma blowupPlane_realization (i r : Bool) (R A : ℝ) (h0 : 0≤R) (h1 : R≤Real.pi/8) :
    crossParent true (blowupPlane i r (⟨R,A⟩:ℂ))=
      (collarRadius1 (R*Real.sin A) (phaseSigma i r R A).1 •
        (Circle.exp (phaseSigma i r R A).2:ℂ),
       collarRadius2 (R*Real.sin A) (phaseSigma i r R A).1 •
        (Circle.exp (phaseSigma i r R A).2:ℂ)) := by
  rw [blowupPlane_eq i r R A h0 h1]
  exact rawBlowupPoint_realization i r R A h0

lemma blowupPlane_zero (i r : Bool) (A : ℝ) :
    blowupPlane i r (⟨0,A⟩:ℂ)=
      (⟨((if r then 3*Real.pi/2 else Real.pi/2)-leftParameter true)/
         (rightParameter true-leftParameter true)/2,0⟩,0) := by
  rw [blowupPlane_eq i r 0 A (le_refl _) (by positivity)]
  simp [rawBlowupPoint,blowup_zero]
  rfl

lemma exists_quadrant_parameters (k d : ℝ) (hk : 0≤k) (hd : 0≤d) :
    ∃ R A:ℝ,0≤R ∧ A∈Icc 0 (Real.pi/2) ∧ k=R*Real.cos A ∧ d=R*Real.sin A ∧
      R=Real.sqrt (k^2+d^2) ∧ R≤k+d := by
  let z : ℂ := ⟨k,d⟩
  refine ⟨‖z‖,Complex.arg z,norm_nonneg z,?_,?_,?_,?_,?_⟩
  · exact ⟨Complex.arg_nonneg_iff.mpr hd,Complex.arg_le_pi_div_two_iff.mpr (Or.inl hk)⟩
  · exact (Complex.norm_mul_cos_arg z).symm
  · exact (Complex.norm_mul_sin_arg z).symm
  · exact Complex.norm_eq_sqrt_sq_add_sq z
  · simpa [z,abs_of_nonneg hk,abs_of_nonneg hd] using Complex.norm_le_abs_re_add_abs_im z
end Poincare4D.ActualNegativeCornerBlowup
