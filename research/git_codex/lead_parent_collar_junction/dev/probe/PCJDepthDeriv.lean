import PCJDeriv

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- Full regularized-depth differential. The normal disk derivative is retained. -/
theorem pcj_fderiv_depth {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hW : 0 < regDepth lam (-q.1.im) q.2)
    (v : ℂ × ℂ) :
    fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v =
      (q.1.im * v.1.im + lam ‖q.2‖ *
        fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q v) / regDepth lam (-q.1.im) q.2 := by
  have ha := (((pcj_contDiff_profile_norm hδ hp).comp contDiff_snd).contDiffAt (x := q)).differentiableAt (by simp)
  have hi : HasFDerivAt (fun p : ℂ × ℂ => p.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q :=
    Complex.imCLM.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
  have hr : q.1.im ^ 2 + lam ‖q.2‖ ^ 2 ≠ 0 := by
    intro hh
    have he : regDepth lam (-q.1.im) q.2 = 0 := by simp [regDepth, hh]
    exact hW.ne' he
  have hs := ((hi.pow 2).add (ha.hasFDerivAt.pow 2)).sqrt hr
  have he : (fun p : ℂ × ℂ => Real.sqrt (p.1.im ^ 2 + lam ‖p.2‖ ^ 2)) =
      (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) := by
    funext p
    simp [regDepth]
  simp only [Pi.add_apply, Function.comp_def] at hs
  rw [he] at hs
  have hx := congrArg (fun A : (ℂ × ℂ) →L[ℝ] ℝ => A v) hs.fderiv
  have hsqrt : Real.sqrt (q.1.im ^ 2 + lam ‖q.2‖ ^ 2) = regDepth lam (-q.1.im) q.2 := by
    simp [regDepth]
  simp [hsqrt, smul_eq_mul] at hx
  rw [hx]
  field_simp
  <;> ring

/-- The true Im x coefficient is -D/Dtilde, not a uniformly small perturbation of -1. -/
theorem pcj_fderiv_depth_im {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hW : 0 < regDepth lam (-q.1.im) q.2) :
    fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q (Complex.I, 0) =
      q.1.im / regDepth lam (-q.1.im) q.2 := by
  rw [pcj_fderiv_depth hδ hp hW]
  have ha := ((pcj_contDiff_profile_norm hδ hp).differentiable (by simp)).differentiableAt (x := q.2)
  have he := (ha.hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt).fderiv
  change fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q = _ at he
  rw [he]
  simp

end Poincare4D.ParentCollarLead
