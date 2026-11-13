import PCJModel

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- Any direction tangent to the normal disk has zero cutoff derivative. -/
theorem pcj_cutoff_direction {j : Bool} {η : ℝ} (hη : 0 < η) (q v : ℂ × ℂ)
    (hv : v.1.re = 0) :
    fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v = 0 := by
  have hh := ((pcj_contDiff_jCut hη).differentiable (by simp)).differentiableAt
    (x := q.1.re - jTau j)
  have hx : HasFDerivAt (fun p : ℂ × ℂ => p.1.re - jTau j)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q :=
    (Complex.reCLM.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).sub_const _
  have hd := (hh.hasFDerivAt.comp q hx).fderiv
  change fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q = _ at hd
  rw [hd]
  change fderiv ℝ (jCut η) (q.1.re - jTau j) v.1.re = 0
  rw [hv, map_zero]

theorem pcj_lowering_zeta {j : Bool} {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (v : ℂ) :
    fderiv ℝ (pcjLowering j lam η) q (0, v) =
      jCut η (q.1.re - jTau j) * (lam ‖q.2‖ *
        fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q (0, v) /
          regDepth lam (-q.1.im) q.2) := by
  rw [pcj_fderiv_lowering hη hδ hp hW,
    pcj_cutoff_direction hη q (0, v) (by rfl), pcj_fderiv_depth hδ hp hW]
  simp

theorem pcj_lowering_im {j : Bool} {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) :
    fderiv ℝ (pcjLowering j lam η) q (Complex.I, 0) =
      jCut η (q.1.re - jTau j) * (1 - (-q.1.im) / regDepth lam (-q.1.im) q.2) := by
  rw [pcj_fderiv_lowering hη hδ hp hW,
    pcj_cutoff_direction hη q (Complex.I, 0) (by simp), pcj_fderiv_depth_im hδ hp hW]
  simp only [Complex.I_im, mul_zero, add_zero]
  ring

end Poincare4D.ParentCollarLead
