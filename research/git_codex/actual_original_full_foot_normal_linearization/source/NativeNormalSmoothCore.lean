import NativeNormalInterpolationTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Metric Topology
open scoped ContDiff
variable {Phi : ℂ × ℂ → ℂ × ℂ} {center : ℂ} {O : Set ℂ} {rho : ℝ}

lemma native_axis_smooth (c : ℂ) : ContDiff ℝ ∞ (nativeAxis c) := by
  unfold nativeAxis
  fun_prop

lemma native_derivative_smooth (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho)) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => fderiv ℝ Phi (p.1,0)) (O ×ˢ ball (0:ℂ) rho) := by
  have hd := hf.fderiv_of_isOpen (hO.prod isOpen_ball) (m := ∞) (by simp)
  apply hd.comp (contDiff_fst.prodMk contDiff_const).contDiffOn
  exact fun _ hp => ⟨hp.1,mem_ball_self hr⟩

lemma native_linear_smooth (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho)) :
    ContDiffOn ℝ ∞ (nativeLinear Phi center) (O ×ˢ ball (0:ℂ) rho) := by
  have haxis : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => nativeAxis center p.1) (O ×ˢ ball (0:ℂ) rho) :=
    ((native_axis_smooth center).comp contDiff_fst).contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => ((0:ℂ),p.2)) (O ×ˢ ball (0:ℂ) rho) := by
    fun_prop
  exact haxis.add ((native_derivative_smooth hO hr hf).clm_apply hv)

lemma native_interpolation_joint_smooth (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho)) :
    ContDiffOn ℝ ∞ (nativeInterpolation Phi center) (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) := by
  have hlin : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => nativeLinear Phi center q.2)
      (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) :=
    (native_linear_smooth (center := center) hO hr hf).comp contDiff_snd.contDiffOn
      (fun _ hp => hp.2)
  have hphi : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => Phi q.2)
      (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) :=
    hf.comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
  exact ((contDiff_const.sub contDiff_fst).contDiffOn.smul hlin).add
    (contDiff_fst.contDiffOn.smul hphi)

lemma native_linear_zero (z : ℂ) : nativeLinear Phi center (z,0)=nativeAxis center z := by
  change nativeAxis center z+(fderiv ℝ Phi (z,0)) (0 : ℂ × ℂ)=nativeAxis center z
  rw [map_zero,add_zero]

lemma native_interpolation_zero (htrace : ∀ z∈O,Phi (z,0)=nativeAxis center z)
    (t : ℝ) {z : ℂ} (hz : z∈O) : nativeInterpolation Phi center (t,(z,0))=nativeAxis center z := by
  unfold nativeInterpolation
  rw [native_linear_zero,htrace z hz,←add_smul]
  simp

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.native_interpolation_joint_smooth
