import NativeNormalSmoothCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Filter Metric Topology
open scoped ContDiff
variable {Phi : ℂ × ℂ → ℂ × ℂ} {center : ℂ} {O : Set ℂ} {rho : ℝ}

lemma native_axis_hasFDeriv (c z : ℂ) :
    HasFDerivAt (nativeAxis c) (ContinuousLinearMap.inl ℝ ℂ ℂ) z := by
  exact ((hasFDerivAt_id z).sub_const c).prodMk (hasFDerivAt_const (0:ℂ) z)

lemma native_horizontal_jet (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho))
    (htrace : ∀ z∈O,Phi (z,0)=nativeAxis center z) {z : ℂ} (hz : z∈O) :
    (fderiv ℝ Phi (z,0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)=ContinuousLinearMap.inl ℝ ℂ ℂ := by
  have hp : (z,(0:ℂ))∈O ×ˢ ball (0:ℂ) rho := ⟨hz,mem_ball_self hr⟩
  have hPhi := (hf.contDiffAt ((hO.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)
  have hc := hPhi.hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0:ℂ))
  have heq : (fun y : ℂ => Phi (y,0))=ᶠ[𝓝 z] nativeAxis center := by
    filter_upwards [hO.mem_nhds hz] with y hy
    exact htrace y hy
  exact hc.unique ((native_axis_hasFDeriv center z).congr_of_eventuallyEq heq)

lemma native_linear_hasFDeriv (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho))
    (htrace : ∀ z∈O,Phi (z,0)=nativeAxis center z) {z : ℂ} (hz : z∈O) :
    HasFDerivAt (nativeLinear Phi center) (fderiv ℝ Phi (z,0)) (z,0) := by
  have hp : (z,(0:ℂ))∈O ×ˢ ball (0:ℂ) rho := ⟨hz,mem_ball_self hr⟩
  have hD := ((native_derivative_smooth hO hr hf).contDiffAt
    ((hO.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)
  have haxis := (native_axis_hasFDeriv center z).comp (z,(0:ℂ)) (hasFDerivAt_fst (𝕜 := ℝ))
  have hvertical : HasFDerivAt (fun p : ℂ × ℂ => ((0:ℂ),p.2))
      ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z,0) :=
    (hasFDerivAt_prodMk_right (0:ℂ) (0:ℂ)).comp (z,(0:ℂ)) (hasFDerivAt_snd (𝕜 := ℝ))
  have happly := hD.hasFDerivAt.clm_apply hvertical
  have hsum := haxis.add happly
  have hhor := native_horizontal_jet hO hr hf htrace hz
  have heq : (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)+
      ((fderiv ℝ Phi (z,0)).comp
        ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))+
        (fderiv ℝ (fun p : ℂ × ℂ => fderiv ℝ Phi (p.1,0)) (z,0)).flip (0,0))=
      fderiv ℝ Phi (z,0) := by
    apply ContinuousLinearMap.ext
    intro p
    have hh : (fderiv ℝ Phi (z,0)) (p.1,0)=(p.1,0) :=
      congrArg (fun L : ℂ →L[ℝ] (ℂ × ℂ) => L p.1) hhor
    change (p.1,0)+((fderiv ℝ Phi (z,0)) (0,p.2)+
      (fderiv ℝ (fun p : ℂ × ℂ => fderiv ℝ Phi (p.1,0)) (z,0) p) (0 : ℂ × ℂ))=
      (fderiv ℝ Phi (z,0)) p
    rw [map_zero,add_zero,←hh,←map_add]
    congr 1
    simp
  rw [heq] at hsum
  exact hsum

lemma native_interpolation_jet (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho))
    (htrace : ∀ z∈O,Phi (z,0)=nativeAxis center z) (t : ℝ) {z : ℂ} (hz : z∈O) :
    fderiv ℝ (fun p => nativeInterpolation Phi center (t,p)) (z,0)=fderiv ℝ Phi (z,0) := by
  have hp : (z,(0:ℂ))∈O ×ˢ ball (0:ℂ) rho := ⟨hz,mem_ball_self hr⟩
  have hPhi := (hf.contDiffAt ((hO.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)
  have hlin := native_linear_hasFDeriv hO hr hf htrace hz
  have h := (hlin.const_smul (1-t)).add (hPhi.hasFDerivAt.const_smul t)
  have heq : (1-t) • fderiv ℝ Phi (z,0)+t • fderiv ℝ Phi (z,0)=fderiv ℝ Phi (z,0) := by
    module
  rw [heq] at h
  exact h.fderiv

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.native_interpolation_jet
