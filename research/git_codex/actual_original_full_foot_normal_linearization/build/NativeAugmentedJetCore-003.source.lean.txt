import UniformNativeLinearizationTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Filter Metric Topology
open scoped ContDiff
variable {Phi : ℂ × ℂ → ℂ × ℂ} {center : ℂ} {O : Set ℂ} {rho : ℝ}

lemma native_joint_zero_fderiv (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho))
    (htrace : ∀ z∈O,Phi (z,0)=nativeAxis center z) (t : ℝ) {z : ℂ} (hz : z∈O) :
    fderiv ℝ (nativeInterpolation Phi center) (t,(z,0))=
      (fderiv ℝ Phi (z,0)).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ)) := by
  have hp : (z,(0:ℂ))∈O ×ˢ ball (0:ℂ) rho := ⟨hz,mem_ball_self hr⟩
  have hPhi := (hf.contDiffAt ((hO.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)
  have hlin := native_linear_hasFDeriv hO hr hf htrace hz
  have hl := hlin.comp (t,(z,(0:ℂ))) (hasFDerivAt_snd (𝕜 := ℝ))
  have hf' := hPhi.hasFDerivAt.comp (t,(z,(0:ℂ))) (hasFDerivAt_snd (𝕜 := ℝ))
  have ht : HasFDerivAt (fun q : ℝ × (ℂ × ℂ) => 1-q.1)
      (0-ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)) (t,(z,0)) :=
    (hasFDerivAt_const (1:ℝ) (t,(z,(0:ℂ)))).sub (hasFDerivAt_fst (𝕜 := ℝ))
  have hh := (ht.smul hl).add ((hasFDerivAt_fst (𝕜 := ℝ)).smul hf')
  have hfun : nativeInterpolation Phi center =
      (fun q : ℝ × (ℂ × ℂ) => 1-q.1) • (nativeLinear Phi center ∘ Prod.snd)+
      (Prod.fst : ℝ × (ℂ × ℂ) → ℝ) • (Phi ∘ Prod.snd) := rfl
  rw [hfun,hh.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change ((1-t) • (fderiv ℝ Phi (z,0)) v.2+(0-v.1) • nativeLinear Phi center (z,0))+
    (t • (fderiv ℝ Phi (z,0)) v.2+v.1 • Phi (z,0))=(fderiv ℝ Phi (z,0)) v.2
  rw [native_linear_zero,htrace z hz]
  module

def nativeSliceDerivative (Phi : ℂ × ℂ → ℂ × ℂ) (center : ℂ) (q : ℝ × (ℂ × ℂ)) :
    (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (fderiv ℝ (nativeInterpolation Phi center) q).comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ))

lemma native_slice_derivative_eq (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho))
    {q : ℝ × (ℂ × ℂ)} (hq : q∈univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) :
    fderiv ℝ (fun p => nativeInterpolation Phi center (q.1,p)) q.2=nativeSliceDerivative Phi center q := by
  have h := (native_interpolation_joint_smooth (center := center) hO hr hf).contDiffAt
    ((isOpen_univ.prod (hO.prod isOpen_ball)).mem_nhds hq)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp q.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv

lemma native_slice_derivative_continuous (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho)) :
    ContinuousOn (nativeSliceDerivative Phi center) (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) := by
  have hd := (native_interpolation_joint_smooth (center := center) hO hr hf).fderiv_of_isOpen
    (isOpen_univ.prod (hO.prod isOpen_ball)) (m := ∞) (by simp)
  exact (hd.clm_comp contDiffOn_const).continuousOn

lemma augmented_joint_smooth (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho)) :
    ContDiffOn ℝ ∞ (augmentedInterpolation Phi center) (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) :=
  contDiff_fst.contDiffOn.prodMk (native_interpolation_joint_smooth hO hr hf)

lemma augmented_zero_hasFDeriv (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho))
    (htrace : ∀ z∈O,Phi (z,0)=nativeAxis center z) (t : ℝ) {z : ℂ} (hz : z∈O)
    (e : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)) (he : e.toContinuousLinearMap=fderiv ℝ Phi (z,0)) :
    HasFDerivAt (augmentedInterpolation Phi center)
      (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e).toContinuousLinearMap) (t,(z,0)) := by
  have hp : (t,(z,(0:ℂ)))∈univ ×ˢ (O ×ˢ ball (0:ℂ) rho) := ⟨mem_univ _,hz,mem_ball_self hr⟩
  have hd := ((native_interpolation_joint_smooth (center := center) hO hr hf).contDiffAt
    ((isOpen_univ.prod (hO.prod isOpen_ball)).mem_nhds hp)).differentiableAt (by simp)
  have hn := hd.hasFDerivAt
  rw [native_joint_zero_fderiv hO hr hf htrace t hz,←he] at hn
  exact (hasFDerivAt_fst (𝕜 := ℝ)).prodMk hn

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.augmented_zero_hasFDeriv
