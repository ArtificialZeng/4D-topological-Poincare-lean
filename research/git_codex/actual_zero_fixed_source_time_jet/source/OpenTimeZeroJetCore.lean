import SourceTimeJetTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualZeroFixedSourceTimeJet
open Set Function Filter Metric Topology
open scoped ContDiff
variable {Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ} {J : Set ℝ} {O : Set ℂ} {rho : ℝ}

lemma open_time_slice_derivative_eq (hJ : IsOpen J) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ Phi (J ×ˢ (O ×ˢ ball (0:ℂ) rho)))
    {q : ℝ × (ℂ × ℂ)} (hq : q ∈ J ×ˢ (O ×ˢ ball (0:ℂ) rho)) :
    fderiv ℝ (fun p => Phi (q.1,p)) q.2 =
      (fderiv ℝ Phi q).comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ)) := by
  have h := hf.contDiffAt ((hJ.prod (hO.prod isOpen_ball)).mem_nhds hq)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp q.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv

/-- The time trace is constant only eventually near t, using the actual OPEN J.
There is no asserted equality of functions outside J. -/
lemma open_time_zero_time_hasFDeriv
    (hJ : IsOpen J)
    (htrace : ∀ t ∈ J, ∀ z ∈ O, Phi (t,(z,0)) = (z,0))
    {t : ℝ} (ht : t ∈ J) {z : ℂ} (hz : z ∈ O) :
    HasFDerivAt (𝕜 := ℝ) (fun u : ℝ => Phi (u,(z,0))) 0 t := by
  have heq : (fun u : ℝ => Phi (u,(z,0))) =ᶠ[𝓝 t] (fun _ : ℝ => (z,(0:ℂ))) := by
    filter_upwards [hJ.mem_nhds ht] with u hu
    exact htrace u hu z hz
  exact (hasFDerivAt_const (z,(0:ℂ)) t).congr_of_eventuallyEq heq

lemma open_time_joint_zero_fderiv (hJ : IsOpen J) (hO : IsOpen O) (hr : 0 < rho)
    (hf : ContDiffOn ℝ ∞ Phi (J ×ˢ (O ×ˢ ball (0:ℂ) rho)))
    (htrace : ∀ t ∈ J, ∀ z ∈ O, Phi (t,(z,0)) = (z,0))
    {t : ℝ} (ht : t ∈ J) {z : ℂ} (hz : z ∈ O) :
    fderiv ℝ Phi (t,(z,0)) =
      (fderiv ℝ (fun p => Phi (t,p)) (z,0)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ)) := by
  have hq : (t,(z,(0:ℂ))) ∈ J ×ˢ (O ×ˢ ball (0:ℂ) rho) :=
    ⟨ht,hz,mem_ball_self hr⟩
  have hd := (hf.contDiffAt ((hJ.prod (hO.prod isOpen_ball)).mem_nhds hq)).differentiableAt (by simp)
  have htime := hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t (z,(0:ℂ)))
  have hleft : (fderiv ℝ Phi (t,(z,0))).comp
      (ContinuousLinearMap.inl ℝ ℝ (ℂ × ℂ)) = 0 :=
    htime.unique (open_time_zero_time_hasFDeriv hJ htrace ht hz)
  have hright := open_time_slice_derivative_eq hJ hO hf hq
  apply ContinuousLinearMap.ext
  intro v
  change (fderiv ℝ Phi (t,(z,0))) v =
    (fderiv ℝ (fun p => Phi (t,p)) (z,0)) v.2
  have hl : (fderiv ℝ Phi (t,(z,0))) (v.1,0) = 0 := by
    have hh := congrArg (fun L : ℝ →L[ℝ] (ℂ × ℂ) => L v.1) hleft
    simpa using hh
  have hr' : (fderiv ℝ Phi (t,(z,0))) (0,v.2) =
      (fderiv ℝ (fun p => Phi (t,p)) (z,0)) v.2 := by
    have hh := congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) => L v.2) hright
    exact hh.symm
  calc
    (fderiv ℝ Phi (t,(z,0))) v =
        (fderiv ℝ Phi (t,(z,0))) ((v.1,0)+(0,v.2)) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add,hl,zero_add,hr']

end Poincare4D.ActualZeroFixedSourceTimeJet
#print axioms Poincare4D.ActualZeroFixedSourceTimeJet.open_time_zero_time_hasFDeriv
#print axioms Poincare4D.ActualZeroFixedSourceTimeJet.open_time_joint_zero_fderiv
