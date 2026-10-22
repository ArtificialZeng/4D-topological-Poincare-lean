import GermTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMarkedTubeGerm
open Poincare4D.ActualSmoothMorseNormalProducts (E2)

#check @hasFDerivAt_prodMk_left
#check @ContinuousLinearEquiv.equivOfInverse
#check @LinearMap.det_comp
#check @ContinuousLinearMap.coe_comp
example : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp

section Frame
variable (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) {a₁ : ℝ}

theorem contDiffOn_pd : ContDiffOn ℝ ∞ Γ Γ.source :=
  contMDiffOn_iff_contDiffOn.mp Γ.contMDiffOn_toFun

theorem contDiffOn_pd_symm : ContDiffOn ℝ ∞ Γ.symm Γ.target :=
  contMDiffOn_iff_contDiffOn.mp Γ.symm.contMDiffOn_toFun

/-- A partial diffeomorphism of `E2 × E2` fixing the horizontal core: derivative of the core inclusion. -/
theorem fderiv_comp_inl_of_fix {Φ : E2 × E2 → E2 × E2} {s : Set (E2 × E2)} (hs : IsOpen s)
    (hΦ : ContDiffOn ℝ ∞ Φ s) (hsrc : ∀ n ∈ Metric.ball (0 : E2) a₁, (n, (0 : E2)) ∈ s)
    (hfix : ∀ n ∈ Metric.ball (0 : E2) a₁, Φ (n, 0) = (n, 0)) (n : E2) (hn : n ∈ Metric.ball (0 : E2) a₁) :
    DifferentiableAt ℝ Φ (n, 0) ∧ (fderiv ℝ Φ (n, 0)).comp (ContinuousLinearMap.inl ℝ E2 E2) =
      ContinuousLinearMap.inl ℝ E2 E2 := by
  have hd : DifferentiableAt ℝ Φ (n, 0) :=
    (hΦ.differentiableOn (by simp)).differentiableAt (hs.mem_nhds (hsrc n hn))
  refine ⟨hd, ?_⟩
  have h1 : HasFDerivAt (fun n' : E2 => Φ (n', 0)) ((fderiv ℝ Φ (n, 0)).comp (ContinuousLinearMap.inl ℝ E2 E2)) n :=
    hd.hasFDerivAt.comp n (hasFDerivAt_prodMk_left n (0 : E2))
  have h2 : HasFDerivAt (fun n' : E2 => Φ (n', 0)) (ContinuousLinearMap.inl ℝ E2 E2) n := by
    apply (hasFDerivAt_prodMk_left n (0 : E2)).congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds hn] with n' hn'
    exact hfix n' hn'
  exact h1.unique h2

theorem apply_inl_inr (L : E2 × E2 →L[ℝ] E2 × E2)
    (hL : L.comp (ContinuousLinearMap.inl ℝ E2 E2) = ContinuousLinearMap.inl ℝ E2 E2) (u v : E2) :
    L (u, v) = (u + (ContinuousLinearMap.fst ℝ E2 E2).comp (L.comp (ContinuousLinearMap.inr ℝ E2 E2)) v,
      (ContinuousLinearMap.snd ℝ E2 E2).comp (L.comp (ContinuousLinearMap.inr ℝ E2 E2)) v) := by
  have e : ((u, v) : E2 × E2) = (u, 0) + (0, v) := by simp
  have hu : L (u, 0) = (u, 0) := by
    have := congrArg (fun M : E2 →L[ℝ] E2 × E2 => M u) hL
    simpa using this
  rw [e, map_add, hu]
  ext <;> simp

end Frame
end Poincare4D.ActualMarkedTubeGerm
