import CompactNormalPlaneFlow

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTubeParallelAmbientIsotopy
open ActualSmoothMorseNormalProducts

variable (r : ℝ) (hr : 0<r) (a : E2)

private theorem normalPlaneField_off : ∀x : E2,
    x∉Metric.closedBall 0 (3*r/4)→normalPlaneField r hr a x=0 := by
  intro x hx
  exact normalPlaneField_eq_zero r hr a x
    (le_of_lt (by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hx))

/-- Actual all-time solution of the internally defined compact normal field. -/
def normalPlaneFlow (x : E2) (t : ℝ) : E2 :=
  maximalIntegralCurve (I:=𝓘(ℝ,E2)) (normalPlaneField r hr a) x t

theorem normalPlaneFlow_zero (x : E2) : normalPlaneFlow r hr a x 0=x :=
  maximalIntegralCurve_zero
    (zero_mem_maximalIntegralCurveInterval
      ((normalPlaneField_smooth r hr a).of_le (by norm_num)).contMDiffAt)

theorem normalPlaneFlow_add (x : E2) (s t : ℝ) :
    normalPlaneFlow r hr a x (s+t)=normalPlaneFlow r hr a (normalPlaneFlow r hr a x s) t :=
  compactPlaneFlow_add (normalPlaneField r hr a) (normalPlaneField_contDiff r hr a)
    (Metric.closedBall 0 (3*r/4)) (isCompact_closedBall _ _) (normalPlaneField_off r hr a) x s t

theorem normalPlaneFlow_smooth :
    ContMDiff ((𝓘(ℝ,E2)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E2) ∞
      (fun p : E2×ℝ=>normalPlaneFlow r hr a p.1 p.2) :=
  compactPlaneFlow_smooth (normalPlaneField r hr a) (normalPlaneField_contDiff r hr a)
    (Metric.closedBall 0 (3*r/4)) (isCompact_closedBall _ _) (normalPlaneField_off r hr a)

/-- Time maps of this very same real flow; genuine inverse is negative time. -/
def normalPlaneDiffeomorph (t : ℝ) : E2 ≃ₘ⟮𝓘(ℝ,E2),𝓘(ℝ,E2)⟯ E2 :=
  compactPlaneFlowDiffeomorph (normalPlaneField r hr a) (normalPlaneField_contDiff r hr a)
    (Metric.closedBall 0 (3*r/4)) (isCompact_closedBall _ _) (normalPlaneField_off r hr a) t

@[simp] theorem normalPlaneDiffeomorph_apply (t : ℝ) (x : E2) :
    normalPlaneDiffeomorph r hr a t x=normalPlaneFlow r hr a x t := rfl

@[simp] theorem normalPlaneDiffeomorph_symm_apply (t : ℝ) (x : E2) :
    (normalPlaneDiffeomorph r hr a t).symm x=normalPlaneFlow r hr a x (-t) := rfl

theorem normalPlaneFlow_stationary (x : E2) (hx : 3*r/4≤‖x‖) (t : ℝ) :
    normalPlaneFlow r hr a x t=x :=
  compactPlaneFlow_stationary (normalPlaneField r hr a) (normalPlaneField_contDiff r hr a)
    x (normalPlaneField_eq_zero r hr a x hx) t

/-- The actual flow cannot leave the old normal ball. No desired invariant-ball
certificate is assumed: compact confinement proves it for every real time. -/
theorem normalPlaneFlow_mem_ball (x : E2) (hx : ‖x‖<r) (t : ℝ) :
    ‖normalPlaneFlow r hr a x t‖<r := by
  have ht : t∈maximalIntegralCurveInterval (I:=𝓘(ℝ,E2)) (normalPlaneField r hr a) x := by
    rw [compactPlaneFlow_domain_univ (normalPlaneField r hr a)
      (normalPlaneField_contDiff r hr a) (Metric.closedBall 0 (3*r/4))
      (isCompact_closedBall _ _) (normalPlaneField_off r hr a)]
    exact mem_univ _
  have h := compactPlaneFlow_image_in_insert (normalPlaneField r hr a)
    (normalPlaneField_contDiff r hr a) (Metric.closedBall 0 (3*r/4))
    (normalPlaneField_off r hr a) x t ht
  rcases mem_insert_iff.mp h with heq|hmem
  · change ‖maximalIntegralCurve (I:=𝓘(ℝ,E2)) (normalPlaneField r hr a) x t‖<r
    rwa [heq]
  · have hnorm : ‖normalPlaneFlow r hr a x t‖≤3*r/4 := by
      simpa only [Metric.mem_closedBall,dist_zero_right,normalPlaneFlow] using hmem
    linarith

/-- On an actual neighborhood of the entire unit interval, the prescribed
linear segment is an integral curve because the cutoff is literally one. -/
theorem normalPlane_linear_integral (ha : ‖a‖<r/4) :
    IsMIntegralCurveOn (I:=𝓘(ℝ,E2)) (fun t : ℝ=>t•a)
      (normalPlaneField r hr a) (Ioo (-1) 2) := by
  intro t ht
  have habs : |t|<2 := abs_lt.mpr ⟨by linarith [ht.1],ht.2⟩
  have hplateau : ‖t•a‖≤r/2 := by
    rw [norm_smul,Real.norm_eq_abs]
    have hm := mul_le_mul_of_nonneg_right habs.le (norm_nonneg a)
    nlinarith
  rw [normalPlaneField_eq_a r hr a (t•a) hplateau]
  apply HasMFDerivAt.hasMFDerivWithinAt
  rw [hasMFDerivAt_iff_hasFDerivAt]
  simpa only [id_eq,one_smul,ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using
    ((hasDerivAt_id t).smul_const a).hasFDerivAt

/-- Exact old-zero to new-parallel translation, proved by real ODE uniqueness. -/
theorem normalPlaneFlow_zero_segment (ha : ‖a‖<r/4) (t : ℝ) (ht : t∈Icc 0 1) :
    normalPlaneFlow r hr a 0 t=t•a := by
  have hfield : ContMDiff 𝓘(ℝ,E2) (𝓘(ℝ,E2)).tangent 1
      (fun x=>(⟨x,normalPlaneField r hr a x⟩ : TangentBundle 𝓘(ℝ,E2) E2)) :=
    (normalPlaneField_smooth r hr a).of_le (by norm_num)
  exact IsMIntegralCurveOn.eqOn_maximalIntegralCurve hfield
    (normalPlane_linear_integral r hr a ha) ⟨by norm_num,by norm_num⟩
    (zero_smul ℝ a) ⟨by linarith [ht.1],by linarith [ht.2]⟩

end Poincare4D.ActualTubeParallelAmbientIsotopy
