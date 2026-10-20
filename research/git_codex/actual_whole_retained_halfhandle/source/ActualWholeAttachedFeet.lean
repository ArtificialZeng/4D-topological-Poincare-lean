import WholeNormalScale

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeRetainedHalfhandle
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualCompensatedRetainedFoot ActualClosedTailCompactRegion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

/-- Membership of the entire actual bottom attached foot uses the actual
retained anchor and the full disk-times-inward-interval image, not level alone. -/
theorem bottom_attached_foot_mem_retained
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H) (c : unitInterval)
    (hc : (c:ℝ)=0 ∨ (c:ℝ)=1)
    (v : Metric.closedBall (0:Fin 3 → ℝ) F.base.radius) (s : unitInterval) :
    F.map ((c,v),s) ∈ retainedSet R m := by
  have hheight : ∀ (v : Metric.closedBall (0:Fin 3 → ℝ) F.base.radius)
      (s : unitInterval), R.function (F.map ((c,v),s)) = R.inputs.level m := by
    intro v s
    exact F.attached_foot_height ((c,v),s) hc rfl
  have ha : F.map ((c,⟨0,Metric.mem_closedBall_self F.base.radius_pos.le⟩),0) ∈
      retained {x | R.inputs.level m ≤ R.function x} := by
    rw [F.zero,F.base.chart_formula H]
    exact original_chart_foot_anchor C H hc
  exact whole_level_foot_mem_retained F.base.radius_pos.le F.map F.closed_embedding.continuous
    R.function (R.inputs.level m) c hheight ha v s

theorem top_attached_foot_mem_retained
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (F : TopWholeCalibratedHalfhandle R C H) (c : unitInterval)
    (hc : (c:ℝ)=0 ∨ (c:ℝ)=1)
    (v : Metric.closedBall (0:Fin 3 → ℝ) F.base.radius) (s : unitInterval) :
    F.map ((c,v),s) ∈ retainedSet R m := by
  have hheight : ∀ (v : Metric.closedBall (0:Fin 3 → ℝ) F.base.radius)
      (s : unitInterval), R.function (F.map ((c,v),s)) = R.inputs.level m := by
    intro v s
    exact F.attached_foot_height ((c,v),s) hc rfl
  have ha : F.map ((c,⟨0,Metric.mem_closedBall_self F.base.radius_pos.le⟩),0) ∈
      retained {x | R.inputs.level m ≤ R.function x} := by
    rw [F.zero,F.base.chart_formula H]
    exact original_chart_foot_anchor C H hc
  exact whole_level_foot_mem_retained F.base.radius_pos.le F.map F.closed_embedding.continuous
    R.function (R.inputs.level m) c hheight ha v s

end Poincare4D.ActualWholeRetainedHalfhandle
