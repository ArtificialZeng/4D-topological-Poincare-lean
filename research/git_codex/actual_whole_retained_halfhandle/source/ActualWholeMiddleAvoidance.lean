import InwardScaleChoice
import RetainedHalfhandleScalarControl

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
  ActualWholeCalibratedHalfhandle ActualClosedTailCompactRegion ActualCompactMiddleAvoidance

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

/-- The actual SAME-R DS138 middle avoidance applies to the SAME saved whole
collar after a positive inward reduction. This uses the actual retained set. -/
theorem exists_bottom_middle_scale
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H)
    (S : RetainedHalfhandleScalarControl F.parameters) :
    ∃ e : unitInterval, 0 < (e:ℝ) ∧ (e:ℝ) < 1 ∧
      ∀ (A : InwardScaleChoice F.parameters.width S.normal_width e)
        (q : WholeHalfHandleDomain F.base.radius),
        (q.1.1:ℝ) ∈ Icc S.end_width (1-S.end_width) →
          F.map (wholeNormalScale A.scale q) ∉ retainedSet R m := by
  have hδ0 : 0 < S.end_width/2 := half_pos S.end_width_pos
  have hδ1 : S.end_width/2 < 1/2 := by linarith [S.end_width_small]
  obtain ⟨e,hepos,heone,havoid⟩ :=
    exists_positive_scaled_time_avoiding_retained_bottom R m T F.base.tube F.collar hδ0 hδ1
  refine ⟨e,hepos,heone,?_⟩
  intro A q ht
  let q' := wholeNormalScale A.scale q
  have hν : F.parameters.width*(q'.2:ℝ) ∈ Icc (0:ℝ) S.normal_width :=
    A.normal_bound F.parameters.width_pos.le q.2
  have hmid : ((F.parameters.map q').1.1:ℝ) ∈
      Icc (S.end_width/2) (1-S.end_width/2) := by
    rw [F.parameters.scalar_formula]
    exact S.middle_interval (q.1.1:ℝ) ht (F.parameters.width*(q'.2:ℝ)) hν
  let u : Icc (S.end_width/2) (1-S.end_width/2) :=
    ⟨((F.parameters.map q').1.1:ℝ),hmid⟩
  have hclock : ((F.parameters.map q').2:ℝ) ≤ (e:ℝ) :=
    A.parameter_clock_bound F.parameters F.collar.width_pos q
  let clock : unitInterval := unscaleTime e hepos (F.parameters.map q').2 hclock
  have hrep : ((inclusion_t_to_Icc01 hδ0 hδ1 u,(F.parameters.map q').1.2),
      scaledTime e clock) = F.parameters.map q' := by
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        rfl
      · rfl
    · exact scaledTime_unscaleTime e hepos (F.parameters.map q').2 hclock
  change F.collar.map (F.parameters.map q') ∉ retainedSet R m
  rw [←hrep]
  exact havoid u (F.parameters.map q').1.2 clock

/-- The actual SAME-R DS138 middle avoidance applies to the SAME saved whole
collar after a positive inward reduction. This uses the actual retained set. -/
theorem exists_top_middle_scale
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (F : TopWholeCalibratedHalfhandle R C H)
    (S : RetainedHalfhandleScalarControl F.parameters) :
    ∃ e : unitInterval, 0 < (e:ℝ) ∧ (e:ℝ) < 1 ∧
      ∀ (A : InwardScaleChoice F.parameters.width S.normal_width e)
        (q : WholeHalfHandleDomain F.base.radius),
        (q.1.1:ℝ) ∈ Icc S.end_width (1-S.end_width) →
          F.map (wholeNormalScale A.scale q) ∉ retainedSet R m := by
  have hδ0 : 0 < S.end_width/2 := half_pos S.end_width_pos
  have hδ1 : S.end_width/2 < 1/2 := by linarith [S.end_width_small]
  obtain ⟨e,hepos,heone,havoid⟩ :=
    exists_positive_scaled_time_avoiding_retained_top R m T F.base.tube F.collar hδ0 hδ1
  refine ⟨e,hepos,heone,?_⟩
  intro A q ht
  let q' := wholeNormalScale A.scale q
  have hν : F.parameters.width*(q'.2:ℝ) ∈ Icc (0:ℝ) S.normal_width :=
    A.normal_bound F.parameters.width_pos.le q.2
  have hmid : ((F.parameters.map q').1.1:ℝ) ∈
      Icc (S.end_width/2) (1-S.end_width/2) := by
    rw [F.parameters.scalar_formula]
    exact S.middle_interval (q.1.1:ℝ) ht (F.parameters.width*(q'.2:ℝ)) hν
  let u : Icc (S.end_width/2) (1-S.end_width/2) :=
    ⟨((F.parameters.map q').1.1:ℝ),hmid⟩
  have hclock : ((F.parameters.map q').2:ℝ) ≤ (e:ℝ) :=
    A.parameter_clock_bound F.parameters F.collar.width_pos q
  let clock : unitInterval := unscaleTime e hepos (F.parameters.map q').2 hclock
  have hrep : ((inclusion_t_to_Icc01 hδ0 hδ1 u,(F.parameters.map q').1.2),
      scaledTime e clock) = F.parameters.map q' := by
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        rfl
      · rfl
    · exact scaledTime_unscaleTime e hepos (F.parameters.map q').2 hclock
  change F.collar.map (F.parameters.map q') ∉ retainedSet R m
  rw [←hrep]
  exact havoid u (F.parameters.map q').1.2 clock

end Poincare4D.ActualWholeRetainedHalfhandle
