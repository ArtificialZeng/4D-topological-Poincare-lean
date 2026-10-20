import ActualWholeAttachedFeet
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
  ActualWholeCalibratedHalfhandle ActualCompensatedRetainedFoot ActualClosedTailCompactRegion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

theorem bottom_initial_height
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H)
    (S : RetainedHalfhandleScalarControl F.parameters) {e : unitInterval}
    (A : InwardScaleChoice F.parameters.width S.normal_width e)
    (q : WholeHalfHandleDomain F.base.radius) (ht : (q.1.1:ℝ) ∈ Icc (0:ℝ) S.end_width) :
    R.function (F.map (wholeNormalScale A.scale q)) =
      R.bottom_function (T.center (q.1.1:ℝ)) := by
  let q' := wholeNormalScale A.scale q
  have hν : F.parameters.width*(q'.2:ℝ) ∈ Icc (0:ℝ) S.normal_width :=
    A.normal_bound F.parameters.width_pos.le q.2
  have hwindow : |((F.parameters.map q').1.1:ℝ)-0| < C.width := by
    rw [F.parameters.scalar_formula]
    simpa only [sub_zero,q',wholeNormalScale] using S.initial_window (q.1.1:ℝ) ht
      (F.parameters.width*(q'.2:ℝ)) hν
  change R.function (F.map q') = _
  rw [F.height,BottomWholeCalibratedHalfhandle.base_point,
    F.base.endpoint_readout _ (Or.inl rfl) hwindow,F.parameters.scalar_formula]
  exact S.initial_height (q.1.1:ℝ) ht (F.parameters.width*(q'.2:ℝ)) hν

theorem bottom_terminal_height
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H)
    (S : RetainedHalfhandleScalarControl F.parameters) {e : unitInterval}
    (A : InwardScaleChoice F.parameters.width S.normal_width e)
    (q : WholeHalfHandleDomain F.base.radius) (ht : (q.1.1:ℝ) ∈ Icc (1-S.end_width) 1) :
    R.function (F.map (wholeNormalScale A.scale q)) =
      R.bottom_function (T.center (q.1.1:ℝ)) := by
  let q' := wholeNormalScale A.scale q
  have hν : F.parameters.width*(q'.2:ℝ) ∈ Icc (0:ℝ) S.normal_width :=
    A.normal_bound F.parameters.width_pos.le q.2
  have hwindow : |((F.parameters.map q').1.1:ℝ)-1| < C.width := by
    rw [F.parameters.scalar_formula]
    simpa only [sub_zero,q',wholeNormalScale] using S.terminal_window (q.1.1:ℝ) ht
      (F.parameters.width*(q'.2:ℝ)) hν
  change R.function (F.map q') = _
  rw [F.height,BottomWholeCalibratedHalfhandle.base_point,
    F.base.endpoint_readout _ (Or.inr rfl) hwindow,F.parameters.scalar_formula]
  exact S.terminal_height (q.1.1:ℝ) ht (F.parameters.width*(q'.2:ℝ)) hν

theorem top_initial_height
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (F : TopWholeCalibratedHalfhandle R C H)
    (S : RetainedHalfhandleScalarControl F.parameters) {e : unitInterval}
    (A : InwardScaleChoice F.parameters.width S.normal_width e)
    (q : WholeHalfHandleDomain F.base.radius) (ht : (q.1.1:ℝ) ∈ Icc (0:ℝ) S.end_width) :
    R.function (F.map (wholeNormalScale A.scale q)) =
      R.top_function (T.center (q.1.1:ℝ)) := by
  let q' := wholeNormalScale A.scale q
  have hν : F.parameters.width*(q'.2:ℝ) ∈ Icc (0:ℝ) S.normal_width :=
    A.normal_bound F.parameters.width_pos.le q.2
  have hwindow : |((F.parameters.map q').1.1:ℝ)-0| < C.width := by
    rw [F.parameters.scalar_formula]
    simpa only [sub_zero,q',wholeNormalScale] using S.initial_window (q.1.1:ℝ) ht
      (F.parameters.width*(q'.2:ℝ)) hν
  change R.function (F.map q') = _
  rw [F.height,TopWholeCalibratedHalfhandle.base_point,
    F.base.endpoint_readout _ (Or.inl rfl) hwindow,F.parameters.scalar_formula]
  exact S.initial_height (q.1.1:ℝ) ht (F.parameters.width*(q'.2:ℝ)) hν

theorem top_terminal_height
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (F : TopWholeCalibratedHalfhandle R C H)
    (S : RetainedHalfhandleScalarControl F.parameters) {e : unitInterval}
    (A : InwardScaleChoice F.parameters.width S.normal_width e)
    (q : WholeHalfHandleDomain F.base.radius) (ht : (q.1.1:ℝ) ∈ Icc (1-S.end_width) 1) :
    R.function (F.map (wholeNormalScale A.scale q)) =
      R.top_function (T.center (q.1.1:ℝ)) := by
  let q' := wholeNormalScale A.scale q
  have hν : F.parameters.width*(q'.2:ℝ) ∈ Icc (0:ℝ) S.normal_width :=
    A.normal_bound F.parameters.width_pos.le q.2
  have hwindow : |((F.parameters.map q').1.1:ℝ)-1| < C.width := by
    rw [F.parameters.scalar_formula]
    simpa only [sub_zero,q',wholeNormalScale] using S.terminal_window (q.1.1:ℝ) ht
      (F.parameters.width*(q'.2:ℝ)) hν
  change R.function (F.map q') = _
  rw [F.height,TopWholeCalibratedHalfhandle.base_point,
    F.base.endpoint_readout _ (Or.inr rfl) hwindow,F.parameters.scalar_formula]
  exact S.terminal_height (q.1.1:ℝ) ht (F.parameters.width*(q'.2:ℝ)) hν

end Poincare4D.ActualWholeRetainedHalfhandle
