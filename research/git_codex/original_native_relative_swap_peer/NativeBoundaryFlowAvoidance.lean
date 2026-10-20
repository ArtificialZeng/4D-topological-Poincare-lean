import NativeThickTrajectoryEntry

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
namespace RelativeGradientFlow
variable {D:GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)

omit [T2Space P] in
/-- No actual physical-boundary trajectory enters any original interior
normal-chart ball. This uses the proved original end-preserving flow. -/
theorem flow_not_mem_chart_of_boundary
    (hint:∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→
      nativeModel.IsInteriorPoint x)
    {x:CappedCylinder (U:Set P)} (hx:x∈nativeModel.boundary _) (t:ℝ)
    (p:CappedCylinder (U:Set P)) (hp:p∈crit) :
    F.flow t x∉(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' := by
  intro hm
  have hi := (F.flow_interior_iff x t).mp (hint p hp _ hm)
  exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi hx

omit [T2Space P] in
theorem boundary_mem_regularFlowDomain
    (hint:∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→
      nativeModel.IsInteriorPoint x)
    {x:CappedCylinder (U:Set P)} (hx:x∈nativeModel.boundary _) {c:ℝ}
    (hxg:g x∈Ioo a b) : x∈F.regularFlowDomain c :=
  ⟨hxg,fun t _ p hp hm=>F.flow_not_mem_chart_of_boundary hint hx t p hp
    (D.closedSmallBall_subset_image_ball p hp hm)⟩

omit [T2Space P] in
theorem π_mem_boundary
    {x:CappedCylinder (U:Set P)} (hx:x∈nativeModel.boundary _) (c:ℝ) :
    F.π c x∈nativeModel.boundary _ := by
  by_contra hn
  have hi := (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint (F.π c x)).mpr hn
  have hix := (F.flow_interior_iff x (g x-c)).mp hi
  exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hix hx

omit [T2Space P] in
theorem thick_subset_interior
    (hint:∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→
      nativeModel.IsInteriorPoint x)
    (p:CappedCylinder (U:Set P)) (hp:p∈crit) {ε r:ℝ} (hε:0<ε)
    (hr:r^2≤2*ε) (hR:3*ε≤(D.chart p hp).R^2) (c:ℝ) :
    F.thick p hp ε c r⊆nativeModel.interior _ := by
  intro x hx
  unfold thick at hx
  split_ifs at hx
  · obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hx
    exact (F.flow_interior_iff _ _).mpr
      (hint p hp _ ((D.chart p hp).image_rightTube_subset_image_ball hε hr hR ⟨y,hy,rfl⟩))
  · obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hx
    exact (F.flow_interior_iff _ _).mpr
      (hint p hp _ ((D.chart p hp).image_leftTube_subset_image_ball hε hr hR ⟨y,hy,rfl⟩))

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
