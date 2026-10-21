import NativeCancelFieldAssembly

/-! Actual compact height slabs are already forced by the original
compactly supported gradient-like field and its strict off-critical descent. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCompactGradientSlab
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable (D : GradientLikeStrip fiveModel g a b crit)
include D

/-- Off the original field's closed support, a strip point must be one of
the original finitely many critical points: otherwise strict descent fails. -/
theorem heightStrip_subset_support_union_crit :
    g ⁻¹' Icc a b⊆tsupport D.V ∪ (crit:Set (CappedCylinder (U:Set P))) := by
  intro x hx
  by_cases hc : x∈crit
  · exact Or.inr hc
  · left
    by_contra hs
    have hz : D.V x=0 := image_eq_zero_of_notMem_tsupport hs
    have hneg := D.neg x hx hc
    simp [hz] at hneg

/-- Closed height slabs contained in the original strip are compact.
Only global continuity is needed for their closedness. -/
theorem isCompact_heightSlab_of_continuous (hg : Continuous g) {c d : ℝ}
    (hac : a≤c) (hdb : d≤b) : IsCompact (g ⁻¹' Icc c d) := by
  apply (D.compact.union crit.finite_toSet.isCompact).of_isClosed_subset
    (isClosed_Icc.preimage hg)
  intro x hx
  apply heightStrip_subset_support_union_crit D
  exact ⟨hac.trans hx.1,hx.2.trans hdb⟩

/-- Requested actual API, using the original globally smooth height.
No properness, compact-slab premise, F or c≤d is required. -/
theorem isCompact_heightSlab (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {c d : ℝ}
    (hac : a≤c) (hdb : d≤b) : IsCompact (g ⁻¹' Icc c d) :=
  isCompact_heightSlab_of_continuous D hg.continuous hac hdb

end Poincare4D.NativeRelativeCriticalSwap.NativeCompactGradientSlab
