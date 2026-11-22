import A3RRawShell

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A marked upper point in the ambient interior of the carrier makes the
frozen boundary prescription impossible. Its required value is a local
maximum and the same point is required to be regular. -/
theorem no_boundaryData_of_interior_upper {Z : RelTriad U} {x : W U}
    (hx : x ∈ interior Z.carrier) (hU : x ∈ Z.upper) (hi : nativeModel.IsInteriorPoint x) :
    IsEmpty (B2S.BoundaryData Z) := by
  constructor
  intro D
  have hxN : x ∈ D.N := D.faces_in (by rw [Z.boundary_eq]; exact Or.inr hU)
  have hm : IsLocalMin (fun y => -D.base y) x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    change -D.base x ≤ -D.base y
    rw [D.upper x hU]
    exact neg_le_neg (D.range y hy).2
  have hc := H1.H1Neat_isCriticalPointAt_of_isLocalMin nativeModel hi hm
  change mvfderiv nativeModel (fun y => -D.base y) x = 0 at hc
  rw [mvfderiv_fun_neg,neg_eq_zero] at hc
  exact D.regular x ⟨hxN,interior_subset hx⟩ hc

theorem no_roundedInput_of_interior_upper {Z : RelTriad U} {x : W U}
    (hx : x ∈ interior Z.carrier) (hU : x ∈ Z.upper) (hi : nativeModel.IsInteriorPoint x) :
    IsEmpty (RoundedInput Z) :=
  ⟨fun A => (no_boundaryData_of_interior_upper hx hU hi).false A.boundaryData⟩

/-- The same obstruction at the lower endpoint uses the lower value
directly as a local minimum. -/
theorem no_boundaryData_of_interior_lower {Z : RelTriad U} {x : W U}
    (hx : x ∈ interior Z.carrier) (hL : x ∈ Z.lower) (hi : nativeModel.IsInteriorPoint x) :
    IsEmpty (B2S.BoundaryData Z) := by
  constructor
  intro D
  have hxN : x ∈ D.N := D.faces_in (by rw [Z.boundary_eq]; exact Or.inl (Or.inl hL))
  have hm : IsLocalMin D.base x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    change D.base x ≤ D.base y
    rw [D.lower x hL]
    exact (D.range y hy).1
  exact D.regular x ⟨hxN,interior_subset hx⟩
    (H1.H1Neat_isCriticalPointAt_of_isLocalMin nativeModel hi hm)

end Poincare4D.H2F
