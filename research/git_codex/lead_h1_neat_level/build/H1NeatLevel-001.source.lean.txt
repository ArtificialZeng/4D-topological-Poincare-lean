import H1NeatPiece
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- Fermat in the extended chart, at an interior point of a model with corners. -/
theorem H1Neat_isCriticalPointAt_of_isLocalMin
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H M] {f : M → ℝ} {x : M}
    (hi : I.IsInteriorPoint x) (hm : IsLocalMin f x) :
    Morse.IsCriticalPointAt I f x := by
  have hinv : (extChartAt I x).symm ((extChartAt I x) x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hmin : IsLocalMin (f ∘ (extChartAt I x).symm) ((extChartAt I x) x) := by
    apply IsLocalMin.comp_continuous
    · simpa only [hinv] using hm
    · exact continuousAt_extChartAt_symm x
  have hzero : fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ) x f)
      (range I) ((extChartAt I x) x) = 0 := by
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi)]
    simpa [writtenInExtChartAt] using hmin.fderiv_eq_zero
  change mfderiv I 𝓘(ℝ) f x = 0
  unfold mfderiv
  split
  · rw [hzero]
    simp
  · rfl

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The full level is the frontier of the same superlevel set. -/
theorem neatLevelTarget_holds (U : Opens P) : neatLevelTarget U := by
  intro A N
  apply Subset.antisymm N.frontier_subset
  intro x hx
  have hxA : x ∈ A := by rw [N.eq]; exact le_of_eq hx.symm
  by_contra hxf
  have hxi : x ∈ interior A := by
    by_contra hni
    exact hxf (by rw [frontier]; exact ⟨subset_closure hxA, hni⟩)
  have hm : IsLocalMin N.ρ x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hxi] with y hy
    rw [N.eq] at hy
    exact hx ▸ hy
  rcases nativeModel.isInteriorPoint_or_isBoundaryPoint x with hi | hb
  · exact N.regular x hx (H1Neat_isCriticalPointAt_of_isLocalMin nativeModel hi hm)
  · have he : x ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) := by
      rw [← CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
      exact hb
    rcases he with ⟨p, rfl⟩ | ⟨u, rfl⟩
    · apply N.bottom_regular p hx
      apply H1Neat_isCriticalPointAt_of_isLocalMin 𝓘(ℝ,Euclidean4)
      · simp [ModelWithCorners.IsInteriorPoint]
      · exact hm.comp_continuous (bottom (U : Set P)).continuous.continuousAt
    · apply N.top_regular u hx
      apply H1Neat_isCriticalPointAt_of_isLocalMin 𝓘(ℝ,Euclidean4)
      · simp [ModelWithCorners.IsInteriorPoint]
      · exact hm.comp_continuous (top (U : Set P)).continuous.continuousAt
end Poincare4D.H1
