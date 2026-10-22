import FiniteMixedCoordinateChoice

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetFiniteChoice
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover FiniteNativePatchFamily

/-- The unchanged full raw target, with all finite cores selected. -/
theorem fixedSheetFiniteChoiceTarget_holds : fixedSheetFiniteChoiceTarget :=
  finite_mixed_coordinate_choice

/-- With no coordinates, the zero master parameter is the original disk;
no Sard invocation or nonempty-index premise is needed. -/
theorem empty_master_choice
    (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (d : ℂ → X) (g : CellBoundary 3 → X)
    (e : Fin 0 → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin 0 → ℂ → ℝ) (A : Fin 0 → Set MixedSpace)
    (η : ℝ) (hη : 0 < η) (R : Set MixedSpace)
    (hinit : NativeMixedSurjectiveOn d g R) :
    ∃ v : Parameters 0, ‖v‖ < η ∧
      NativeMixedSurjectiveOn (masterFamily e ρ d v) g (R ∪ ⋃ i, A i) := by
  have hzero : masterFamily e ρ d 0 = d := ordered_zero e ρ d (List.finRange 0)
  have hu : (⋃ i, A i) = ∅ := by ext p; simp
  refine ⟨0, by simpa only [norm_zero] using hη, ?_⟩
  simpa only [hzero, hu, union_empty] using hinit

#print axioms fixedSheetFiniteChoiceTarget_holds
#print axioms empty_master_choice
end Poincare4D.ActualFixedSheetFiniteChoice
