import I3CActualContourArcs
import I3CContourArcSelection
import I3CSelectionTruth

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C
open DifferentialGeometry.Topology Section10Skeleton OriginalCountableMorseDecomposition
open ProperCobordism NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {X : Set (W U)} {N : NeatFrontier U X} {B : Set (W U)} {n : ℕ}

theorem boundaryEncounterSelectionLeaf_holds (R : OriginalRealization U) :
    BoundaryEncounterSelectionLeaf R := by
  classical
  intro m b n X N S hPos _
  by_cases hC : ∃ (i : Fin S.geometry.presentation.count)
    (C : contourComponents N (S.geometry.disk i).read), C.val ⊆ cutBall
  · obtain ⟨i,C,hCi⟩ := hC
    let _ : Finite S.geometry.Components := S.finite_contours
    let _ : Finite (contourComponents N (S.geometry.disk i).read) :=
      Finite.of_injective (fun D => (⟨i,D⟩ : S.geometry.Components)) (by
        intro a b h
        cases h
        rfl)
    exact Or.inr (Or.inl ⟨i,innermost_circle_when_some_component_is_interior (S.geometry.disk i) ⟨C,hCi⟩⟩)
  · have hNE : Nonempty S.geometry.Components := (Nat.card_pos_iff.mp hPos).1
    obtain ⟨⟨i,C⟩⟩ := hNE
    obtain ⟨p,hp,_⟩ := C.property
    exact Or.inr (Or.inr (actual_crosscut_selection_of_boundary_arcs S i ⟨p,hp⟩
      (fun D e => hC ⟨i,D,e⟩)
      (fun _ hz hs => actual_contour_component_arc (S.geometry.disk i) (S.geometry.boundary i) hz hs)))

end Poincare4D.H1.Handle.I3C
