import B2SCollarRebase
import B2SSurvivorLocalizedPairRemoval

set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U}

/-- Geometric inputs to the survivor-localized construction, quantified over
the very crossing used by the frozen cancellation statement. -/
def B2CCancellationClearance (D : BoundaryData Z) : Prop :=
  ∀ (S : MorseState D) (C : NativePair S) (X : OneCrossing C),
    closure (range X.gamma) ⊆ originalCancellationRoom D ∧
    originalSweep C (C.b - C.a) (originalStripUnitDefect C) ∩
      S.f ⁻¹' Ioo C.a C.b ⊆ originalCancellationRoom D ∧
    Disjoint (Crit S \ {C.p, C.q}) (closure D.N)

/-- Assemble the three exact clearance conditions into frozen pair removal. -/
theorem b2s7_of_clearance (D : BoundaryData Z)
    (h : B2CCancellationClearance D) : B2S7 D := by
  intro S C X
  obtain ⟨hclear, hOld, hmark⟩ := h S C X
  exact original_pairRemoval_of_cleared_defect_and_survivor_centers X hclear hOld hmark

/-- Universal frozen cancellation on a fixed triad would force every native
crossing on that triad to be absent. The rebasing keeps its original flow. -/
theorem universal_b2s7_iff_no_crossing :
    (∀ D : BoundaryData Z, B2S7 D) ↔
      (∀ (D : BoundaryData Z) (S : MorseState D) (C : NativePair S), IsEmpty (OneCrossing C)) := by
  constructor
  · intro h D S C
    refine ⟨fun X => ?_⟩
    obtain ⟨D', S', C', X', hcounter⟩ := expandedCollarCounterexample_holds X
    exact (show ¬ B2S7 D' from by tauto) (h D')
  · intro h D S C X
    exact (h D S C).false X |>.elim

end Poincare4D.B2S
