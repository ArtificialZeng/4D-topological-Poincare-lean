import ActualAllPhysicalFrontierCharts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFullPhysicalFrontierAtlas
open ProperCobordism OriginalCountableMorseDecomposition OriginalFinitePi0Augmentation
  OriginalFiniteProperCollapse ActualFinitePhysicalHalfhandleFamily
  ActualWholeHalfhandleTailAdjunction ActualPhysicalStageRefinement

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {low mid deep : ℕ} {hmd : mid≤deep}

/-- Complete actual local-flat FRONTIER PAIR ATLAS of ANY already-selected
coherent Q on the SAME original D. No new Q is chosen, no desired atlas is
assumed, and original D supplies every signed endpoint derivative internally.
The actual carrier is Q.family's NEW Aplus, not D.Aplus. -/
theorem exists_actual_physical_frontier_pair_atlas
    (D : FiniteStageGeometry R low mid deep hmd)
    (Q : FinitePhysicalRetainedFamily (stageFamily D)) :
    let A : Set (CappedCylinder (U:Set P)) :=
      Aplus R mid (fun i=>(Q.family.Sb i).calibrated) (fun j=>(Q.family.St j).calibrated)
    let B : Set (CappedCylinder (U:Set P)) := range (bottom (U:Set P))
    let T : Set (CappedCylinder (U:Set P)) := range (top (U:Set P))
    (∀x∈frontier A,x∉B → x∉T →
      ∃φ : OpenPartialHomeomorph (ℝ×(Fin 4→ℝ)) (CappedCylinder (U:Set P)),
        x∈φ.target ∧ ∀y∈φ.source,(φ y∈A ↔ y.1≤0) ∧ φ y∉B ∧ φ y∉T) ∧
    (∀x∈frontier A,x∈B →
      ∃φ : OpenPartialHomeomorph ((ℝ×(Fin 3→ℝ))×Ici (0:ℝ)) (CappedCylinder (U:Set P)),
        x∈φ.target ∧ ∀y∈φ.source,(φ y∈A ↔ y.1.1≤0) ∧
          (φ y∈B ↔ (y.2:ℝ)=0) ∧ φ y∉T) ∧
    (∀x∈frontier A,x∈T →
      ∃φ : OpenPartialHomeomorph ((ℝ×(Fin 3→ℝ))×Ici (0:ℝ)) (CappedCylinder (U:Set P)),
        x∈φ.target ∧ ∀y∈φ.source,(φ y∈A ↔ y.1.1≤0) ∧
          (φ y∈T ↔ (y.2:ℝ)=0) ∧ φ y∉B) := by
  dsimp only
  exact ⟨all_real_frontier_charts Q
      (fun i=>(bottomStageDerivativeSigns D i).1)
      (fun i=>(bottomStageDerivativeSigns D i).2)
      (fun j=>(topStageDerivativeSigns D j).1)
      (fun j=>(topStageDerivativeSigns D j).2),
    all_bottom_frontier_charts Q
      (fun i=>(bottomStageDerivativeSigns D i).1)
      (fun i=>(bottomStageDerivativeSigns D i).2)
      (fun j=>(topStageDerivativeSigns D j).1)
      (fun j=>(topStageDerivativeSigns D j).2),
    all_top_frontier_charts Q
      (fun i=>(bottomStageDerivativeSigns D i).1)
      (fun i=>(bottomStageDerivativeSigns D i).2)
      (fun j=>(topStageDerivativeSigns D j).1)
      (fun j=>(topStageDerivativeSigns D j).2)⟩

end Poincare4D.ActualFullPhysicalFrontierAtlas
