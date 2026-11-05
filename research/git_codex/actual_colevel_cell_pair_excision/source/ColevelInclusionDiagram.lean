import ColevelCellInteriors

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelCellPairExcision
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
  (T : CutFamily F c ε) (S : Set T.adjunction)
  (hLS : range T.lowerCopy⊆S)
  (hCS : ∀j : Index F c,MapsTo (cellIntoAdjunction T j) (cellCollarSet F c j) S)

/-- The literal original inclusion sum commutes with identity-ambient base
expansion. No abstract isomorphism or collar/excision conclusion is an input. -/
theorem colevelCellSum_baseExpansion_value
    (x : ∀j : Index F c,integralRelativeHomology 2 (cellFace F c j)) :
    letI := indexFintype F c
    integralRelativeHomologyMap 2 (ContinuousMap.id T.adjunction)
      (show MapsTo (ContinuousMap.id T.adjunction) (range T.lowerCopy) S from fun _ h => hLS h)
      (colevelCellSum T x)=
      ∑j,integralRelativeHomologyMap 2 (cellIntoAdjunction T j) (hCS j)
        (integralRelativeHomologyMap 2 (ContinuousMap.id (cellSpace F c j))
          (show MapsTo (ContinuousMap.id (cellSpace F c j))
            (cellFace F c j) (cellCollarSet F c j) from fun _ h => cellFace_subset_collar F c j h)
          (x j)) := by
  let := indexFintype F c
  change integralRelativeHomologyMap 2 (ContinuousMap.id T.adjunction) _
      (∑j,integralRelativeHomologyMap 2 (cellIntoAdjunction T j) (cellIntoAdjunction_maps T j) (x j))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let hf := cellIntoAdjunction_maps T j
  let hb : MapsTo (ContinuousMap.id (cellSpace F c j))
      (cellFace F c j) (cellCollarSet F c j) := fun _ h => cellFace_subset_collar F c j h
  let hglobal : MapsTo (ContinuousMap.id T.adjunction) (range T.lowerCopy) S := fun _ h => hLS h
  have hl := integralRelativeHomologyMap_comp 2 (cellIntoAdjunction T j)
    (ContinuousMap.id T.adjunction) hf hglobal
  have hr := integralRelativeHomologyMap_comp 2 (ContinuousMap.id (cellSpace F c j))
    (cellIntoAdjunction T j) hb (hCS j)
  calc
    integralRelativeHomologyMap 2 (ContinuousMap.id T.adjunction) hglobal
        (integralRelativeHomologyMap 2 (cellIntoAdjunction T j) hf (x j))=
      integralRelativeHomologyMap 2 ((ContinuousMap.id T.adjunction).comp (cellIntoAdjunction T j))
        (hglobal.comp hf) (x j) := (LinearMap.congr_fun hl (x j)).symm
    _=integralRelativeHomologyMap 2 ((cellIntoAdjunction T j).comp
        (ContinuousMap.id (cellSpace F c j))) ((hCS j).comp hb) (x j) := rfl
    _=integralRelativeHomologyMap 2 (cellIntoAdjunction T j) (hCS j)
        (integralRelativeHomologyMap 2 (ContinuousMap.id (cellSpace F c j)) hb (x j)) :=
      LinearMap.congr_fun hr (x j)

#print axioms colevelCellSum_baseExpansion_value
end Poincare4D.ActualColevelCellPairExcision
