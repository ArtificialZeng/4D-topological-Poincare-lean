import ColevelPairTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelTwoBasis
open DifferentialGeometry.Topology
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualJointRoundingContract ActualOriginalCommonDeepPair
open ActualAllStrataLocalTwoPair
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

theorem actualMixedCellCoordinates_single_self (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (i : AllTwo F c) (n : ℤ) :
    actualMixedCellCoordinates F c (Finsupp.single i n) i.val=
      n • actualLocalCoreClass F c i.val i.property := by
  let _ := indexFintype F c
  simpa only [actualMixedCellCoordinates,int_smul_eq_zsmul] using
    mixedCoordinateMap_single (fun j : Index F c => cellDegree F c j=2)
      (fun j => integralRelativeHomology 2 (cellFace F c j)) (actualLocalCoreClass F c) i n

theorem actualMixedCellCoordinates_single_other (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (i : AllTwo F c) (n : ℤ) (j : Index F c) (hj : j≠i.val) :
    actualMixedCellCoordinates F c (Finsupp.single i n) j=0 := by
  let _ := indexFintype F c
  by_cases h:cellDegree F c j=2
  · have hi : (⟨j,h⟩ : AllTwo F c)≠i := fun he => hj (congrArg Subtype.val he)
    simp [actualMixedCellCoordinates,mixedCoordinateMap,h,Finsupp.single_eq_of_ne hi]
  · simp [actualMixedCellCoordinates,mixedCoordinateMap,h]

theorem actual_core_inclusion_transport (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A) (i : AllTwo F c) :
    adjunctionPairTransport F A a
      (ActualColevelCellPairExcision.colevelCellSum A.cut
        (actualMixedCellCoordinates F c (Finsupp.single i 1)))=
    integralRelativeHomologyMap 2 (allUpperCore2 F A a i) (allUpperCore2_maps F A a i)
      normalizedSourceClass := by
  let _ := indexFintype F c
  have hsum : ActualColevelCellPairExcision.colevelCellSum A.cut
      (actualMixedCellCoordinates F c (Finsupp.single i 1))=
      integralRelativeHomologyMap 2
        (ActualColevelCellPairExcision.cellIntoAdjunction A.cut i.val)
        (ActualColevelCellPairExcision.cellIntoAdjunction_maps A.cut i.val)
        (actualLocalCoreClass F c i.val i.property) := by
    change (∑j,integralRelativeHomologyMap 2 _ _
      (actualMixedCellCoordinates F c (Finsupp.single i 1) j))=_
    rw [Finset.sum_eq_single i.val]
    · rw [actualMixedCellCoordinates_single_self,one_smul]
      rfl
    · intro j _ hji
      rw [actualMixedCellCoordinates_single_other F c i 1 j hji,map_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hsum]
  change integralRelativeHomologyMap 2 _ _
    (integralRelativeHomologyMap 2 _ _ (integralRelativeHomologyMap 2 _ _ normalizedSourceClass))=_
  rw [←LinearMap.comp_apply,←integralRelativeHomologyMap_comp]
  rw [←LinearMap.comp_apply,←integralRelativeHomologyMap_comp]
  rfl

/-- The concrete geometric assembly is EXACTLY the frozen Finsupp linear
combination of actual original upper cores. This does not assume R1. -/
theorem colevelAssembly_eq_basis (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A) :
    colevelAssembly F A a=(colevelBasisMap F A a).toAddMonoidHom := by
  apply Finsupp.addHom_ext'
  intro i
  apply AddMonoidHom.ext_int
  change colevelAssembly F A a (Finsupp.single i 1)=colevelBasisMap F A a (Finsupp.single i 1)
  rw [colevelBasisMap,Finsupp.linearCombination_single,one_smul]
  exact actual_core_inclusion_transport F A a i

theorem colevelBasisMap_bijective_of_actual_cell_sum
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (h : Bijective (ActualColevelCellPairExcision.colevelCellSum A.cut)) :
    Bijective (colevelBasisMap F A a) := by
  have hh:=colevelAssembly_bijective_of_actual_cell_sum F A a h
  rw [colevelAssembly_eq_basis] at hh
  exact hh

#print axioms colevelAssembly_eq_basis
#print axioms colevelBasisMap_bijective_of_actual_cell_sum
end Poincare4D.ActualColevelTwoBasis
