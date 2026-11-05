import ColevelThreeCoordinates
import ColevelThreeCellExcision

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelThreeBasis
open DifferentialGeometry.Topology
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualJointRoundingContract ActualOriginalCommonDeepPair
open ActualAllStrataLocalTwoPair ActualOriginalHandleBoundary
open ActualColevelTwoBasis
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- The genuine pair map of SAME a in degree three. -/
def adjunctionPairTransport3 (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) :
    integralRelativeHomology 3 (range A.cut.lowerCopy) →ₗ[ℤ]
      integralRelativeHomology 3 (transportedLowerCut F A a) :=
  integralRelativeHomologyMap 3 ⟨a,a.continuous⟩ (adjunctionToUpper_maps F A a)

theorem adjunctionPairTransport3_bijective (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A) :
    Bijective (adjunctionPairTransport3 F A a) := by
  let e:=integralRelativeHomologyHomeomorphIso 3 a (range A.cut.lowerCopy)
    (transportedLowerCut F A a) (adjunctionToUpper_maps F A a) (upperToAdjunction_maps F A a)
  have hl (x) : e.inv.hom (e.hom.hom x)=x :=
    congrArg (fun f => f.hom x) e.hom_inv_id
  have hr (x) : e.hom.hom (e.inv.hom x)=x :=
    congrArg (fun f => f.hom x) e.inv_hom_id
  change Bijective e.hom.hom
  constructor
  · intro x y h
    have hh:=congrArg e.inv.hom h
    simpa only [hl] using hh
  · intro x
    exact ⟨e.inv.hom x,hr x⟩

/-- Concrete original geometric assembly, before identifying the frozen
Finsupp formula: SAME a after true degree-three cell inclusion sum. -/
def colevelThreeAssembly (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) :
    (AllThree F c→₀ℤ) →+ integralRelativeHomology 3 (transportedLowerCut F A a) :=
  (adjunctionPairTransport3 F A a).toAddMonoidHom.comp
    ((allDegreeCellSum A.cut 3).toAddMonoidHom.comp
      (actualMixedThreeCellCoordinates F c))

theorem actual_three_core_inclusion_transport (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A) (i : AllThree F c) :
    adjunctionPairTransport3 F A a
      (allDegreeCellSum A.cut 3
        (actualMixedThreeCellCoordinates F c (Finsupp.single i 1)))=
    integralRelativeHomologyMap 3 (allUpperCore3 F A a i) (allUpperCore3_maps F A a i)
      coreFundamentalClass := by
  let _ := indexFintype F c
  have hsum : allDegreeCellSum A.cut 3
      (actualMixedThreeCellCoordinates F c (Finsupp.single i 1))=
      integralRelativeHomologyMap 3
        (ActualColevelCellPairExcision.cellIntoAdjunction A.cut i.val)
        (ActualColevelCellPairExcision.cellIntoAdjunction_maps A.cut i.val)
        (actualLocalThreeCoreClass F c i.val i.property) := by
    change (∑j,integralRelativeHomologyMap 3 _ _
      (actualMixedThreeCellCoordinates F c (Finsupp.single i 1) j))=_
    rw [Finset.sum_eq_single i.val]
    · rw [actualMixedThreeCellCoordinates_single_self,one_smul]
    · intro j _ hji
      rw [actualMixedThreeCellCoordinates_single_other F c i 1 j hji,map_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hsum]
  change integralRelativeHomologyMap 3 _ _
    (integralRelativeHomologyMap 3 _ _ (integralRelativeHomologyMap 3 _ _ coreFundamentalClass))=_
  rw [←LinearMap.comp_apply,←integralRelativeHomologyMap_comp]
  rw [←LinearMap.comp_apply,←integralRelativeHomologyMap_comp]
  rfl

/-- The concrete geometric assembly is EXACTLY the frozen Finsupp linear
combination of actual original upper cores. This does not assume R1. -/
theorem colevelThreeAssembly_eq_basis (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A) :
    colevelThreeAssembly F A a=(colevelThreeBasisMap F A a).toAddMonoidHom := by
  apply Finsupp.addHom_ext'
  intro i
  apply AddMonoidHom.ext_int
  change colevelThreeAssembly F A a (Finsupp.single i 1)=colevelThreeBasisMap F A a (Finsupp.single i 1)
  rw [colevelThreeBasisMap,Finsupp.linearCombination_single,one_smul]
  exact actual_three_core_inclusion_transport F A a i


variable [T2Space P]

/-- True n3 excision is produced internally, not assumed. -/
theorem colevelThreeAssembly_bijective
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (hg : Continuous g) :
    Bijective (colevelThreeAssembly F A a) :=
  (adjunctionPairTransport3_bijective F A a).comp
    ((allDegreeCellSum_bijective A.cut hg 3).comp (actualMixedThreeCellCoordinates_bijective F c))

theorem colevelThreeBasisMap_bijective
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (hg : Continuous g) :
    Bijective (colevelThreeBasisMap F A a) := by
  have hh := colevelThreeAssembly_bijective F A a hg
  rw [colevelThreeAssembly_eq_basis] at hh
  exact hh

#print axioms colevelThreeAssembly_eq_basis
#print axioms colevelThreeBasisMap_bijective
end Poincare4D.ActualColevelThreeBasis
