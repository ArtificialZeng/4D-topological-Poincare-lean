import ColevelThreeLocalPair

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelThreeBasis
open DifferentialGeometry.Topology
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualAllStrataLocalTwoPair ActualOriginalHandleBoundary
open ActualColevelTwoBasis
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c : ℝ} {N : Set (CappedCylinder (U:Set P))}

def actualLocalThreeCoreClass (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (hj : cellDegree F c j=3) :
    integralRelativeHomology 3 (ActualColevelCellPairExcision.cellFace F c j) :=
  integralRelativeHomologyMap 3 (allCellCore3 F c j hj) (allCellCore3_maps F c j hj)
    coreFundamentalClass

/-- The already constructed true source generator and the actual local core
pair map give primitivity. No new source class is chosen or proved anew. -/
theorem actualLocalThreeCoreClass_primitive (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (hj : cellDegree F c j=3) :
    Bijective (fun n : ℤ => n • actualLocalThreeCoreClass F c j hj) := by
  have hh := (allCellCore3_relative_bijective F c j hj).comp coreFundamentalClass_primitive
  simpa only [Function.comp_def,map_zsmul,actualLocalThreeCoreClass] using hh

def actualMixedThreeCellCoordinates (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    (AllThree F c→₀ℤ) →+
      (∀j : Index F c,integralRelativeHomology 3 (ActualColevelCellPairExcision.cellFace F c j)) := by
  letI := indexFintype F c
  exact mixedCoordinateMap (fun j : Index F c => cellDegree F c j=3)
    (fun j => integralRelativeHomology 3 (ActualColevelCellPairExcision.cellFace F c j))
    (actualLocalThreeCoreClass F c)

theorem actualMixedThreeCellCoordinates_bijective (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    Bijective (actualMixedThreeCellCoordinates F c) := by
  let _ := indexFintype F c
  apply mixedCoordinateMap_bijective
  · exact actualLocalThreeCoreClass_primitive F c
  · intro j hj
    exact allCell_off_three_subsingleton F c j hj

theorem actualMixedThreeCellCoordinates_single_self (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (i : AllThree F c) (n : ℤ) :
    actualMixedThreeCellCoordinates F c (Finsupp.single i n) i.val=
      n • actualLocalThreeCoreClass F c i.val i.property := by
  let _ := indexFintype F c
  simpa only [actualMixedThreeCellCoordinates,int_smul_eq_zsmul] using
    mixedCoordinateMap_single (fun j : Index F c => cellDegree F c j=3)
      (fun j => integralRelativeHomology 3 (ActualColevelCellPairExcision.cellFace F c j))
      (actualLocalThreeCoreClass F c) i n

theorem actualMixedThreeCellCoordinates_single_other (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (i : AllThree F c) (n : ℤ) (j : Index F c) (hj : j≠i.val) :
    actualMixedThreeCellCoordinates F c (Finsupp.single i n) j=0 := by
  let _ := indexFintype F c
  by_cases h:cellDegree F c j=3
  · have hi : (⟨j,h⟩ : AllThree F c)≠i := fun he => hj (congrArg Subtype.val he)
    simp [actualMixedThreeCellCoordinates,mixedCoordinateMap,h,Finsupp.single_eq_of_ne hi]
  · simp [actualMixedThreeCellCoordinates,mixedCoordinateMap,h]

#print axioms actualLocalThreeCoreClass_primitive
#print axioms actualMixedThreeCellCoordinates_bijective
end Poincare4D.ActualColevelThreeBasis
