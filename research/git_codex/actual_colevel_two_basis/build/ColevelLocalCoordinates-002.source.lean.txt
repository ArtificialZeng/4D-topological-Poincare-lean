import ColevelBasisAlgebra

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelTwoBasis
open DifferentialGeometry.Topology
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualAllStrataLocalTwoPair ActualOriginalTwoCoreRelativeRead
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c : ℝ} {N : Set (CappedCylinder (U:Set P))}

def actualLocalCoreClass (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (hj : cellDegree F c j=2) : integralRelativeHomology 2 (cellFace F c j) :=
  integralRelativeHomologyMap 2 (allCellCore2 F c j hj) (allCellCore2_maps F c j hj)
    normalizedSourceClass

/-- Every genuine local two-cell class is primitive, from the TRUE core pair
map and the independently normalized fixed disk class. No basis is input. -/
theorem actualLocalCoreClass_primitive (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (hj : cellDegree F c j=2) :
    Bijective (fun n : ℤ => n • actualLocalCoreClass F c j hj) := by
  have hc := (actual_all_strata_local_two_pair P U g f₀ f₁ u v N F c j).2 hj
  have hh := hc.comp normalizedSourceClass_primitive
  simpa only [Function.comp_def,map_zsmul,actualLocalCoreClass] using hh

def actualMixedCellCoordinates (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    (AllTwo F c→₀ℤ) →+ (∀j : Index F c,integralRelativeHomology 2 (cellFace F c j)) := by
  letI := indexFintype F c
  exact mixedCoordinateMap (fun j : Index F c => cellDegree F c j=2)
    (fun j => integralRelativeHomology 2 (cellFace F c j)) (actualLocalCoreClass F c)

/-- The full original mixed-degree finite family is coordinatized, including
ALL physical-end cells. This is local direct-product algebra; the global
cell-inclusion sum still needs its separately proved actual R1 excision. -/
theorem actualMixedCellCoordinates_bijective (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    Bijective (actualMixedCellCoordinates F c) := by
  let _ := indexFintype F c
  apply mixedCoordinateMap_bijective
  · exact actualLocalCoreClass_primitive F c
  · intro j hj
    exact (actual_all_strata_local_two_pair P U g f₀ f₁ u v N F c j).1 hj

#print axioms actualLocalCoreClass_primitive
#print axioms actualMixedCellCoordinates_bijective
end Poincare4D.ActualColevelTwoBasis
