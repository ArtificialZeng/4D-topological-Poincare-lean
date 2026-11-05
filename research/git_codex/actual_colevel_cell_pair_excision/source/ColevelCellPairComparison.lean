import ColevelFiniteDisjointExcision
import ColevelBaseHomotopy
import AllStrataCellFaceCollarMain
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.OpenExcision
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Topology TopologicalSpace
open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.ActualColevelCellPairExcision
open DifferentialGeometry.Topology

#check integralRelativeHomologyMap_bijective_of_absolute_and_subspace

/-- Actual fixed-subspace deformation produces the original pair base-expansion
isomorphism, with identity ambient map. No homology isomorphism is an input. -/
theorem relativeBaseExpansion_bijective
    {X : Type} [TopologicalSpace X] (A B : Set X) (hAB : A⊆B)
    (H : C(unitInterval×B,B)) (hzero : ∀q,H (0,q)=q)
    (hone : ∀q,(H (1,q)).val∈A)
    (hfix : ∀(t : unitInterval) (q : A),
      H (t,⟨q.val,hAB q.property⟩)=⟨q.val,hAB q.property⟩) (n : ℕ) :
    Function.Bijective (integralRelativeHomologyMap n (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) A B from fun _ h => hAB h)) := by
  let e := baseExpansionHomotopyEquiv A B hAB H hzero hone hfix
  have habs (k : ℕ) : Function.Bijective (integralSingularHomologyMap k (ContinuousMap.id X)) := by
    rw [integralSingularHomologyMap_id]
    exact Function.bijective_id
  have hsub (k : ℕ) : Function.Bijective (integralSingularHomologyMap k
      (singularPairRestriction (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A B from fun _ h => hAB h))) := by
    change Function.Bijective (integralSingularHomologyMap k e.toFun)
    exact (integralSingularHomologyHomotopyEquiv k e).bijective
  exact integralRelativeHomologyMap_bijective_of_absolute_and_subspace
    (ContinuousMap.id X) (fun _ h => hAB h) habs hsub n

#check relativeBaseExpansion_bijective

open DifferentialGeometry.Topology.Morse ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualAllStrataCellFaceCollar
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c : ℝ}
  {N : Set (CappedCylinder (U:Set P))}
  (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (j : Index F c)

def cellCollarSet : Set (cellSpace F c j) := {q | (1:ℝ)/2<cellRadius F c j q}
def cellInterior : Set (cellSpace F c j) := (cellFace F c j)ᶜ

theorem cellFace_subset_collar : cellFace F c j⊆cellCollarSet F c j := by
  intro q hq
  change (1:ℝ)/2<cellRadius F c j q
  rw [(onFace_iff_radius F c j q).mp hq]
  norm_num

theorem isOpen_cellCollarSet : IsOpen (cellCollarSet F c j) :=
  isOpen_lt continuous_const (continuous_cellRadius F c j)

theorem isOpen_cellInterior : IsOpen (cellInterior F c j) := by
  have heq : cellFace F c j={q | cellRadius F c j q=1} := by
    ext q
    exact onFace_iff_radius F c j q
  have hc : IsClosed (cellFace F c j) := by
    rw [heq]
    exact isClosed_eq (continuous_cellRadius F c j) continuous_const
  exact hc.isOpen_compl

theorem cellCollar_union_interior : cellCollarSet F c j∪cellInterior F c j=univ := by
  apply Set.eq_univ_of_forall
  intro q
  by_cases hq : q∈cellFace F c j
  · exact Or.inl (cellFace_subset_collar F c j hq)
  · exact Or.inr hq

/-- Root's proved all-strata local collar supplies the deformation; only its
actual pair-map consequences are constructed here. Empty collars remain valid. -/
theorem cellFace_to_collar_bijective (n : ℕ) :
    Function.Bijective (integralRelativeHomologyMap n (ContinuousMap.id (cellSpace F c j))
      (show MapsTo (ContinuousMap.id (cellSpace F c j)) (cellFace F c j) (cellCollarSet F c j)
        from fun _ h => cellFace_subset_collar F c j h)) := by
  obtain ⟨hopen,hface,H,hzero,hone,hfix,hformula,hradius⟩ :=
    actual_all_strata_cell_face_collar P U g f₀ f₁ u v c N F j
  exact relativeBaseExpansion_bijective (cellFace F c j) (cellCollarSet F c j)
    (cellFace_subset_collar F c j) H hzero hone
    (fun t q => hfix t ⟨q.val,cellFace_subset_collar F c j q.property⟩ q.property) n

/-- Real open-excision of the negative face, induced by the literal original
interior inclusion into the SAME entire cell and SAME collar base. -/
theorem cellInterior_excision_bijective (n : ℕ) :
    Function.Bijective (integralRelativeHomologyMap n
      (singularSubspaceInclusion (cellInterior F c j))
      (subspaceIntersection_mapsTo (cellCollarSet F c j) (cellInterior F c j))) := by
  let e := integralRelativeOpenExcisionIso n (cellCollarSet F c j) (cellInterior F c j)
    (isOpen_cellCollarSet F c j) (isOpen_cellInterior F c j) (cellCollar_union_interior F c j)
  change Function.Bijective e.hom
  exact (ConcreteCategory.isIso_iff_bijective e.hom).mp (by infer_instance)

#print axioms relativeBaseExpansion_bijective
#print axioms cellFace_to_collar_bijective
#print axioms cellInterior_excision_bijective
end Poincare4D.ActualColevelCellPairExcision
