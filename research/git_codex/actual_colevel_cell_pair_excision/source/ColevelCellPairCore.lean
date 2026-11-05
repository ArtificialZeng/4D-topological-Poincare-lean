import ColevelComponentPairMaps
import ColevelLowerCollarMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelCellPairExcision
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualColevelLowerCollar
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

/-- Actual ALL-strata finite cell inclusion-sum excision theorem. The global
and local collars, open components, pair comparisons and exact sum diagram are
all produced on the SAME adjunction; no success premise is added to frozen R1. -/
theorem colevelCellSumTarget_holds : colevelCellSumTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v c ε N F T hg
  classical
  let := indexFintype F c
  let S : Set T.adjunction := lowerNeighborhood T
  obtain ⟨_,hOpen,hLS,hpull,H,hzero,hfix,hone,_⟩ :=
    actual_colevel_lower_collar P U g f₀ f₁ u v c ε N F T
  have hp : ∀j : Index F c,∀q : cellSpace F c j,
      cellIntoAdjunction T j q∈S ↔ q∈cellCollarSet F c j := by
    intro j q
    exact hpull j q
  have hfixed : ∀(t : unitInterval) (q : range T.lowerCopy),
      H (t,⟨q.val,hLS q.property⟩)=⟨q.val,hLS q.property⟩ := by
    intro t q
    obtain ⟨x,hx⟩ := q.property
    have hq : (⟨q.val,hLS q.property⟩ : S)=lowerNeighborhoodPoint T x := Subtype.ext hx.symm
    rw [hq]
    exact hfix t x
  have hglobal := relativeBaseExpansion_bijective (range T.lowerCopy) S hLS H hzero hone hfixed 2
  have hcover : (⋃j,openCellImage T j)∪S=univ := by
    apply Set.eq_univ_of_forall
    intro z
    have hz : z∈range T.lowerCopy∪(⋃j,openCellImage T j) := by
      rw [lower_union_openCellImages T]
      exact Set.mem_univ z
    rcases hz with hz|hz
    · exact Or.inr (hLS hz)
    · exact Or.inl hz
  let tr : (∀j : Index F c,integralRelativeHomology 2 (cellFace F c j)) →
      (∀j : Index F c,integralRelativeHomology 2 {y : openCellImage T j | y.val∈S}) :=
    fun x j => cellLocalTransfer T hg S hp 2 j (x j)
  have htr : Function.Bijective tr := by
    constructor
    · intro x y h
      funext j
      apply (cellLocalTransfer_bijective T hg S hp 2 j).1
      exact congrFun h j
    · intro y
      choose x hx using fun j : Index F c => (cellLocalTransfer_bijective T hg S hp 2 j).2 (y j)
      exact ⟨x,funext hx⟩
  have hsum := finiteDisjointPairSum_bijective (openCellImage T) S
    (isOpen_openCellImage T) (openCellImage_pairwise_disjoint T) hOpen hcover 2
  have hright : Function.Bijective (fun x => finiteDisjointPairSum (openCellImage T) S 2 (tr x)) :=
    hsum.comp htr
  have hsquare (x : ∀j : Index F c,integralRelativeHomology 2 (cellFace F c j)) :
      finiteDisjointPairSum (openCellImage T) S 2 (tr x)=
        integralRelativeHomologyMap 2 (ContinuousMap.id T.adjunction)
          (show MapsTo (ContinuousMap.id T.adjunction) (range T.lowerCopy) S from fun _ h => hLS h)
          (colevelCellSum T x) := by
    rw [colevelCellSum_baseExpansion_value T S hLS (cellCollarIntoBase_maps T S hp) x]
    change (∑j,integralRelativeHomologyMap 2 (disjointPairInclusion (openCellImage T) j)
        (disjointPairInclusion_maps (openCellImage T) S j) (cellLocalTransfer T hg S hp 2 j (x j)))=_
    apply Finset.sum_congr rfl
    intro j _
    exact cellLocalTransfer_square T hg S hp 2 j (x j)
  constructor
  · intro x y hxy
    apply hright.1
    change finiteDisjointPairSum (openCellImage T) S 2 (tr x)=
      finiteDisjointPairSum (openCellImage T) S 2 (tr y)
    rw [hsquare x,hsquare y,hxy]
  · intro y
    obtain ⟨x,hx⟩ := hright.2
      (integralRelativeHomologyMap 2 (ContinuousMap.id T.adjunction)
        (show MapsTo (ContinuousMap.id T.adjunction) (range T.lowerCopy) S from fun _ h => hLS h) y)
    refine ⟨x,hglobal.1 ?_⟩
    exact (hsquare x).symm.trans hx

#print axioms colevelCellSumTarget_holds
end Poincare4D.ActualColevelCellPairExcision
