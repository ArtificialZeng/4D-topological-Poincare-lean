import ColevelThreeBasisTarget
import ColevelCellPairMain
import ColevelLowerCollarMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelThreeBasis
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualColevelCellPairExcision ActualColevelLowerCollar
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- General-degree literal original cell inclusion sum. This generalizes the
frozen n2 definition by the same actual maps; no isomorphism is selected. -/
def allDegreeCellSum (T : CutFamily F c ε) (n : ℕ) :
    (∀j : Index F c,integralRelativeHomology n (cellFace F c j)) →ₗ[ℤ]
      integralRelativeHomology n (range T.lowerCopy) := by
  letI := indexFintype F c
  let f : (∀j : Index F c,integralRelativeHomology n (cellFace F c j)) →+
      integralRelativeHomology n (range T.lowerCopy) := {
    toFun := fun x => ∑j,integralRelativeHomologyMap n
      (cellIntoAdjunction T j) (cellIntoAdjunction_maps T j) (x j)
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [Pi.add_apply,map_add,Finset.sum_add_distrib] }
  exact { f with map_smul' := fun k x => map_intCast_smul f ℤ ℤ k x }

theorem allDegreeCellSum_baseExpansion_value (T : CutFamily F c ε) (S : Set T.adjunction)
    (hLS : range T.lowerCopy⊆S)
    (hCS : ∀j : Index F c,MapsTo (cellIntoAdjunction T j) (cellCollarSet F c j) S) (n : ℕ)
    (x : ∀j : Index F c,integralRelativeHomology n (cellFace F c j)) :
    letI := indexFintype F c
    integralRelativeHomologyMap n (ContinuousMap.id T.adjunction)
      (show MapsTo (ContinuousMap.id T.adjunction) (range T.lowerCopy) S from fun _ h => hLS h)
      (allDegreeCellSum T n x)=
      ∑j,integralRelativeHomologyMap n (cellIntoAdjunction T j) (hCS j)
        (integralRelativeHomologyMap n (ContinuousMap.id (cellSpace F c j))
          (show MapsTo (ContinuousMap.id (cellSpace F c j))
            (cellFace F c j) (cellCollarSet F c j) from fun _ h => cellFace_subset_collar F c j h)
          (x j)) := by
  let := indexFintype F c
  change integralRelativeHomologyMap n (ContinuousMap.id T.adjunction) _
      (∑j,integralRelativeHomologyMap n (cellIntoAdjunction T j) (cellIntoAdjunction_maps T j) (x j))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let hf := cellIntoAdjunction_maps T j
  let hb : MapsTo (ContinuousMap.id (cellSpace F c j))
      (cellFace F c j) (cellCollarSet F c j) := fun _ h => cellFace_subset_collar F c j h
  let hglobal : MapsTo (ContinuousMap.id T.adjunction) (range T.lowerCopy) S := fun _ h => hLS h
  have hl := integralRelativeHomologyMap_comp n (cellIntoAdjunction T j)
    (ContinuousMap.id T.adjunction) hf hglobal
  have hr := integralRelativeHomologyMap_comp n (ContinuousMap.id (cellSpace F c j))
    (cellIntoAdjunction T j) hb (hCS j)
  calc
    integralRelativeHomologyMap n (ContinuousMap.id T.adjunction) hglobal
        (integralRelativeHomologyMap n (cellIntoAdjunction T j) hf (x j))=
      integralRelativeHomologyMap n ((ContinuousMap.id T.adjunction).comp (cellIntoAdjunction T j))
        (hglobal.comp hf) (x j) := (LinearMap.congr_fun hl (x j)).symm
    _=integralRelativeHomologyMap n ((cellIntoAdjunction T j).comp
        (ContinuousMap.id (cellSpace F c j))) ((hCS j).comp hb) (x j) := rfl
    _=integralRelativeHomologyMap n (cellIntoAdjunction T j) (hCS j)
        (integralRelativeHomologyMap n (ContinuousMap.id (cellSpace F c j)) hb (x j)) :=
      LinearMap.congr_fun hr (x j)


variable [T2Space P]

/-- Genuine same-adjunction finite excision in every degree. Root's already
proved local/global collars and R1's genuine generic component/excision maps
supply all geometry internally; no n3 success is an assumption. -/
theorem allDegreeCellSum_bijective (T : CutFamily F c ε) (hg : Continuous g) (n : ℕ) :
    Bijective (allDegreeCellSum T n) := by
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
  have hglobal := relativeBaseExpansion_bijective (range T.lowerCopy) S hLS H hzero hone hfixed n
  have hcover : (⋃j,openCellImage T j)∪S=univ := by
    apply Set.eq_univ_of_forall
    intro z
    have hz : z∈range T.lowerCopy∪(⋃j,openCellImage T j) := by
      rw [lower_union_openCellImages T]
      exact Set.mem_univ z
    rcases hz with hz|hz
    · exact Or.inr (hLS hz)
    · exact Or.inl hz
  let tr : (∀j : Index F c,integralRelativeHomology n (cellFace F c j)) →
      (∀j : Index F c,integralRelativeHomology n {y : openCellImage T j | y.val∈S}) :=
    fun x j => cellLocalTransfer T hg S hp n j (x j)
  have htr : Function.Bijective tr := by
    constructor
    · intro x y h
      funext j
      apply (cellLocalTransfer_bijective T hg S hp n j).1
      exact congrFun h j
    · intro y
      choose x hx using fun j : Index F c => (cellLocalTransfer_bijective T hg S hp n j).2 (y j)
      exact ⟨x,funext hx⟩
  have hsum := finiteDisjointPairSum_bijective (openCellImage T) S
    (isOpen_openCellImage T) (openCellImage_pairwise_disjoint T) hOpen hcover n
  have hright : Function.Bijective (fun x => finiteDisjointPairSum (openCellImage T) S n (tr x)) :=
    hsum.comp htr
  have hsquare (x : ∀j : Index F c,integralRelativeHomology n (cellFace F c j)) :
      finiteDisjointPairSum (openCellImage T) S n (tr x)=
        integralRelativeHomologyMap n (ContinuousMap.id T.adjunction)
          (show MapsTo (ContinuousMap.id T.adjunction) (range T.lowerCopy) S from fun _ h => hLS h)
          (allDegreeCellSum T n x) := by
    rw [allDegreeCellSum_baseExpansion_value T S hLS (cellCollarIntoBase_maps T S hp) n x]
    change (∑j,integralRelativeHomologyMap n (disjointPairInclusion (openCellImage T) j)
        (disjointPairInclusion_maps (openCellImage T) S j) (cellLocalTransfer T hg S hp n j (x j)))=_
    apply Finset.sum_congr rfl
    intro j _
    exact cellLocalTransfer_square T hg S hp n j (x j)
  constructor
  · intro x y hxy
    apply hright.1
    change finiteDisjointPairSum (openCellImage T) S n (tr x)=
      finiteDisjointPairSum (openCellImage T) S n (tr y)
    rw [hsquare x,hsquare y,hxy]
  · intro y
    obtain ⟨x,hx⟩ := hright.2
      (integralRelativeHomologyMap n (ContinuousMap.id T.adjunction)
        (show MapsTo (ContinuousMap.id T.adjunction) (range T.lowerCopy) S from fun _ h => hLS h) y)
    refine ⟨x,hglobal.1 ?_⟩
    exact (hsquare x).symm.trans hx


#print axioms allDegreeCellSum_baseExpansion_value
#print axioms allDegreeCellSum_bijective
end Poincare4D.ActualColevelThreeBasis
