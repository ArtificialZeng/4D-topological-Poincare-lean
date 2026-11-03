import SelectedCellPhysical

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalSelectedCellCollapse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

theorem cellMap_discarded_iff (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (q : T.cells) :
    T.allCellMap q∈discardedPhysical T p ↔ onFace F c q.1 q.2 ∨ q.1≠.inl p := by
  constructor
  · rintro (hl | ho)
    · exact Or.inl ((T.cellMap_lower_iff q.1 q.2).mp hl)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp ho
      obtain ⟨r,hr⟩ := hj
      have hsig : (⟨j.val,r⟩ : T.cells)=q := T.allCellMap_injective hr
      have hi : j.val=q.1 := congrArg Sigma.fst hsig
      exact Or.inr (fun h=>j.property (hi.trans h))
  · rintro (hf | hj)
    · exact Or.inl ((T.cellMap_lower_iff q.1 q.2).mpr hf)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨q.1,hj⟩,⟨q.2,rfl⟩⟩)

/-- An actual original attaching face is the SAME quotient lower point,
proved using the already established exact union homeomorphism formulas. -/
theorem cellFace_is_lower [T2Space P] (T : CutFamily F c ε) (hg : Continuous g)
    (q : T.cells) (hf : onFace F c q.1 q.2) : T.cellCopy q∈range T.lowerCopy := by
  let x : T.lowerSet := ⟨T.allCellMap q,(T.cellMap_lower_iff q.1 q.2).mpr hf⟩
  refine ⟨x,?_⟩
  apply (T.unionHomeomorph hg).injective
  apply Subtype.ext
  rw [T.unionHomeomorph_lower,T.unionHomeomorph_cell]

/-- Exact lower+other-cell trace through the SAME original union realization.
No setwise or pointwise preservation is supplied as a new success input. -/
theorem unionHomeomorph_discarded_iff [T2Space P] (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hg : Continuous g) (z : T.adjunction) :
    (T.unionHomeomorph hg z).val∈discardedPhysical T p ↔ z∈discardedStrata T p := by
  obtain ⟨rep,rfl⟩ := Quot.exists_rep z
  rcases rep with q | x
  · change (T.unionHomeomorph hg (T.cellCopy q)).val∈discardedPhysical T p ↔ _
    rw [T.unionHomeomorph_cell]
    constructor
    · intro hz
      rcases (cellMap_discarded_iff T p q).mp hz with hf | hj
      · exact Or.inl (cellFace_is_lower T hg q hf)
      · exact Or.inr ⟨q.1,hj,q.2,rfl⟩
    · rintro (⟨x,hx⟩ | ⟨j,hj,r,hr⟩)
      · have hv := congrArg (fun y=>(T.unionHomeomorph hg y).val) hx
        have hv' : x.val=T.allCellMap q := (T.unionHomeomorph_lower hg x).symm.trans
          (hv.trans (T.unionHomeomorph_cell hg q))
        exact Or.inl (hv' ▸ x.property)
      · have hv := congrArg (fun y=>(T.unionHomeomorph hg y).val) hr
        have hv' : T.cellMap j r=T.allCellMap q :=
          (T.unionHomeomorph_cell hg ⟨j,r⟩).symm.trans (hv.trans (T.unionHomeomorph_cell hg q))
        have hm : T.cellMap j r∈unselectedPhysical T p :=
          mem_iUnion.mpr ⟨⟨j,hj⟩,⟨r,rfl⟩⟩
        exact Or.inr (hv' ▸ hm)
  · constructor
    · intro _
      exact Or.inl ⟨x,rfl⟩
    · intro _
      change (T.unionHomeomorph hg (T.lowerCopy x)).val∈discardedPhysical T p
      rw [T.unionHomeomorph_lower]
      exact Or.inl x.property

end Poincare4D.ActualOriginalSelectedCellCollapse
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.unionHomeomorph_discarded_iff
