import WhiteheadBoundaryCollar

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Topology
open ActualSignedRamifiedDesignBridge (Parameters)

variable {d : C(Disk, Parameters)} (c : BoundaryBicollar d)

def edgeComponent (b : Bool) : Set outerBoundary := pathComponentIn (outerCut d) (outerMark c b)

theorem edgeComponent_isOpen (b : Bool) : IsOpen (edgeComponent c b) := by
  let := outer_locallyPathConnected
  exact (outerCut_isOpen (d := d)).pathComponentIn _

theorem edgeComponent_isPathConnected (b : Bool) : IsPathConnected (edgeComponent c b) :=
  isPathConnected_pathComponentIn (outerMark_mem c b)

theorem edgeComponent_cover : edgeComponent c false ∪ edgeComponent c true = outerCut d := by
  let := outer_pathConnected
  let := outer_locallyPathConnected
  let U := outerCut d
  let V := edgeBand c
  let K := edgeComponent c false ∪ edgeComponent c true
  have hKU : K ⊆ U := union_subset pathComponentIn_subset pathComponentIn_subset
  have hW : U ∩ V ⊆ K := by
    intro x hx
    obtain ⟨b,hb⟩ := mem_iUnion.mp (edgeSide_cover c ▸ hx)
    cases b
    · exact Or.inl (edgeSide_joined c false hb)
    · exact Or.inr (edgeSide_joined c true hb)
  have he : (K ∪ V)ᶜ = ⋃ x : {x : U // x.val ∉ K}, pathComponentIn U x.val.val := by
    ext y
    constructor
    · intro hy
      have hyU : y ∈ U := by
        have h : y ∈ U ∪ V := by rw [outerCut_cover c]; trivial
        exact h.resolve_right (fun hv => hy (Or.inr hv))
      exact mem_iUnion.mpr ⟨⟨⟨y,hyU⟩,fun hk => hy (Or.inl hk)⟩,mem_pathComponentIn_self hyU⟩
    · intro hy
      obtain ⟨x,hxy⟩ := mem_iUnion.mp hy
      have back : y ∈ K → x.val.val ∈ K := by
        rintro (h₀ | h₁)
        · exact Or.inl ((show JoinedIn U (outerMark c false) y from h₀).trans hxy.symm)
        · exact Or.inr ((show JoinedIn U (outerMark c true) y from h₁).trans hxy.symm)
      rintro (hyK | hyV)
      · exact x.property (back hyK)
      · exact x.property (back (hW ⟨hxy.target_mem,hyV⟩))
  have hop : IsOpen (K ∪ V) :=
    ((edgeComponent_isOpen c false).union (edgeComponent_isOpen c true)).union (edgeBand_isOpen c)
  have hcl : IsClosed (K ∪ V) := isOpen_compl_iff.mp
    (he ▸ isOpen_iUnion (fun x => (outerCut_isOpen (d := d)).pathComponentIn x.val.val))
  have hall : K ∪ V = univ := (show IsClopen (K ∪ V) from ⟨hcl,hop⟩).eq_univ
    ⟨outerMark c false,Or.inl (Or.inl (mem_pathComponentIn_self (outerMark_mem c false)))⟩
  refine Subset.antisymm hKU fun x hx => ?_
  have h : x ∈ K ∪ V := by rw [hall]; trivial
  exact h.elim id (fun hv => hW ⟨hx,hv⟩)

theorem outerCut_pathConnected_iff :
    IsPathConnected (outerCut d) ↔ JoinedIn (outerCut d) (outerMark c false) (outerMark c true) := by
  constructor
  · intro h
    exact h.joinedIn _ (outerMark_mem c false) _ (outerMark_mem c true)
  · intro h
    have he : edgeComponent c true = edgeComponent c false := pathComponentIn_congr h
    rw [← edgeComponent_cover c,he,union_self]
    exact edgeComponent_isPathConnected c false

theorem edgeComponents_disjoint_of_not_joined
    (h : ¬ JoinedIn (outerCut d) (outerMark c false) (outerMark c true)) :
    Disjoint (edgeComponent c false) (edgeComponent c true) := by
  exact disjoint_left.mpr fun _ h₀ h₁ => h (h₀.trans h₁.symm)

def literalCutHomeomorph : outerCut d ≃ₜ (outerBoundary \ range d : Set Parameters) where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The cut has one component if the two actual collar sides join, and
otherwise exactly the two disjoint nonempty path components shown here. -/
theorem outerCut_dichotomy :
    IsPathConnected (outerBoundary \ range d) ∨
      (Disjoint (edgeComponent c false) (edgeComponent c true) ∧
        IsOpen (edgeComponent c false) ∧ IsOpen (edgeComponent c true) ∧
        IsPathConnected (edgeComponent c false) ∧ IsPathConnected (edgeComponent c true) ∧
        edgeComponent c false ∪ edgeComponent c true = outerCut d) := by
  by_cases h : JoinedIn (outerCut d) (outerMark c false) (outerMark c true)
  · left
    let := isPathConnected_iff_pathConnectedSpace.mp ((outerCut_pathConnected_iff c).2 h)
    exact isPathConnected_iff_pathConnectedSpace.mpr (literalCutHomeomorph (d := d)).pathConnectedSpace
  · exact Or.inr ⟨edgeComponents_disjoint_of_not_joined c h,edgeComponent_isOpen c false,
      edgeComponent_isOpen c true,edgeComponent_isPathConnected c false,
      edgeComponent_isPathConnected c true,edgeComponent_cover c⟩

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
