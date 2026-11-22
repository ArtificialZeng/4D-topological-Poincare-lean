import H2KSlabGeometry

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism

private def unionFunc {A : Type} (S T : Set A) : S ⊕ T → A :=
  Sum.elim Subtype.val Subtype.val

def unionHomeo {A : Type} [TopologicalSpace A] [T2Space A] {S T : Set A}
    (hS : IsCompact S) (hT : IsCompact T) (hd : Disjoint S T) : S ⊕ T ≃ₜ (S ∪ T : Set A) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let F := unionFunc S T
  have hc : Continuous F := continuous_subtype_val.sumElim continuous_subtype_val
  have hi : Injective F := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext h)
      | inr y =>
        change x.val = y.val at h
        exact False.elim (disjoint_left.1 hd (h ▸ x.property) y.property)
    | inr x =>
      cases y with
      | inl y =>
        change x.val = y.val at h
        exact False.elim (disjoint_left.1 hd (h ▸ y.property) x.property)
      | inr y => exact congrArg Sum.inr (Subtype.ext h)
  have he : range F = S ∪ T := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      cases x with
      | inl x => exact Or.inl x.property
      | inr x => exact Or.inr x.property
    · rintro (ha | ha)
      · exact ⟨Sum.inl ⟨a,ha⟩,rfl⟩
      · exact ⟨Sum.inr ⟨a,ha⟩,rfl⟩
  exact (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr he)

@[simp] theorem unionHomeo_inl_val {A : Type} [TopologicalSpace A] [T2Space A] {S T : Set A}
    (hS : IsCompact S) (hT : IsCompact T) (hd : Disjoint S T) (x : S) :
    (unionHomeo hS hT hd (Sum.inl x)).val = x.val := rfl

@[simp] theorem unionHomeo_inr_val {A : Type} [TopologicalSpace A] [T2Space A] {S T : Set A}
    (hS : IsCompact S) (hT : IsCompact T) (hd : Disjoint S T) (x : T) :
    (unionHomeo hS hT hd (Sum.inr x)).val = x.val := rfl

variable {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P}

private theorem edge_in (A : RelTriad U) : A.edge ⊆ A.carrier := by
  rw [A.edge_eq]
  exact inter_subset_left.trans A.side_in

private theorem edge_compact (A : RelTriad U) : IsCompact A.edge := by
  rw [A.edge_eq]
  exact A.side_compact.inter_right A.lower_compact.isClosed

variable (A B : RelTriad U) (h : Disjoint A.carrier B.carrier)

def sumSide : (A.side ∪ B.side : Set (W U)) ≃ₜ (A.edge ∪ B.edge : Set (W U)) × unitInterval :=
  (unionHomeo A.side_compact B.side_compact (h.mono A.side_in B.side_in)).symm.trans
    ((A.side_chart.sumCongr B.side_chart).trans
      (Homeomorph.sumProdDistrib.symm.trans
        ((unionHomeo (edge_compact A) (edge_compact B) (h.mono (edge_in A) (edge_in B))).prodCongr
          (Homeomorph.refl unitInterval))))

private theorem sumSide_read_inl (x : A.side) :
    ((sumSide A B h) (unionHomeo A.side_compact B.side_compact (h.mono A.side_in B.side_in) (Sum.inl x))).2 =
      (A.side_chart x).2 := by
  unfold sumSide
  simp only [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

private theorem sumSide_read_inr (x : B.side) :
    ((sumSide A B h) (unionHomeo A.side_compact B.side_compact (h.mono A.side_in B.side_in) (Sum.inr x))).2 =
      (B.side_chart x).2 := by
  unfold sumSide
  simp only [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

/-- Disjoint components retain their own product heights and endpoint
marks. The union is on the same ambient subtype. -/
def disjointTriadUnion : RelTriad U where
  carrier := A.carrier ∪ B.carrier
  lower := A.lower ∪ B.lower
  upper := A.upper ∪ B.upper
  side := A.side ∪ B.side
  edge := A.edge ∪ B.edge
  boundary := A.boundary ∪ B.boundary
  compact := A.compact.union B.compact
  lower_compact := A.lower_compact.union B.lower_compact
  upper_compact := A.upper_compact.union B.upper_compact
  side_compact := A.side_compact.union B.side_compact
  lower_in := union_subset (A.lower_in.trans subset_union_left) (B.lower_in.trans subset_union_right)
  upper_in := union_subset (A.upper_in.trans subset_union_left) (B.upper_in.trans subset_union_right)
  side_in := union_subset (A.side_in.trans subset_union_left) (B.side_in.trans subset_union_right)
  boundary_eq := by rw [A.boundary_eq,B.boundary_eq]; ac_rfl
  edge_eq := by
    ext x
    rw [A.edge_eq,B.edge_eq]
    constructor
    · rintro (⟨hs,hl⟩ | ⟨hs,hl⟩)
      · exact ⟨Or.inl hs,Or.inl hl⟩
      · exact ⟨Or.inr hs,Or.inr hl⟩
    · rintro ⟨hs,hl⟩
      rcases hs with hs | hs <;> rcases hl with hl | hl
      · exact Or.inl ⟨hs,hl⟩
      · exact (disjoint_left.1 h (A.side_in hs) (B.lower_in hl)).elim
      · exact (disjoint_left.1 h (A.lower_in hl) (B.side_in hs)).elim
      · exact Or.inr ⟨hs,hl⟩
  side_chart := sumSide A B h
  side_lower := by
    intro x
    obtain ⟨z,rfl⟩ := (unionHomeo A.side_compact B.side_compact (h.mono A.side_in B.side_in)).surjective x
    cases z with
    | inl y =>
      rw [sumSide_read_inl,unionHomeo_inl_val,mem_union]
      exact or_iff_left (fun hx => disjoint_left.1 h (A.side_in y.property) (B.lower_in hx)) |>.trans (A.side_lower y)
    | inr y =>
      rw [sumSide_read_inr,unionHomeo_inr_val,mem_union]
      exact or_iff_right (fun hx => disjoint_left.1 h (A.lower_in hx) (B.side_in y.property)) |>.trans (B.side_lower y)
  side_upper := by
    intro x
    obtain ⟨z,rfl⟩ := (unionHomeo A.side_compact B.side_compact (h.mono A.side_in B.side_in)).surjective x
    cases z with
    | inl y =>
      rw [sumSide_read_inl,unionHomeo_inl_val,mem_union]
      exact or_iff_left (fun hx => disjoint_left.1 h (A.side_in y.property) (B.upper_in hx)) |>.trans (A.side_upper y)
    | inr y =>
      rw [sumSide_read_inr,unionHomeo_inr_val,mem_union]
      exact or_iff_right (fun hx => disjoint_left.1 h (A.upper_in hx) (B.side_in y.property)) |>.trans (B.side_upper y)

end Poincare4D.H2K
