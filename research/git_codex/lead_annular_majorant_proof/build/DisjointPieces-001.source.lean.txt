import CountableNullOpen
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology Metric
open Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
variable {X Y ι : Type} [MetricSpace X] [MetricSpace Y]

theorem imageRestriction_surj (q : X → Y) (A : Set X) : Function.Surjective (imageRestriction q A) := by
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem disjoint_images (q : X → Y) (T : ι → Set X)
    (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hsat : ∀ i, q ⁻¹' (q '' T i) = T i) : Pairwise (fun i j => Disjoint (q '' T i) (q '' T j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro y ⟨x,hx,rfl⟩ hy
  have hxj : x ∈ T j := (Set.ext_iff.1 (hsat j) x).1 hy
  exact Set.disjoint_left.1 (hd hij) hx hxj

theorem locallyFinite_images (q : X → Y) (hcl : IsClosedMap q)
    (T : ι → Set X) (hc : ∀ i, IsClosed (T i)) (lf : LocallyFinite T)
    (hd : Pairwise (fun i j => Disjoint (q '' T i) (q '' T j))) : LocallyFinite (fun i => q '' T i) := by
  intro y
  let J := {i | y ∉ q '' T i}
  have hclosed : IsClosed (⋃ i : ↥J, q '' T i.1) := by
    rw [← image_iUnion]
    exact hcl _ ((lf.comp_injective Subtype.val_injective).isClosed_iUnion (fun i => hc i.1))
  let O := (⋃ i : ↥J, q '' T i.1)ᶜ
  have hyO : y ∈ O := by
    intro hy
    obtain ⟨i,hi⟩ := mem_iUnion.1 hy
    exact i.2 hi
  have hfinite : {i | y ∈ q '' T i}.Finite := Set.Subsingleton.finite (by
    intro i hi j hj
    by_contra hij
    exact Set.disjoint_left.1 (hd hij) hi hj)
  refine ⟨O,hclosed.isOpen_compl.mem_nhds hyO,hfinite.subset ?_⟩
  rintro i ⟨z,hz,hzo⟩
  by_contra hi
  exact hzo (mem_iUnion.2 ⟨⟨i,hi⟩,hz⟩)

theorem paste_compact_pieces (q : X → Y) (hp : IsProperMap q) (hs : Function.Surjective q)
    (T : ι → Set X) (hc : ∀ i, IsCompact (T i)) (lf : LocallyFinite T)
    (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (sat : ∀ i, q ⁻¹' (q '' T i) = T i)
    (inj : Set.InjOn q (⋃ i, interior (T i))ᶜ)
    (approx : ∀ i ε, 0 < ε → ∃ e : ↥(T i) ≃ₜ ↥(q '' T i),
      (∀ x : ↥(T i), dist (q x) (e x : Y) < ε) ∧
      ∀ x : ↥(T i), (x : X) ∈ frontier (T i) → (e x : Y) = q x) :
    MajorantNearHomeomorphismRel q (⋃ i, interior (T i))ᶜ := by
  intro η hη hηp
  classical
  let C := (⋃ i, interior (T i))ᶜ
  have hC : IsClosed C := (isOpen_iUnion fun i => isOpen_interior).isClosed_compl
  have hfront : ∀ i x, x ∈ C → x ∈ T i → x ∈ frontier (T i) := by
    intro i x hx hxT
    rw [(hc i).isClosed.frontier_eq]
    exact ⟨hxT,fun hi => hx (mem_iUnion.2 ⟨i,hi⟩)⟩
  have hex : ∀ i, ∃ e : ↥(T i) ≃ₜ ↥(q '' T i),
      (∀ x : ↥(T i), dist (q x) (e x : Y) < η x) ∧
      ∀ x : ↥(T i), (x : X) ∈ frontier (T i) → (e x : Y) = q x := by
    intro i
    letI : CompactSpace ↥(T i) := isCompact_iff_compactSpace.1 (hc i)
    cases isEmpty_or_nonempty ↥(T i) with
    | inl hi =>
      letI := hi
      obtain ⟨e,_,he⟩ := approx i 1 (by norm_num)
      exact ⟨e,fun x => isEmptyElim x,he⟩
    | inr hi =>
      letI := hi
      obtain ⟨x,_,hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set ↥(T i)).Nonempty) (hη.comp (continuous_subtype_val : Continuous (Subtype.val : ↥(T i) → X))).continuousOn
      obtain ⟨e,he,hfix⟩ := approx i (η x) (hηp x)
      exact ⟨e,fun z => (he z).trans_le (hmin (mem_univ z)),hfix⟩
  choose e he hfix using hex
  have hci : Function.Injective (imageRestriction q C) := by
    intro x y hxy
    exact Subtype.ext (inj x.2 y.2 (congrArg Subtype.val hxy))
  let e0 : ↥C ≃ₜ ↥(q '' C) :=
    (Equiv.ofBijective (imageRestriction q C) ⟨hci,imageRestriction_surj q C⟩).toHomeomorphOfContinuousClosed
      ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
      ((hp.isClosedMap.domRestrict hC).subtype_mk _)
  let R : Option ι → Set X := Option.elim' C T
  let S : Option ι → Set Y := Option.elim' (q '' C) (fun i => q '' T i)
  let E : ∀ i, ↥(R i) ≃ₜ ↥(S i) := fun i => match i with | none => e0 | some j => e j
  have hR : ∀ i, IsClosed (R i) := fun i => by cases i with | none => exact hC | some j => exact (hc j).isClosed
  have hS : ∀ i, IsClosed (S i) := fun i => by cases i with | none => exact hp.isClosedMap C hC | some j => exact (hc j |>.image hp.continuous).isClosed
  have cR : ⋃ i, R i = univ := by
    ext x
    constructor
    · exact fun _ => mem_univ _
    · intro _
      by_cases hx : x ∈ C
      · exact mem_iUnion.2 ⟨none,hx⟩
      · have hx' : x ∈ ⋃ i, interior (T i) := not_not.1 hx
        obtain ⟨i,hi⟩ := mem_iUnion.1 hx'
        exact mem_iUnion.2 ⟨some i,interior_subset hi⟩
  have cS : ⋃ i, S i = univ := by
    ext y
    constructor
    · exact fun _ => mem_univ _
    · intro _
      obtain ⟨x,rfl⟩ := hs y
      obtain ⟨i,hi⟩ := mem_iUnion.1 (cR ▸ mem_univ x)
      exact mem_iUnion.2 ⟨i,by cases i <;> exact ⟨x,hi,rfl⟩⟩
  have himdisj := disjoint_images q T hd sat
  have lS : LocallyFinite S := (locallyFinite_images q hp.isClosedMap T (fun i => (hc i).isClosed) lf himdisj).option_elim' _
  have agree : ∀ i j x (hi : x ∈ R i) (hj : x ∈ R j), (E i ⟨x,hi⟩ : Y) = (E j ⟨x,hj⟩ : Y) := by
    intro i j x hi hj
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (hfix j ⟨x,hj⟩ (hfront j x hi hj)).symm
    | some i =>
      cases j with
      | none => exact hfix i ⟨x,hi⟩ (hfront i x hj hi)
      | some j =>
        by_cases hij : i = j
        · subst j; rfl
        · exact False.elim (Set.disjoint_left.1 (hd hij) hi hj)
  have reflect : ∀ i j (x : ↥(R i)), (E i x : Y) ∈ S j → (x : X) ∈ R j := by
    intro i j x hx
    cases i with
    | none =>
      cases j with
      | none => exact x.2
      | some j => exact (Set.ext_iff.1 (sat j) x).1 hx
    | some i =>
      cases j with
      | none =>
        obtain ⟨z,hz,hez⟩ := hx
        have hzi : z ∈ T i := (Set.ext_iff.1 (sat i) z).1 (show q z ∈ q '' T i from by rw [hez]; exact (e i x).2)
        have hze := hfix i ⟨z,hzi⟩ (hfront i z hz hzi)
        have heq : e i x = e i ⟨z,hzi⟩ := Subtype.ext (by rw [hze,hez]; rfl)
        have hxz := congrArg Subtype.val ((e i).injective heq)
        exact hxz ▸ hz
      | some j =>
        by_cases hij : i = j
        · subst j; exact x.2
        · exact False.elim (Set.disjoint_left.1 (himdisj hij) (e i x).2 hx)
  obtain ⟨H,hH⟩ := paste_closed R S hR hS cR cS (lf.option_elim' C) lS E agree reflect
  refine ⟨H,fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : x ∈ C
    · rw [hH none ⟨x,hx⟩]
      change dist (q x) (q x) < η x
      simpa using hηp x
    · have hx' : x ∈ ⋃ i, interior (T i) := not_not.1 hx
      obtain ⟨i,hi⟩ := mem_iUnion.1 hx'
      rw [hH (some i) ⟨x,interior_subset hi⟩]
      exact he i ⟨x,interior_subset hi⟩
  · exact hH none ⟨x,hx⟩
end Poincare4D.AnnularLayers
