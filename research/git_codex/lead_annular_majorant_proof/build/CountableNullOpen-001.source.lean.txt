import CompactLayers
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology Metric
open Poincare4D (LargeFiberValues)
open Poincare4D.BingShrinking
open Poincare4D.IdealWholeModel

theorem countableNull_open {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] (q : X → Y) (hc : Continuous q)
    (hs : Function.Surjective q)
    (hn : ∀ δ : ℝ, 0 < δ → (LargeFiberValues q δ).Finite)
    (hst : ∀ y, (q ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (q ⁻¹' {y})))
    (V : Set Y) (hV : IsOpen V) (A : Set X) (hA : IsClosed A)
    (avoidA : ∀ y, (q ⁻¹' {y}).Nontrivial → Disjoint (q ⁻¹' {y}) A) :
    MajorantNearHomeomorphismRel (V.restrictPreimage q) (Subtype.val ⁻¹' A) := by
  intro η hη hp
  classical
  let U := q ⁻¹' V
  obtain ⟨C⟩ := scalarBandCover_exists V hV {y | (q ⁻¹' {y}).Nontrivial} (countable_nontrivial q hn)
  let R : ℕ → Set ↥U := fun i => Subtype.val ⁻¹' (q ⁻¹' C.band i)
  let S : ℕ → Set ↥V := fun i => Subtype.val ⁻¹' C.band i
  let cast (i : ℕ) : ↥(q ⁻¹' C.band i) → ↥U := fun x => ⟨x,C.inside i x.2⟩
  have hcast : ∀ i, Continuous (cast i) := fun i => continuous_subtype_val.subtype_mk _
  have hex : ∀ i, ∃ e : ↥(q ⁻¹' C.band i) ≃ₜ ↥(C.band i),
      (∀ x : ↥(q ⁻¹' C.band i), dist (q x) (e x : Y) < η (cast i x)) ∧
      ∀ x : ↥(q ⁻¹' C.band i), (x : X) ∈ A ∨ q x ∈ C.wall i → (e x : Y) = q x := by
    intro i
    have hrel := compact_layer_approx q hc hs hn hst (C.band i) (C.wall i)
      (C.closed_band i) (C.closed_wall i) (fun y hy ht => C.inner i ⟨hy,ht⟩)
      (fun y hy ht => Set.disjoint_left.1 (C.avoid i) hy ht) A hA avoidA
    letI : CompactSpace ↥(q ⁻¹' C.band i) := isCompact_iff_compactSpace.1
      ((C.closed_band i).preimage hc).isCompact
    cases isEmpty_or_nonempty ↥(q ⁻¹' C.band i) with
    | inl hE =>
      letI := hE
      obtain ⟨e,_,hfix⟩ := hrel 1 (by norm_num)
      exact ⟨e,fun x => isEmptyElim x,fun x hx => congrArg Subtype.val (hfix x hx)⟩
    | inr hN =>
      letI := hN
      obtain ⟨x,_,hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
        (hη.comp (hcast i)).continuousOn
      obtain ⟨e,he,hfix⟩ := hrel (η (cast i x)) (hp _)
      exact ⟨e,fun z => (he z).trans_le (hmin (mem_univ z)),fun z hz => congrArg Subtype.val (hfix z hz)⟩
  choose e he hfix using hex
  let E : ∀ i, ↥(R i) ≃ₜ ↥(S i) := fun i =>
    ((nestedHomeo U (q ⁻¹' C.band i) (fun _ hx => C.inside i hx)).trans (e i)).trans
      (nestedHomeo V (C.band i) (C.inside i)).symm
  have hR : ∀ i, IsClosed (R i) := fun i => (C.closed_band i).preimage (hc.comp continuous_subtype_val)
  have hS : ∀ i, IsClosed (S i) := fun i => (C.closed_band i).preimage continuous_subtype_val
  have cR : ⋃ i, R i = univ := by
    ext x
    constructor
    · exact fun _ => mem_univ _
    · intro _
      have hx : q (x : X) ∈ ⋃ i, C.band i := C.cover.symm ▸ x.2
      obtain ⟨i,hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i,hi⟩
  have cS : ⋃ i, S i = univ := by
    ext y
    constructor
    · exact fun _ => mem_univ _
    · intro _
      have hy : (y : Y) ∈ ⋃ i, C.band i := C.cover.symm ▸ y.2
      obtain ⟨i,hi⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨i,hi⟩
  have lR : LocallyFinite R := C.locallyFinite.preimage_continuous hc.restrictPreimage
  have agree : ∀ i j x (hi : x ∈ R i) (hj : x ∈ R j),
      (E i ⟨x,hi⟩ : ↥V) = (E j ⟨x,hj⟩ : ↥V) := by
    intro i j x hi hj
    by_cases hij : i = j
    · subst j; rfl
    apply Subtype.ext
    change (e i ⟨(x : X),hi⟩ : Y) = (e j ⟨(x : X),hj⟩ : Y)
    have hwi : q (x : X) ∈ C.wall i := C.overlap i j hij (show q (x : X) ∈ C.band i ∩ C.band j from ⟨hi,hj⟩)
    have hwj : q (x : X) ∈ C.wall j := C.overlap j i (Ne.symm hij) (show q (x : X) ∈ C.band j ∩ C.band i from ⟨hj,hi⟩)
    rw [hfix i ⟨(x : X),hi⟩ (Or.inr hwi),hfix j ⟨(x : X),hj⟩ (Or.inr hwj)]
  have reflect : ∀ i j (x : ↥(R i)), (E i x : ↥V) ∈ S j → (x : ↥U) ∈ R j := by
    intro i j x hx
    by_cases hij : i = j
    · subst j; exact x.2
    let x' : ↥(q ⁻¹' C.band i) := ⟨(x.1 : X),x.2⟩
    let z := e i x'
    have hzj : (z : Y) ∈ C.band j := hx
    have hzw : (z : Y) ∈ C.wall i := C.overlap i j hij ⟨z.2,hzj⟩
    obtain ⟨w,hw⟩ := hs (z : Y)
    have hwi : q w ∈ C.band i := hw ▸ z.2
    have hwf := hfix i ⟨w,hwi⟩ (Or.inr (hw ▸ hzw))
    have heq : e i x' = e i ⟨w,hwi⟩ := Subtype.ext (by change (z : Y) = _; rw [hwf,hw])
    have hxe : (x.1 : X) = w := congrArg Subtype.val ((e i).injective heq)
    change q (x.1 : X) ∈ C.band j
    rw [hxe,hw]
    exact hzj
  obtain ⟨H,hH⟩ := paste_closed R S hR hS cR cS lR C.locallyFinite E agree reflect
  refine ⟨H,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := mem_iUnion.1 (cR ▸ mem_univ x)
    rw [hH i ⟨x,hi⟩]
    change dist (q (x : X)) (e i ⟨(x : X),hi⟩ : Y) < η x
    exact he i ⟨(x : X),hi⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 (cR ▸ mem_univ x)
    rw [hH i ⟨x,hi⟩]
    apply Subtype.ext
    exact hfix i ⟨(x : X),hi⟩ (Or.inl hx)
end Poincare4D.AnnularLayers
