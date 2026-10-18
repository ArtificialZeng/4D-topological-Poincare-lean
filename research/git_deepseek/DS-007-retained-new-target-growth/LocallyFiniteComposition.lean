import Support

/-! # Locally finite disjoint-support composition (countable-assembly core)

Completes the lemma started in DS-006 `Support.lean`: if `H : ι → M ≃ₜ M` have pairwise disjoint
supports `support (H i) = {x | H i x ≠ x}` forming a locally finite family, then the pointwise
composition is a homeomorphism and agrees with each `H i` on its support. -/

open Set
open scoped Topology
open Classical

namespace SupportComposition

variable {M ι : Type*} [TopologicalSpace M]

/-- Composition of a finite list of homeomorphisms (no structural recursion, so no compiler
auxiliary declarations). -/
def composeList (H : ι → M ≃ₜ M) (L : List ι) : M ≃ₜ M :=
  L.foldr (fun i acc => (H i).trans acc) (Homeomorph.refl M)

theorem composeList_apply_cons (H : ι → M ≃ₜ M) (i : ι) (is : List ι) (x : M) :
    composeList H (i :: is) x = composeList H is (H i x) := rfl

theorem composeList_apply_of_forall_notMem {H : ι → M ≃ₜ M} {L : List ι} {x : M}
    (hx : ∀ j ∈ L, x ∉ support (H j)) : composeList H L x = x := by
  induction L with
  | nil => rfl
  | cons j js ih =>
    rw [composeList_apply_cons]
    have hfix : H j x = x := by
      by_contra hne
      exact hx j (by simp) hne
    rw [hfix]
    exact ih (fun k hk => hx k (by simp [hk]))

theorem composeList_apply_of_mem {H : ι → M ≃ₜ M}
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    {L : List ι} (hnd : L.Nodup) :
    ∀ {i : ι}, i ∈ L → ∀ {x : M}, x ∈ support (H i) → composeList H L x = H i x := by
  induction L with
  | nil => intro i hi; exact absurd hi (by simp)
  | cons j js ih =>
    intro i hi x hx
    rw [composeList_apply_cons]
    rcases List.mem_cons.mp hi with rfl | hi'
    · have himg : H i x ∈ support (H i) := by
        show H i (H i x) ≠ H i x
        intro hEq
        have hxx : H i x = x := Homeomorph.injective (H i) hEq
        exact (hx : H i x ≠ x) hxx
      have hxall : ∀ k ∈ js, H i x ∉ support (H k) := by
        intro k hk hmem
        have hkne : k ≠ i := by
          intro hk'; subst hk'; exact (List.nodup_cons.mp hnd).1 hk
        exact (Set.disjoint_left.mp (hdisj hkne) hmem) himg
      rw [composeList_apply_of_forall_notMem hxall]
    · have hji : j ≠ i := by
        intro hji; subst hji; exact (List.nodup_cons.mp hnd).1 hi'
      have hfix : H j x = x := by
        by_contra hne
        exact (Set.disjoint_left.mp (hdisj hji) hne) hx
      rw [hfix]
      exact ih (List.nodup_cons.mp hnd).2 hi' hx

theorem pointwiseCompose_eq_composeList {H : ι → M ≃ₜ M}
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    {U : Set M} {L : List ι} (hnd : L.Nodup)
    (hcover : ∀ i, (U ∩ support (H i)).Nonempty → i ∈ L) :
    ∀ x ∈ U, pointwiseCompose H x = composeList H L x := by
  intro x hxU
  by_cases hx : ∃ i, x ∈ support (H i)
  · obtain ⟨i, hxi⟩ := hx
    rw [pointwiseCompose_of_mem hdisj hxi,
        composeList_apply_of_mem hdisj hnd (hcover i ⟨x, hxU, hxi⟩) hxi]
  · have hxall : ∀ i, x ∉ support (H i) := fun i hmem => hx ⟨i, hmem⟩
    rw [pointwiseCompose_of_notMem hxall,
        composeList_apply_of_forall_notMem (fun j _ hmem => hxall j hmem)]

theorem continuous_pointwiseCompose {H : ι → M ≃ₜ M}
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun i => support (H i)) :
    Continuous (pointwiseCompose H) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨t, ht, hfin⟩ := hlf x
  obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp ht
  have hfinU : {i | (U ∩ support (H i)).Nonempty}.Finite := by
    refine hfin.subset ?_
    intro i hi
    obtain ⟨y, hy⟩ := hi
    exact ⟨y, hy.2, hU hy.1⟩
  obtain ⟨L, hnd, hL⟩ : ∃ L : List ι, L.Nodup ∧
      ∀ i, i ∈ L ↔ (U ∩ support (H i)).Nonempty :=
    ⟨hfinU.toFinset.toList, hfinU.toFinset.nodup_toList, fun i => by
      rw [Finset.mem_toList, hfinU.mem_toFinset]
      rfl⟩
  have hcover : ∀ i, (U ∩ support (H i)).Nonempty → i ∈ L := fun i hi => (hL i).mpr hi
  have hcont : ContinuousAt (composeList H L) x := (composeList H L).continuous.continuousAt
  refine hcont.congr_of_eventuallyEq ?_
  filter_upwards [hUopen.mem_nhds hxU] with y hy
  exact pointwiseCompose_eq_composeList hdisj hnd hcover y hy

theorem support_inv_family {H : ι → M ≃ₜ M} :
    (fun i => support ((H i).symm)) = fun i => support (H i) :=
  funext fun i => support_symm (H i)

noncomputable def pointwiseComposeInv (H : ι → M ≃ₜ M) : M → M :=
  pointwiseCompose fun i => (H i).symm

theorem pointwiseCompose_left_inv {H : ι → M ≃ₜ M}
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j))) (x : M) :
    pointwiseComposeInv H (pointwiseCompose H x) = x := by
  have hdisjInv : Pairwise fun i j => Disjoint (support ((H i).symm)) (support ((H j).symm)) := by
    intro a b hab
    rw [support_symm, support_symm]
    exact hdisj hab
  by_cases hx : ∃ i, x ∈ support (H i)
  · obtain ⟨i, hxi⟩ := hx
    have himg : H i x ∈ support (H i) := by
      show H i (H i x) ≠ H i x
      intro hEq
      have hxx : H i x = x := Homeomorph.injective (H i) hEq
      exact (hxi : H i x ≠ x) hxx
    have himg' : H i x ∈ support ((H i).symm) := by
      simpa only [support_symm] using himg
    have hmem : pointwiseCompose H x = H i x := pointwiseCompose_of_mem hdisj hxi
    rw [pointwiseComposeInv]
    rw [hmem]
    exact (pointwiseCompose_of_mem (H := fun i => (H i).symm) hdisjInv himg').trans
      ((H i).symm_apply_apply x)
  · have hxall : ∀ i, x ∉ support (H i) := fun i hmem => hx ⟨i, hmem⟩
    have hxall' : ∀ i, x ∉ support ((H i).symm) := fun i => by
      simpa only [support_symm] using hxall i
    have hinner : pointwiseCompose H x = x := pointwiseCompose_of_notMem hxall
    rw [pointwiseComposeInv, hinner]
    exact pointwiseCompose_of_notMem hxall'

theorem pointwiseCompose_right_inv {H : ι → M ≃ₜ M}
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j))) (x : M) :
    pointwiseCompose H (pointwiseComposeInv H x) = x := by
  have hdisjInv : Pairwise fun i j => Disjoint (support ((H i).symm)) (support ((H j).symm)) := by
    intro a b hab
    rw [support_symm, support_symm]
    exact hdisj hab
  by_cases hx : ∃ i, x ∈ support ((H i).symm)
  · obtain ⟨i, hxi⟩ := hx
    have himg : (H i).symm x ∈ support ((H i).symm) := by
      show (H i).symm ((H i).symm x) ≠ (H i).symm x
      intro hEq
      have hxx : (H i).symm x = x := Homeomorph.injective (H i).symm hEq
      exact (hxi : (H i).symm x ≠ x) hxx
    have hmem : (H i).symm x ∈ support (H i) := by
      simpa only [support_symm] using himg
    rw [pointwiseComposeInv]
    rw [pointwiseCompose_of_mem (H := fun i => (H i).symm) hdisjInv hxi]
    rw [pointwiseCompose_of_mem hdisj hmem]
    exact (H i).apply_symm_apply x
  · have hxall : ∀ i, x ∉ support ((H i).symm) := fun i hmem => hx ⟨i, hmem⟩
    have hxall' : ∀ i, x ∉ support (H i) := fun i hmem => hxall i (by
      simpa only [support_symm] using hmem)
    have hinner : pointwiseCompose (fun i => (H i).symm) x = x :=
      pointwiseCompose_of_notMem hxall
    rw [pointwiseComposeInv, hinner]
    exact pointwiseCompose_of_notMem hxall'

noncomputable def supportHomeomorph {H : ι → M ≃ₜ M}
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun i => support (H i)) : M ≃ₜ M where
  toEquiv :=
    { toFun := pointwiseCompose H
      invFun := pointwiseComposeInv H
      left_inv := pointwiseCompose_left_inv hdisj
      right_inv := pointwiseCompose_right_inv hdisj }
  continuous_toFun := continuous_pointwiseCompose hdisj hlf
  continuous_invFun := by
    have hlf' : LocallyFinite (fun i => support ((H i).symm)) := by
      rw [support_inv_family]
      exact hlf
    have hdisjInv : Pairwise fun i j => Disjoint (support ((H i).symm)) (support ((H j).symm)) := by
      intro a b hab
      rw [support_symm, support_symm]
      exact hdisj hab
    exact continuous_pointwiseCompose hdisjInv hlf'

theorem supportHomeomorph_apply {H : ι → M ≃ₜ M}
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun i => support (H i)) {i : ι} {x : M}
    (hx : x ∈ support (H i)) : supportHomeomorph hdisj hlf x = H i x :=
  pointwiseCompose_of_mem hdisj hx

end SupportComposition

namespace SupportComposition

variable {M ι : Type*} [TopologicalSpace M]

theorem supportHomeomorph_apply_of_notMem {H : ι → M ≃ₜ M}
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun i => support (H i)) {x : M}
    (hx : ∀ i, x ∉ support (H i)) : supportHomeomorph hdisj hlf x = x :=
  pointwiseCompose_of_notMem hx

/-- The support of the pointwise composition is the union of the supports. -/
theorem support_supportHomeomorph {H : ι → M ≃ₜ M}
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun i => support (H i)) :
    support (supportHomeomorph hdisj hlf) = ⋃ i, support (H i) := by
  ext x
  constructor
  · intro hx
    by_contra hmem
    apply hx
    exact supportHomeomorph_apply_of_notMem hdisj hlf (fun i hi => hmem (Set.mem_iUnion.mpr ⟨i, hi⟩))
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    show supportHomeomorph hdisj hlf x ≠ x
    rw [supportHomeomorph_apply hdisj hlf hi]
    exact hi

/-- A set fixed pointwise by every move is fixed by the pointwise composition. -/
theorem supportHomeomorph_apply_of_forall_fixed {H : ι → M ≃ₜ M}
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun i => support (H i)) {C : Set M}
    (hfix : ∀ i x, x ∈ C → H i x = x) :
    ∀ x ∈ C, supportHomeomorph hdisj hlf x = x := by
  intro x hx
  exact supportHomeomorph_apply_of_notMem hdisj hlf (fun i hi => hi (hfix i x hx))

end SupportComposition
