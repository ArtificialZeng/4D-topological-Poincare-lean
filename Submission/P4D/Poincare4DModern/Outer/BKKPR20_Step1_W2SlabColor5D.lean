import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabCoreAttachment5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Clopen coloring of compact core attachments. A high-index attaching
sphere is connected, so it cannot merge two components with different
colors. A zero-handle admits either color freely. A one-handle that
obstructs extension has genuinely differently colored attaching points. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Function Topology Metric
open Poincare4DModern.DiffTop

section Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable {ι : Type*} [Finite ι]

/-- Extend a clopen coloring of the base across disjoint compact pieces
with compatible colors on all their attaching points. The output
contains the chosen entire pieces and excludes the others. -/
theorem w2_extend_clopen_across_compact_pieces
    {A : Set X} (hA : IsCompact A)
    (K : ι → Set X) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Disjoint on K))
    (C : Set A) (hC : IsClopen C) (I : Set ι)
    (hcompat : ∀ i (x : A), x.1 ∈ K i → (x ∈ C ↔ i ∈ I)) :
    let B := A ∪ ⋃ i, K i
    ∃ D : Set B, IsClopen D ∧
      (∀ (x : B) (hx : x.1 ∈ A), x ∈ D ↔ (⟨x.1,hx⟩ : A) ∈ C) ∧
      ∀ i (x : B), x.1 ∈ K i → (x ∈ D ↔ i ∈ I) := by
  classical
  intro B
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let P : Set X := Subtype.val '' C ∪ ⋃ i : I, K i.1
  let N : Set X := Subtype.val '' Cᶜ ∪ ⋃ i : (Iᶜ : Set ι), K i.1
  have hPclosed : IsClosed P := ((hC.1.isCompact.image continuous_subtype_val).isClosed).union
    (isClosed_iUnion_of_finite (fun i : I => (hK i.1).isClosed))
  have hNclosed : IsClosed N :=
    ((hC.2.isClosed_compl.isCompact.image continuous_subtype_val).isClosed).union
      (isClosed_iUnion_of_finite (fun i : (Iᶜ : Set ι) => (hK i.1).isClosed))
  have hPNdisj : Disjoint P N := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, he⟩ := hy
      exact hv (Subtype.ext he ▸ hu)
    · obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      exact i.2 ((hcompat i.1 u hi).mp hu)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨u, hu, rfl⟩ := hy
      exact hu ((hcompat i.1 u hi).mpr i.2)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      have hn : i.1 ≠ j.1 := fun he => j.2 (he ▸ i.2)
      exact Set.disjoint_left.mp (hdisj hn) hi hj
  have hcover : B ⊆ P ∪ N := by
    intro x hx
    rcases hx with hA | hK
    · by_cases h : (⟨x,hA⟩ : A) ∈ C
      · exact Or.inl (Or.inl ⟨⟨x,hA⟩,h,rfl⟩)
      · exact Or.inr (Or.inl ⟨⟨x,hA⟩,h,rfl⟩)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hK
      by_cases h : i ∈ I
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(⟨i,h⟩ : I),hi⟩))
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(⟨i,h⟩ : (Iᶜ : Set ι)),hi⟩))
  let D : Set B := Subtype.val ⁻¹' P
  have hDeq : D = (Subtype.val ⁻¹' N)ᶜ := by
    ext x; constructor
    · intro hx hn
      exact Set.disjoint_left.mp hPNdisj hx hn
    · intro hn
      exact (hcover x.2).resolve_right hn
  refine ⟨D, ⟨hPclosed.preimage continuous_subtype_val,
    hDeq ▸ ((hNclosed.preimage continuous_subtype_val).isOpen_compl)⟩, ?_, ?_⟩
  · intro x hx
    constructor
    · intro hd
      by_contra hn
      exact Set.disjoint_left.mp hPNdisj hd (Or.inl ⟨⟨x.1,hx⟩,hn,rfl⟩)
    · intro hc
      exact Or.inl ⟨⟨x.1,hx⟩,hc,rfl⟩
  · intro i x hx
    constructor
    · intro hd
      by_contra hn
      exact Set.disjoint_left.mp hPNdisj hd (Or.inr (Set.mem_iUnion.mpr ⟨(⟨i,hn⟩ : (Iᶜ : Set ι)),hx⟩))
    · intro hi
      exact Or.inr (Set.mem_iUnion.mpr ⟨(⟨i,hi⟩ : I),hx⟩)

/-- Passing a clopen coloring through a retraction preserves it exactly
on the subset retracted onto. -/
theorem w2_extend_clopen_of_retraction
    {A B : Set X} (π : B → A) (hπ : Continuous π)
    (hfix : ∀ x : B, x.1 ∈ A → (π x).1 = x.1)
    (C : Set A) (hC : IsClopen C) :
    ∃ D : Set B, IsClopen D ∧
      ∀ (x : B) (hx : x.1 ∈ A), x ∈ D ↔ (⟨x.1,hx⟩ : A) ∈ C := by
  refine ⟨π ⁻¹' C,hC.preimage hπ,?_⟩
  intro x hx
  have he : π x = (⟨x.1,hx⟩ : A) := Subtype.ext (hfix x hx)
  change π x ∈ C ↔ _
  rw [he]

variable {k : ℕ}

/-- If a disk core meets the lower sublevel exactly on its boundary
sphere, then for index ≥2 that attaching sphere cannot have two colors. -/
theorem w2_attaching_colors_constant_of_index_ge_two
    {A : Set X} (e : unitDisk k → X) (he : Continuous e)
    (hattach : ∀ u : unitDisk k, e u ∈ A ↔ ‖u.1‖ = 1)
    (hk : 2 ≤ k) (C : Set A) (hC : IsClopen C)
    (u v : unitDisk k) (hu : e u ∈ A) (hv : e v ∈ A) :
    ((⟨e u,hu⟩ : A) ∈ C ↔ (⟨e v,hv⟩ : A) ∈ C) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  let S := Metric.sphere (0 : Euc (m+2)) 1
  letI : PathConnectedSpace S := pathConnectedSpace_unitSphere_succ m
  let f : S → A := fun z =>
    let zd : unitDisk (m+2) := ⟨z.1, Metric.sphere_subset_closedBall z.2⟩
    ⟨e zd, (hattach zd).mpr (by
      have hs := z.2
      rwa [Metric.mem_sphere, dist_zero_right] at hs)⟩
  have hf : Continuous f :=
    (he.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  let us : S := ⟨u.1, by rw [Metric.mem_sphere, dist_zero_right]; exact (hattach u).mp hu⟩
  let vs : S := ⟨v.1, by rw [Metric.mem_sphere, dist_zero_right]; exact (hattach v).mp hv⟩
  have hc := hC.preimage hf
  have heq₁ : f us = (⟨e u,hu⟩ : A) := rfl
  have heq₂ : f vs = (⟨e v,hv⟩ : A) := rfl
  change f us ∈ C ↔ f vs ∈ C
  change us ∈ f ⁻¹' C ↔ vs ∈ f ⁻¹' C
  rcases isClopen_iff.mp hc with h | h <;> rw [h] <;> simp

/-- From a family of disks attached along their boundaries, if no disk
has differently colored attaching points, all disks allow compatible
colors and the lower coloring extends. This applies also to index zero
(empty attachment). -/
theorem w2_extend_clopen_of_compatible_core_colors
    {A : Set X} (hA : IsCompact A)
    (e : ι → unitDisk k → X) (he : ∀ i, Continuous (e i))
    (hdisj : Pairwise (Disjoint on fun i => Set.range (e i)))
    (C : Set A) (hC : IsClopen C)
    (hsame : ∀ i (u v : unitDisk k) (hu : e i u ∈ A) (hv : e i v ∈ A),
      ((⟨e i u,hu⟩ : A) ∈ C ↔ (⟨e i v,hv⟩ : A) ∈ C)) :
    let B := A ∪ ⋃ i, Set.range (e i)
    ∃ D : Set B, IsClopen D ∧ ∀ (x : B) (hx : x.1 ∈ A),
      x ∈ D ↔ (⟨x.1,hx⟩ : A) ∈ C := by
  classical
  intro B
  let I : Set ι := {i | ∃ (u : unitDisk k) (hu : e i u ∈ A), (⟨e i u,hu⟩ : A) ∈ C}
  letI : CompactSpace (unitDisk k) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc k) 1)
  obtain ⟨D,hD,hagree,_⟩ := w2_extend_clopen_across_compact_pieces hA
    (fun i => Set.range (e i)) (fun i => isCompact_range (he i)) hdisj C hC I
    (fun i x hx => by
      obtain ⟨u,hueq⟩ := hx
      have hu : e i u ∈ A := hueq.symm ▸ x.2
      have heq : (⟨e i u,hu⟩ : A) = x := Subtype.ext hueq
      constructor
      · intro hc
        exact ⟨u,hu,heq.symm ▸ hc⟩
      · rintro ⟨v,hv,hvc⟩
        exact heq ▸ ((hsame i u v hu hv).mpr hvc))
  exact ⟨D,hD,hagree⟩

/-- A failure to extend a coloring is witnessed by an index-one core
with differently colored attaching points. In all other indices the
attaching sets are empty (index zero) or connected (index ≥2). -/
theorem w2_extend_clopen_or_merging_one_core
    {A : Set X} (hA : IsCompact A)
    (e : ι → unitDisk k → X) (he : ∀ i, Continuous (e i))
    (hdisj : Pairwise (Disjoint on fun i => Set.range (e i)))
    (hattach : ∀ i (u : unitDisk k), e i u ∈ A ↔ ‖u.1‖ = 1)
    (C : Set A) (hC : IsClopen C) :
    (let B := A ∪ ⋃ i, Set.range (e i)
     ∃ D : Set B, IsClopen D ∧ ∀ (x : B) (hx : x.1 ∈ A),
       x ∈ D ↔ (⟨x.1,hx⟩ : A) ∈ C) ∨
    (k = 1 ∧ ∃ (i : ι) (u v : unitDisk k) (hu : e i u ∈ A) (hv : e i v ∈ A),
       (⟨e i u,hu⟩ : A) ∈ C ∧ (⟨e i v,hv⟩ : A) ∉ C ∧ ‖u.1‖ = 1 ∧ ‖v.1‖ = 1) := by
  classical
  let same : Prop := ∀ i (u v : unitDisk k) (hu : e i u ∈ A) (hv : e i v ∈ A),
      ((⟨e i u,hu⟩ : A) ∈ C ↔ (⟨e i v,hv⟩ : A) ∈ C)
  by_cases hs : same
  · exact Or.inl (w2_extend_clopen_of_compatible_core_colors hA e he hdisj C hC hs)
  · have hk1 : k = 1 := by
      by_contra hne
      by_cases hk0 : k = 0
      · subst k
        apply hs
        intro i u v hu hv
        have hnorm : ‖u.1‖ = 1 := (hattach i u).mp hu
        have hu0 : u.1 = 0 := Subsingleton.elim _ _
        rw [hu0,norm_zero] at hnorm
        norm_num at hnorm
      · have hk2 : 2 ≤ k := by omega
        apply hs
        exact fun i u v hu hv =>
          w2_attaching_colors_constant_of_index_ge_two (e i) (he i) (hattach i) hk2 C hC u v hu hv
    apply Or.inr
    refine ⟨hk1,?_⟩
    dsimp only [same] at hs
    push_neg at hs
    obtain ⟨i,u,v,hu,hv,hcontra⟩ := hs
    rcases hcontra with ⟨hc,hn⟩ | ⟨hc,hn⟩
    · exact ⟨i,u,v,hu,hv,hc,hn,(hattach i u).mp hu,(hattach i v).mp hv⟩
    · exact ⟨i,v,u,hv,hu,hn,hc,(hattach i v).mp hv,(hattach i u).mp hu⟩

end Topology

#print axioms w2_extend_clopen_across_compact_pieces
#print axioms w2_extend_clopen_of_retraction
#print axioms w2_attaching_colors_constant_of_index_ge_two
#print axioms w2_extend_clopen_of_compatible_core_colors
#print axioms w2_extend_clopen_or_merging_one_core

end Poincare4DModern.Outer
