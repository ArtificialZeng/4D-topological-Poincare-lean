import H1I2NetGlue
noncomputable section
open Set Function Topology
namespace Poincare4D.H1.Handle.H1I2
universe u v
/-- Maps on finitely many disjoint compact attachments glue to the identity
on a closed old space. This is a topological comparison lemma, not smoothing. -/
theorem glue_attachment_maps {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    {ι : Type v} [Finite ι] (X : Set Z) (hX : IsClosed X)
    (E F : ι → Set Z) (hE : ∀ i, IsCompact (E i))
    (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    (φ : ∀ i, C(E i,Z)) (hφ : ∀ i z, φ i z ∈ F i)
    (hfix : ∀ i (z : E i), z.val ∈ X → φ i z = z.val) :
    ∃ f : C((X ∪ ⋃ i, E i : Set Z),Z),
      (∀ z, z.val ∈ X → f z = z.val) ∧
      (∀ i z, z.val ∈ E i → f z ∈ F i) := by
  classical
  let G := X ∪ ⋃ i, E i
  let C : Option ι → Set G := fun i => match i with
    | none => Subtype.val ⁻¹' X
    | some i => Subtype.val ⁻¹' E i
  have hC : ∀ i, IsClosed (C i) := by
    intro i; cases i with
    | none => exact hX.preimage continuous_subtype_val
    | some i => exact (hE i).isClosed.preimage continuous_subtype_val
  have hcover : ⋃ i, C i = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases z.property with hz | hz
    · exact ⟨none, hz⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact ⟨some i, hi⟩
  let ψ : ∀ i, C(C i,Z) := fun i => match i with
    | none => ⟨fun z => z.val.val, continuous_subtype_val.comp continuous_subtype_val⟩
    | some i => ⟨fun z => φ i ⟨z.val.val,z.property⟩,
        (φ i).continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  have hcompat : ∀ i j z (hi : z ∈ C i) (hj : z ∈ C j),
      ψ i ⟨z,hi⟩ = ψ j ⟨z,hj⟩ := by
    intro i j z hi hj
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (hfix j ⟨z.val,hj⟩ hi).symm
    | some i =>
      cases j with
      | none => exact hfix i ⟨z.val,hi⟩ hj
      | some j =>
        by_cases hij : i = j
        · subst j; rfl
        · exact False.elim (Set.disjoint_left.mp (hd hij) hi hj)
  obtain ⟨f, hf⟩ := glue_finite_closed C hC hcover ψ hcompat
  refine ⟨f, ?_, ?_⟩
  · intro z hz
    exact hf none ⟨z,hz⟩
  · intro i z hz
    rw [hf (some i) ⟨z,hz⟩]
    exact hφ i ⟨z.val,hz⟩
end Poincare4D.H1.Handle.H1I2
