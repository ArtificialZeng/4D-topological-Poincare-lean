import H1I2NetAttachMaps
noncomputable section
open Set Function Topology
namespace Poincare4D.H1.Handle.H1I2
universe u v
/-- Comparison of disjoint compact attachments with the same endpoints in X.
No injectivity of a parameterizing path is needed. -/
theorem comparison_of_attachments {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    {ι : Type v} [Finite ι] (X : Set Z) (hX : IsClosed X)
    (E F : ι → Set Z) (hE : ∀ i, IsCompact (E i))
    (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    (p q : ι → Z) (hpq : ∀ i, p i ≠ q i)
    (hpE : ∀ i, p i ∈ E i) (hqE : ∀ i, q i ∈ E i)
    (hpF : ∀ i, p i ∈ F i) (hqF : ∀ i, q i ∈ F i)
    (hinter : ∀ i, E i ∩ X = {p i,q i}) (hF : ∀ i, IsPathConnected (F i)) :
    ∃ f : C((X ∪ ⋃ i, E i : Set Z),(X ∪ ⋃ i, F i : Set Z)),
      (∀ z, z.val ∈ X → (f z).val = z.val) ∧
      (∀ i z, z.val ∈ E i → (f z).val ∈ F i) := by
  classical
  have hm : ∀ i, ∃ φ : C(E i,Z), (∀ z, φ z ∈ F i) ∧
      (∀ z : E i, z.val ∈ X → φ z = z.val) := by
    intro i
    let a : E i := ⟨p i,hpE i⟩
    let b : E i := ⟨q i,hqE i⟩
    have hab : a ≠ b := fun he => hpq i (congrArg Subtype.val he)
    have hjoin := (hF i).joinedIn (p i) (hpF i) (q i) (hqF i)
    let γ : Path (⟨p i,hpF i⟩ : F i) ⟨q i,hqF i⟩ := hjoin.joined_subtype.somePath
    obtain ⟨φ, hφa, hφb, hφrange⟩ := exists_endpoint_map (hE i) a b hab γ
    refine ⟨⟨fun z => (φ z).val, continuous_subtype_val.comp φ.continuous⟩,
      fun z => (φ z).property, ?_⟩
    intro z hz
    have he : z.val ∈ ({p i,q i} : Set Z) := by
      rw [← hinter i]; exact ⟨z.property,hz⟩
    rcases he with he | he
    · have hez : z = a := Subtype.ext he
      subst z
      exact congrArg Subtype.val hφa
    · have he' : z.val = q i := by simpa using he
      have hez : z = b := Subtype.ext he'
      subst z
      exact congrArg Subtype.val hφb
  choose φ hφ hfix using hm
  obtain ⟨f, hfX, hfE⟩ := glue_attachment_maps X hX E F hE hd φ hφ hfix
  have hfG (z : (X ∪ ⋃ i, E i : Set Z)) : f z ∈ X ∪ ⋃ i, F i := by
    rcases z.property with hz | hz
    · rw [hfX z hz]; exact Or.inl hz
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨i,hfE i z hi⟩)
  exact ⟨⟨fun z => ⟨f z,hfG z⟩, f.continuous.subtype_mk _⟩, hfX, hfE⟩
end Poincare4D.H1.Handle.H1I2
