import StarLikeEmbedTarget

/-!
# Star-like charts along open embeddings (proof)

Proof of the frozen `starLikeEmbedTarget`: the chart is precomposed with the inverse of the embedding, which is
continuous on the open range.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.StarLikeSubtype

open Set Topology
open Poincare4D.BingShrinking (StarLikeChart Cone)

/-- The inverse of an open embedding is continuous on its range. -/
theorem continuousOn_invFun_of_isOpenEmbedding {X' X : Type} [TopologicalSpace X'] [TopologicalSpace X]
    [Nonempty X'] {f : X' → X} (hf : IsOpenEmbedding f) : ContinuousOn (Function.invFun f) (range f) := by
  have hg : ∀ x, Function.invFun f (f x) = x := Function.leftInverse_invFun hf.injective
  rw [continuousOn_open_iff hf.isOpen_range]
  intro t ht
  have h : range f ∩ Function.invFun f ⁻¹' t = f '' t := by
    ext x
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      have hy' : Function.invFun f (f y) ∈ t := hy
      rw [hg] at hy'
      exact ⟨y, hy', rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, rfl⟩, ?_⟩
      show Function.invFun f (f y) ∈ t
      rw [hg]
      exact hy
  rw [h]
  exact hf.isOpenMap t ht

/-- A star-like chart is carried along an open embedding. -/
theorem starLikeChart_openEmbedding {X' X : Type} [TopologicalSpace X'] [TopologicalSpace X] {f : X' → X}
    (hf : IsOpenEmbedding f) {T : Set X'} (hT : T.Nonempty) (c : StarLikeChart T) :
    Nonempty (StarLikeChart (f '' T)) := by
  obtain ⟨x₀, -⟩ := hT
  have : Nonempty X' := ⟨x₀⟩
  have hg : ∀ x, Function.invFun f (f x) = x := Function.leftInverse_invFun hf.injective
  have hgc := continuousOn_invFun_of_isOpenEmbedding hf
  let k' : PartialHomeomorph X (Cone c.Z) :=
    { toFun := fun x => c.k (Function.invFun f x)
      invFun := fun w => f (c.k.symm w)
      source := f '' c.k.source
      target := c.k.target
      map_source' := by
        rintro _ ⟨y, hy, rfl⟩
        show c.k (Function.invFun f (f y)) ∈ c.k.target
        rw [hg]
        exact c.k.map_source hy
      map_target' := fun w hw => ⟨c.k.symm w, c.k.map_target hw, rfl⟩
      left_inv' := by
        rintro _ ⟨y, hy, rfl⟩
        show f (c.k.symm (c.k (Function.invFun f (f y)))) = f y
        rw [hg, c.k.left_inv hy]
      right_inv' := fun w hw => by
        show c.k (Function.invFun f (f (c.k.symm w))) = w
        rw [hg, c.k.right_inv hw]
      continuousOn_toFun := by
        refine c.k.continuousOn.comp (hgc.mono (image_subset_range f _)) ?_
        rintro _ ⟨y, hy, rfl⟩
        show Function.invFun f (f y) ∈ c.k.source
        rw [hg]
        exact hy
      continuousOn_invFun := hf.continuous.comp_continuousOn c.k.continuousOn_symm }
  refine ⟨{ Z := c.Z
            k := k'
            isOpen_source := hf.isOpenMap _ c.isOpen_source
            isOpen_target := c.isOpen_target
            q := c.q
            usc_q := c.usc_q
            nonneg_q := c.nonneg_q
            subset_source := image_mono c.subset_source
            image_eq := ?_ }⟩
  rw [← c.image_eq]
  ext w
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    show c.k y = c.k (Function.invFun f (f y))
    rw [hg]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨f y, ⟨y, hy, rfl⟩, ?_⟩
    show c.k (Function.invFun f (f y)) = c.k y
    rw [hg]

/-- **Star-like charts along open embeddings.** -/
theorem starLikeEmbed_holds : starLikeEmbedTarget :=
  fun _ hf _ hT ⟨c⟩ => starLikeChart_openEmbedding hf hT c

end Poincare4D.StarLikeSubtype
