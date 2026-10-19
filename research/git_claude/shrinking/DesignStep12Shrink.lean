import DesignSecondQuotient

/-!
# Steps 1 and 2 of Freedman's §8 for the model design: the two-step quotient is approximable by homeomorphisms

For the compact domain `K`, `α₁ = restrictPiece π K : K → π '' K` and the second quotient `α₂ : π '' K → X₂` of
`exists_step2_model`, with the EMPTY relative set:

* Step 1: `α₁` is approximable by homeomorphisms. This weakens the per-disk relative statement to the empty fixed
  set.
* Step 2: `α₂` is approximable by homeomorphisms, by Theorem 7.2 for null families of flat 2-cells
  (`nearHomeomorphismRel_of_countableNull_of_flatTwoCells`, NullStarLikeRel.lean). Its inputs `hnull₂` and `hflat₂`
  come from `exists_step2_model`; disjointness from the empty set is vacuous.
* Composition (Fact 7.1, `NearHomeomorphismRel.comp`): **`nearHomeomorphism_step12_model`**, the composite
  `α₂ ∘ α₁ : K → X₂` is a near-homeomorphism. So the quotient of `K` that collapses the branch continua, and then
  each disk together with the continua meeting it, is homeomorphic to `K`.

Honest limits:
- The model has no counterpart of Freedman's diagonal solid tori `B` (type II "hairy red cells") and hence no Step 3
  elements `Q_i`. This is Steps 1–2 only.
- The relative control of Theorem 8.1 is NOT included: the relative set is empty. A nonempty relative set needs
  root's choice, and its interplay with the root disk's boundary circle.
- Not claimed: identification with the actual Freedman `α` and an arbitrary Casson handle, DET, Poincaré.
-/

noncomputable section
set_option autoImplicit false

universe u

namespace Poincare4D.BingShrinking.Whitehead.DesignTree

open Set Metric Topology Function

variable (D : DesignTree) {X : Type u} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

include he

/-- **Steps 1–2 for the model design**: the two-step quotient `α₂ ∘ α₁ : K → X₂` is approximable by
homeomorphisms. -/
theorem nearHomeomorphism_step12_model :
    ∃ K : Set X, IsCompact K ∧ D.stage e 0 ⊆ interior K ∧ K ⊆ e.target ∧
      ∃ (X₂ : Type u) (_ : MetricSpace X₂) (α₂ : D.designQuotMap e he '' K → X₂),
        Continuous α₂ ∧ Surjective α₂ ∧
        (∀ y y', α₂ y = α₂ y' ↔ y = y' ∨ ∃ i, y ∈ D.imageDisk e he K i ∧ y' ∈ D.imageDisk e he K i) ∧
        NearHomeomorphism (α₂ ∘ restrictPiece (D.designQuotMap e he) K) := by
  obtain ⟨K, hK, hint, htarget, X₂, inst, α₂, hcpt₂, hcont, hsurj, hfib, -, hnull, hflat, hrel⟩ :=
    D.exists_step2_model e he
  have hcptK : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcpt₁ : CompactSpace (D.designQuotMap e he '' K) := D.compactSpace_image_of_compact e he hK
  -- Step 1, empty relative set
  have h₁ : NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) K) (∅ : Set K) :=
    (hrel (Sum.inl ())).mono_set (empty_subset _)
  -- Step 2, Theorem 7.2 for the null family of flat 2-cells, empty relative set
  have h₂ : NearHomeomorphismRel α₂ (restrictPiece (D.designQuotMap e he) K '' (∅ : Set K)) := by
    rw [image_empty]
    exact nearHomeomorphismRel_of_countableNull_of_flatTwoCells α₂ hcont hsurj hnull hflat isClosed_empty
      (fun _ _ => disjoint_empty _)
  exact ⟨K, hK, hint, htarget, X₂, inst, α₂, hcont, hsurj, hfib, (h₂.comp h₁).nearHomeomorphism⟩

end Poincare4D.BingShrinking.Whitehead.DesignTree

#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.nearHomeomorphism_step12_model
