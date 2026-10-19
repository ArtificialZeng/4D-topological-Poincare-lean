import DesignSecondQuotient

/-!
# CL-003-TWOSTAGESHRINK — actual model two-stage shrinking

On the same `K`, `X₂` and `α₂` produced by `exists_step2_model` (`180777e3`), whose fibre, nullity, flatness and
metrization statements are reused, not re-proved:

* `NearHomeomorphismRel α₂ ∅`, by Theorem 7.2 for null families of flat 2-cells
  (`nearHomeomorphismRel_of_countableNull_of_flatTwoCells`), using compactness of `π '' K` and `X₂`, surjectivity,
  `hnull₂` and `hflat₂`; disjointness from the empty set is vacuous;
* `NearHomeomorphismRel (α₂ ∘ restrictPiece π K) ∅`, by Fact 7.1 (`NearHomeomorphismRel.comp`). The first stage is
  the root-disk relative statement of `exists_step2_model` with its fixed set forgotten;
* `NearHomeomorphism (α₂ ∘ restrictPiece π K)`, an absolute corollary that keeps the full original `K`.

Freedman 1982 pp. 427–429: Step 2's projection is ABH. The eventual relative attaching-boundary condition of
Theorem 8.1 stays OPEN; the empty relative set does not discharge it. Not claimed: Step 3, Casson identification,
DET, smoothing, Poincaré.
-/

noncomputable section
set_option autoImplicit false

universe u

namespace Poincare4D.BingShrinking.Whitehead.DesignTree

open Set Metric Topology Function

variable (D : DesignTree) {X : Type u} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

include he

/-- **CL-003-TWOSTAGESHRINK.** The output of `exists_step2_model`, strengthened by the two relative statements with
empty fixed set and the absolute two-stage near-homeomorphism. -/
theorem exists_two_stage_shrink :
    ∃ K : Set X, IsCompact K ∧ D.stage e 0 ⊆ interior K ∧ K ⊆ e.target ∧
      ∃ (X₂ : Type u) (_ : MetricSpace X₂) (α₂ : D.designQuotMap e he '' K → X₂),
        CompactSpace X₂ ∧ Continuous α₂ ∧ Surjective α₂ ∧
        (∀ y y', α₂ y = α₂ y' ↔ y = y' ∨ ∃ i, y ∈ D.imageDisk e he K i ∧ y' ∈ D.imageDisk e he K i) ∧
        (∀ y, (α₂ ⁻¹' {y}).Nontrivial → ∃ i, α₂ ⁻¹' {y} = D.imageDisk e he K i) ∧
        (∀ δ : ℝ, 0 < δ → (LargeFiberValues α₂ δ).Finite) ∧
        (∀ y, (α₂ ⁻¹' {y}).Nontrivial → IsFlatTwoCell (α₂ ⁻¹' {y})) ∧
        (∀ i, NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) K)
          {x : K | (x : X) ∈ D.threadDisk e i}) ∧
        NearHomeomorphismRel α₂ (∅ : Set (D.designQuotMap e he '' K)) ∧
        NearHomeomorphismRel (α₂ ∘ restrictPiece (D.designQuotMap e he) K) (∅ : Set K) ∧
        NearHomeomorphism (α₂ ∘ restrictPiece (D.designQuotMap e he) K) := by
  obtain ⟨K, hK, hint, htarget, X₂, inst, α₂, hcpt₂, hcont, hsurj, hfib, hnt, hnull, hflat, hrel⟩ :=
    D.exists_step2_model e he
  have hcptK : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcpt₁ : CompactSpace (D.designQuotMap e he '' K) := D.compactSpace_image_of_compact e he hK
  -- Step 1, the per-disk fixed set forgotten
  have h₁ : NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) K) (∅ : Set K) :=
    (hrel (Sum.inl ())).mono_set (empty_subset _)
  -- Step 2, Theorem 7.2 for the null flat 2-cells
  have h₂ : NearHomeomorphismRel α₂ (∅ : Set (D.designQuotMap e he '' K)) :=
    nearHomeomorphismRel_of_countableNull_of_flatTwoCells α₂ hcont hsurj hnull hflat isClosed_empty
      (fun _ _ => disjoint_empty _)
  -- composition, Fact 7.1
  have h₁₂ : NearHomeomorphismRel (α₂ ∘ restrictPiece (D.designQuotMap e he) K) (∅ : Set K) := by
    have h₂' : NearHomeomorphismRel α₂ (restrictPiece (D.designQuotMap e he) K '' (∅ : Set K)) := by
      rw [image_empty]
      exact h₂
    exact h₂'.comp h₁
  exact ⟨K, hK, hint, htarget, X₂, inst, α₂, hcpt₂, hcont, hsurj, hfib, hnt, hnull, hflat, hrel, h₂, h₁₂,
    h₁₂.nearHomeomorphism⟩

end Poincare4D.BingShrinking.Whitehead.DesignTree

#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.exists_two_stage_shrink
