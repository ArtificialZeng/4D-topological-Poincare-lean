import DesignQuotient
import Localization

/-!
# CL-003-DESIGNCOMPACT — the actual relative near-homeomorphism on the compact core

For a design tree `D` in a root chart `e` (`he : solidTorus 2 ⊆ e.source`), with the actual quotient map
`π := D.designQuotMap e he` of `DesignQuotient.lean`:

* `C := D.stage e 0` is compact, and every stage lies in `C`;
* `Yc := π '' C` is compact (continuous image of a compact set);
* `πc := restrictPiece π C : C → Yc` (the literal restriction of `Localization.lean`);
* `Ac := {x : C | (x : X) ∈ e '' (relPlane ∩ solidTorus 2)}`.

`DesignTree.nearHomeomorphismRel_core : NearHomeomorphismRel πc Ac`; hence `DesignTree.exists_homeomorph_core`
(an actual `h : C ≃ₜ Yc`, `ε`-close to `πc`, with `h x = πc x` on `Ac`) and `DesignTree.nonempty_homeomorph_core`.

Producer. The shrinking homeomorphisms of `D.shrinksInside_rel_stage` are the identity off a stage `T i ⊆ C` and keep
`T i` in itself. Such a homeomorphism `h` satisfies `x ∈ C ↔ h x ∈ C` (`mem_iff_mem_of_support`), so the same `h`
restricts to a homeomorphism of `C` (`Homeomorph.subtype`, whose inverse is the restriction of `h.symm`). The two
metric inequalities and the fixed set transport to the subtype metrics (`shrinkableRel_restrictPiece`); the compact
relative Bing criterion of `RelativeBing.lean` concludes (`nearHomeomorphismRel_restrictPiece`).

Not claimed: identification with an arbitrary Casson handle; Theorem 8.1; extension to all of a noncompact `X`
(the `IsClosedMap` and `SupportedIn` inputs of `Localization.lean` are not proved here).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function

section Restrict

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A homeomorphism that is the identity off `S ⊆ C` and keeps `S` in itself preserves `C` in both directions. -/
theorem mem_iff_mem_of_support {h : X ≃ₜ X} {S C : Set X} (hSC : S ⊆ C) (hsupp : ∀ x, x ∉ S → h x = x)
    (hmaps : ∀ x ∈ S, h x ∈ S) (x : X) : x ∈ C ↔ h x ∈ C := by
  constructor
  · intro hx
    by_cases hxS : x ∈ S
    · exact hSC (hmaps x hxS)
    · rw [hsupp x hxS]
      exact hx
  · intro hx
    by_contra hxC
    have hxS : x ∉ S := fun h' => hxC (hSC h')
    rw [hsupp x hxS] at hx
    exact hxC hx

theorem continuous_restrictPiece {π : X → Y} (hπ : Continuous π) (C : Set X) :
    Continuous (restrictPiece π C) :=
  (hπ.comp continuous_subtype_val).subtype_mk _

omit [MetricSpace X] [MetricSpace Y] in
theorem surjective_restrictPiece (π : X → Y) (C : Set X) : Surjective (restrictPiece π C) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- **Restricting a defining-sequence shrinking to a set containing all stages.** The shrinking homeomorphisms of
`ShrinksInside T A` restrict to homeomorphisms of `C` (identity off `T i ⊆ C`, `T i` kept in itself), and these
restrictions shrink `restrictPiece π C` relative to `{x : C | ↑x ∈ A}`. -/
theorem shrinkableRel_restrictPiece {π : X → Y} {T : ℕ → Set X} (hT : DefiningSequenceData π T)
    {A : Set X} (hsh : ShrinksInside T A) {C : Set X} (hTC : ∀ i, T i ⊆ C) :
    ShrinkableRel (restrictPiece π C) {x : C | (x : X) ∈ A} := by
  intro ε hε
  obtain ⟨i, hi⟩ := hT.small ε hε
  obtain ⟨j, h, hA, hsupp, hcomp, hsmall⟩ := hsh i ε hε
  have hmaps : ∀ x ∈ T i, h x ∈ T i := fun x hx => connectedComponentIn_subset _ _ (hcomp x hx)
  have hC : ∀ x, x ∈ C ↔ h x ∈ C := mem_iff_mem_of_support (hTC i) hsupp hmaps
  refine ⟨h.subtype hC, ?_, ?_, ?_⟩
  · intro x hx
    exact Subtype.ext (hA x hx)
  · intro x x' hxx'
    have hπx : π x = π x' := congrArg Subtype.val hxx'
    rw [Subtype.dist_eq]
    change dist (h x) (h x') < ε
    by_cases hx : (x : X) ∈ T j
    · exact hsmall x hx x' (hT.fibre_subset j x hx (show π x' = π x from hπx.symm))
    · rw [hT.singleton_of_notMem j x hx x' hπx.symm, dist_self]
      exact hε
  · intro x
    rw [Subtype.dist_eq]
    change dist (π x) (π (h x)) < ε
    by_cases hx : (x : X) ∈ T i
    · exact hi x hx (h x) (hcomp x hx)
    · rw [hsupp x hx, dist_self]
      exact hε

/-- **Compact core.** If moreover `C` is compact, the restriction is a relative near-homeomorphism onto `π '' C`
(no compactness of `X`). -/
theorem nearHomeomorphismRel_restrictPiece {π : X → Y} (hπ : Continuous π) {T : ℕ → Set X}
    (hT : DefiningSequenceData π T) {A : Set X} (hsh : ShrinksInside T A) {C : Set X} (hCc : IsCompact C)
    (hTC : ∀ i, T i ⊆ C) : NearHomeomorphismRel (restrictPiece π C) {x : C | (x : X) ∈ A} := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  have : CompactSpace (π '' C) := isCompact_iff_compactSpace.1 (hCc.image hπ)
  exact nearHomeomorphismRel_of_shrinkableRel (restrictPiece π C) (continuous_restrictPiece hπ C)
    (surjective_restrictPiece π C) (shrinkableRel_restrictPiece hT hsh hTC)

end Restrict

namespace Whitehead.DesignTree

variable (D : DesignTree) {X : Type*} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

/-- Every stage lies in the depth-zero stage. -/
theorem stage_subset_stage_zero (k : ℕ) : D.stage e k ⊆ D.stage e 0 := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih => exact (D.stage_succ_subset e k).trans ih

include he

/-- **CL-003-DESIGNCOMPACT.** On the compact core `C = D.stage e 0`, the literal restriction `C → π '' C` of the
actual design quotient map `π = D.designQuotMap e he` is a relative near-homeomorphism, relative to the points of
`C` in the root plane disk. -/
theorem nearHomeomorphismRel_core :
    NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) (D.stage e 0))
      {x : D.stage e 0 | (x : X) ∈ e '' (relPlane ∩ solidTorus 2)} :=
  nearHomeomorphismRel_restrictPiece (D.continuous_designQuotMap e he) (D.definingSequenceData_designQuotMap e he)
    (D.shrinksInside_rel_stage e he) (D.isCompact_stage e he 0) (D.stage_subset_stage_zero e)

/-- An actual homeomorphism of the compact core onto its image, `ε`-close to `πc` and equal to it on the root plane
disk. -/
theorem exists_homeomorph_core {ε : ℝ} (hε : 0 < ε) :
    ∃ h : D.stage e 0 ≃ₜ (D.designQuotMap e he '' D.stage e 0),
      (∀ x, dist (restrictPiece (D.designQuotMap e he) (D.stage e 0) x) (h x) < ε) ∧
      ∀ x : D.stage e 0, (x : X) ∈ e '' (relPlane ∩ solidTorus 2) →
        h x = restrictPiece (D.designQuotMap e he) (D.stage e 0) x :=
  D.nearHomeomorphismRel_core e he ε hε

/-- The compact core is homeomorphic to its image in the actual design quotient. -/
theorem nonempty_homeomorph_core : Nonempty (D.stage e 0 ≃ₜ (D.designQuotMap e he '' D.stage e 0)) :=
  let ⟨h, _⟩ := D.exists_homeomorph_core e he one_pos
  ⟨h⟩

end Whitehead.DesignTree

namespace Whitehead

/-- The model chart (identity of `Ambient`) satisfies the source condition. -/
theorem solidTorus_subset_refl_source : solidTorus 2 ⊆ (OpenPartialHomeomorph.refl Ambient).source :=
  fun _ _ => mem_univ _

/-- Nonvacuity: the model chart (identity of `Ambient`) and every uniform design tree. -/
theorem nearHomeomorphismRel_core_uniformTree_model (r : ℕ) (s : Fin r → Bool) :
    NearHomeomorphismRel
      (restrictPiece ((uniformTree r s).designQuotMap (OpenPartialHomeomorph.refl Ambient)
          solidTorus_subset_refl_source)
        ((uniformTree r s).stage (OpenPartialHomeomorph.refl Ambient) 0))
      {x : (uniformTree r s).stage (OpenPartialHomeomorph.refl Ambient) 0 |
        (x : Ambient) ∈ (OpenPartialHomeomorph.refl Ambient) '' (relPlane ∩ solidTorus 2)} :=
  (uniformTree r s).nearHomeomorphismRel_core _ solidTorus_subset_refl_source

end Whitehead

#print axioms Poincare4D.BingShrinking.shrinkableRel_restrictPiece
#print axioms Poincare4D.BingShrinking.nearHomeomorphismRel_restrictPiece
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.nearHomeomorphismRel_core
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.exists_homeomorph_core
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.nonempty_homeomorph_core
#print axioms Poincare4D.BingShrinking.Whitehead.nearHomeomorphismRel_core_uniformTree_model

end Poincare4D.BingShrinking
