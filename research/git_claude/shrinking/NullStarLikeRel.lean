import NullShrinkingRel
import FlatCellShrinking

/-!
# Theorem 7.2 relative to a closed set (compact form), and flat 4-cells

Freedman 1982, §8 (pp. 426–431). Steps 2 and 3 of the proof of Theorem 8.1 apply Theorem 7.2 to the
countable null families `{α₁(d_i)}` (flat 2-cells) and `{Q_i}` ("star-like" equivalent neighbourhoods),
and the section closes with "we have really proved the analogous relative boundary statement" (p. 431):
the approximating homeomorphisms agree with the quotient map on the attaching region `∂D² × D²`, on
which the decomposition map is injective. This file provides that relative form of Theorem 7.2: if every
nondegenerate fibre is star-like equivalent and disjoint from a closed set `A`, the quotient map is
approximable by homeomorphisms agreeing with it on `A` (`nearHomeomorphismRel_of_countableNull_of_starLike`).
The point is that the local shrinking homeomorphism of Lemma 7.1 is supported in an arbitrarily small
neighbourhood of the fibre (`FibreLocallyShrinkable`), so it can be chosen inside `Aᶜ`; singleton fibres,
including those on `A`, are handled by the identity. The flat 2-cell version is the Step 2 producer. Flat
4-cells (`IsFlatFourCell`, the type III element `D' × D'` of p. 426, "the smooth (with corners) 4-cell")
are star-like equivalent as well, which gives the final extension of §8's preliminary reduction
("its only nondegenerate preimage is cellular") relative to the attaching region
(`nearHomeomorphismRel_of_single_flatFourCell`).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

omit [MetricSpace Y] in
/-- A locally shrinkable fibre disjoint from the closed set `A` is locally shrinkable fixing `A`: shrink
inside `U ∩ Aᶜ`. -/
theorem FibreLocallyShrinkable.rel_of_disjoint {π : X → Y} {y : Y} (h : FibreLocallyShrinkable π y)
    {A : Set X} (hA : IsClosed A) (hdisj : Disjoint (π ⁻¹' {y}) A) :
    FibreLocallyShrinkableRel π y A := by
  intro ε hε U hU hfU
  obtain ⟨k, hsupp, hsmall, hmoved⟩ :=
    h ε hε (U ∩ Aᶜ) (hU.inter hA.isOpen_compl)
      (subset_inter hfU fun x hx => Set.disjoint_left.1 hdisj hx)
  exact ⟨k, fun x hx => hsupp x fun hxU => hxU.2 hx, fun x hx => hsupp x fun hxU => hx hxU.1,
    hsmall, hmoved⟩

omit [MetricSpace Y] in
/-- A fibre with at most one point is locally shrinkable fixing any set (take `h = id`). -/
theorem fibreLocallyShrinkableRel_of_subsingleton (π : X → Y) (y : Y)
    (hs : (π ⁻¹' {y}).Subsingleton) (A : Set X) : FibreLocallyShrinkableRel π y A := by
  intro ε hε U _ _
  refine ⟨Homeomorph.refl X, fun _ _ => by simp, fun _ _ => by simp, ?_, ?_⟩
  · intro x x' hx hx'
    have hxx : x = x' := hs hx hx'
    subst hxx
    simpa using hε
  · intro y' x₀ _ hne
    exact absurd (by simp) hne

/-- A flat 4-cell: the image of the closed unit ball under an open embedding of `ℝ⁴` (Freedman's type
III element `D' × D'`, p. 426). -/
def IsFlatFourCell {X : Type*} [TopologicalSpace X] (C : Set X) : Prop := IsFlatCellOf (univ : Set E4) C

/-- Flat 4-cells are "star-like" equivalent (the ball itself is star-like in polar coordinates). -/
theorem IsFlatFourCell.nonempty_starLikeChart {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsFlatFourCell C) : Nonempty (StarLikeChart C) :=
  IsFlatCellOf.nonempty_starLikeChart isClosed_univ (mem_univ _) (fun _ _ _ _ => mem_univ _) hC

section Main

variable (π : X → Y) (hπ : Continuous π) [CompactSpace X] [CompactSpace Y]

include hπ in
/-- **Freedman, Theorem 7.2, relative form (compact, constant `ε`).** If every nondegenerate fibre of a
countable-null decomposition is "star-like" equivalent and disjoint from the closed set `A`, the
decomposition is shrinkable by homeomorphisms fixing `A`. -/
theorem shrinkableRel_of_countableNull_of_starLike
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hstar : ∀ y, (π ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (π ⁻¹' {y})))
    {A : Set X} (hA : IsClosed A) (hdisj : ∀ y, (π ⁻¹' {y}).Nontrivial → Disjoint (π ⁻¹' {y}) A) :
    ShrinkableRel π A := by
  refine shrinkableRel_of_countableNull_of_locallyShrinkableRel π hπ hnull fun y => ?_
  by_cases hnt : (π ⁻¹' {y}).Nontrivial
  · obtain ⟨c⟩ := hstar y hnt
    exact (fibreLocallyShrinkable_of_starLikeChart hπ hnull y c).rel_of_disjoint hA (hdisj y hnt)
  · exact fibreLocallyShrinkableRel_of_subsingleton π y (Set.not_nontrivial_iff.1 hnt) A

include hπ in
/-- Theorem 7.2, relative form, with the relative Bing criterion: approximation by homeomorphisms
agreeing with the quotient map on `A` (the "relative boundary statement" of p. 431). -/
theorem nearHomeomorphismRel_of_countableNull_of_starLike (hsurj : Surjective π)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hstar : ∀ y, (π ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (π ⁻¹' {y})))
    {A : Set X} (hA : IsClosed A) (hdisj : ∀ y, (π ⁻¹' {y}).Nontrivial → Disjoint (π ⁻¹' {y}) A) :
    NearHomeomorphismRel π A :=
  nearHomeomorphismRel_of_shrinkableRel π hπ hsurj
    (shrinkableRel_of_countableNull_of_starLike π hπ hnull hstar hA hdisj)

include hπ in
/-- Step 2 of §8 (p. 427), relative form: a countable null family of flat 2-cells avoiding `A`. -/
theorem shrinkableRel_of_countableNull_of_flatTwoCells
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hflat : ∀ y, (π ⁻¹' {y}).Nontrivial → IsFlatTwoCell (π ⁻¹' {y}))
    {A : Set X} (hA : IsClosed A) (hdisj : ∀ y, (π ⁻¹' {y}).Nontrivial → Disjoint (π ⁻¹' {y}) A) :
    ShrinkableRel π A :=
  shrinkableRel_of_countableNull_of_starLike π hπ hnull
    (fun y hy => (hflat y hy).nonempty_starLikeChart) hA hdisj

include hπ in
theorem nearHomeomorphismRel_of_countableNull_of_flatTwoCells (hsurj : Surjective π)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hflat : ∀ y, (π ⁻¹' {y}).Nontrivial → IsFlatTwoCell (π ⁻¹' {y}))
    {A : Set X} (hA : IsClosed A) (hdisj : ∀ y, (π ⁻¹' {y}).Nontrivial → Disjoint (π ⁻¹' {y}) A) :
    NearHomeomorphismRel π A :=
  nearHomeomorphismRel_of_shrinkableRel π hπ hsurj
    (shrinkableRel_of_countableNull_of_flatTwoCells π hπ hnull hflat hA hdisj)

include hπ in
/-- The type III element of §8 (p. 426): a decomposition whose only nondegenerate element is a flat
4-cell disjoint from `A` is approximable by homeomorphisms agreeing with the quotient map on `A`
("its only nondegenerate preimage is cellular", relative to the attaching region). -/
theorem nearHomeomorphismRel_of_single_flatFourCell (hsurj : Surjective π) {y₀ : Y}
    (hcell : IsFlatFourCell (π ⁻¹' {y₀})) (hsing : ∀ y, y ≠ y₀ → (π ⁻¹' {y}).Subsingleton)
    {A : Set X} (hA : IsClosed A) (hdisj : Disjoint (π ⁻¹' {y₀}) A) : NearHomeomorphismRel π A := by
  refine nearHomeomorphismRel_of_countableNull_of_starLike π hπ hsurj ?_ ?_ hA ?_
  · intro δ hδ
    refine (Set.finite_singleton y₀).subset ?_
    rintro y ⟨x, x', hx, hx', hd⟩
    by_contra hy
    have hxx : x = x' := hsing y hy hx hx'
    subst hxx
    rw [dist_self] at hd
    exact absurd hd (not_le.2 hδ)
  · intro y hy
    by_cases h : y = y₀
    · subst h
      exact hcell.nonempty_starLikeChart
    · exact absurd hy (Set.not_nontrivial_iff.2 (hsing y h))
  · intro y hy
    by_cases h : y = y₀
    · subst h
      exact hdisj
    · exact absurd hy (Set.not_nontrivial_iff.2 (hsing y h))

end Main

end Poincare4D.BingShrinking

end
