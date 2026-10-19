import RelativeBing

/-!
# Shrinking a decomposition given by a defining sequence

Freedman 1982, §7, pp. 423–424 (Theorem 7.4, Addenda A, B, D): the nondegenerate elements of a
Whitehead decomposition are "the components of `⋂ T_i` where `T_i` is a finite disjoint union of solid
tori and `T_{i+1} ⊆ interior T_i`"; after the geometric input ("`T_{i+1}` may be shrunk small inside
`T_i`") the text concludes "Now the BSC (Theorem 7.1) applies". This file isolates that last step as an
abstract criterion. `DefiningSequenceData π T` records what is used of "`T` is a defining sequence for
the decomposition into fibres of `π`": every fibre meeting `T i` lies in one component of `T i`, fibres
not contained in `T i` are points, and the `π`-images of the components of `T i` become uniformly small.
`ShrinksInside T A` is the geometric input: for every stage `i` and `ε` some later stage `T j` can be
made `ε`-small componentwise by a homeomorphism supported in `T i`, preserving the components of `T i`
and fixing `A`. The conclusion is relative shrinkability, hence (`RelativeBing`) approximation by
homeomorphisms agreeing with `π` on `A`. The geometric input for solid tori (homotopy implies isotopy
for circles in 4-manifolds) is not part of this file.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- What is used of "`T` is a defining sequence for the decomposition into fibres of `π`". -/
structure DefiningSequenceData (π : X → Y) (T : ℕ → Set X) : Prop where
  /-- A fibre meeting `T i` lies in a single component of `T i`. -/
  fibre_subset : ∀ i, ∀ x ∈ T i, π ⁻¹' {π x} ⊆ connectedComponentIn (T i) x
  /-- Fibres not contained in `T i` are points. -/
  singleton_of_notMem : ∀ i, ∀ x, x ∉ T i → ∀ x', π x' = π x → x' = x
  /-- The `π`-images of the components of `T i` become uniformly small. -/
  small : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ x ∈ T i, ∀ x' ∈ connectedComponentIn (T i) x, dist (π x) (π x') < ε

/-- Bing's geometric input: for every stage `i` and `ε > 0`, some later stage `T j` can be made
`ε`-small componentwise by a homeomorphism supported in `T i`, preserving the components of `T i` and
fixing `A`. -/
def ShrinksInside (T : ℕ → Set X) (A : Set X) : Prop :=
  ∀ i, ∀ ε : ℝ, 0 < ε → ∃ j, ∃ h : X ≃ₜ X, (∀ x ∈ A, h x = x) ∧ (∀ x, x ∉ T i → h x = x) ∧
    (∀ x ∈ T i, h x ∈ connectedComponentIn (T i) x) ∧
    ∀ x ∈ T j, ∀ x' ∈ connectedComponentIn (T j) x, dist (h x) (h x') < ε

/-- **Freedman pp. 423–424, "Now the BSC applies".** A decomposition with a defining sequence whose
stages can be shrunk inside the previous ones is (relatively) shrinkable. -/
theorem shrinkableRel_of_definingSequence {π : X → Y} {T : ℕ → Set X}
    (hT : DefiningSequenceData π T) {A : Set X} (hsh : ShrinksInside T A) : ShrinkableRel π A := by
  intro ε hε
  obtain ⟨i, hi⟩ := hT.small ε hε
  obtain ⟨j, h, hA, hsupp, hcomp, hsmall⟩ := hsh i ε hε
  refine ⟨h, hA, ?_, ?_⟩
  · intro x x' hxx'
    by_cases hx : x ∈ T j
    · exact hsmall x hx x' (hT.fibre_subset j x hx (show π x' = π x from hxx'.symm))
    · rw [hT.singleton_of_notMem j x hx x' hxx'.symm, dist_self]
      exact hε
  · intro x
    by_cases hx : x ∈ T i
    · exact hi x hx (h x) (hcomp x hx)
    · rw [hsupp x hx, dist_self]
      exact hε

theorem shrinkable_of_definingSequence {π : X → Y} {T : ℕ → Set X}
    (hT : DefiningSequenceData π T) (hsh : ShrinksInside T ∅) : Shrinkable π :=
  (shrinkableRel_of_definingSequence hT hsh).shrinkable

/-- Nonvacuity: the identity with the empty defining sequence. -/
theorem definingSequenceData_id : DefiningSequenceData (id : X → X) (fun _ => (∅ : Set X)) where
  fibre_subset := fun _ x hx => absurd hx (notMem_empty x)
  singleton_of_notMem := fun _ _ _ _ h => h
  small := fun _ _ => ⟨0, fun x hx => absurd hx (notMem_empty x)⟩

theorem shrinksInside_empty (A : Set X) : ShrinksInside (fun _ => (∅ : Set X)) A :=
  fun _ _ _ => ⟨0, Homeomorph.refl X, fun _ _ => rfl, fun _ _ => rfl,
    fun x hx => absurd hx (notMem_empty x), fun x hx => absurd hx (notMem_empty x)⟩

variable [CompactSpace X] [CompactSpace Y]

theorem nearHomeomorphismRel_of_definingSequence {π : X → Y} (hπ : Continuous π)
    (hsurj : Surjective π) {T : ℕ → Set X} (hT : DefiningSequenceData π T) {A : Set X}
    (hsh : ShrinksInside T A) : NearHomeomorphismRel π A :=
  nearHomeomorphismRel_of_shrinkableRel π hπ hsurj (shrinkableRel_of_definingSequence hT hsh)

theorem nearHomeomorphism_of_definingSequence {π : X → Y} (hπ : Continuous π)
    (hsurj : Surjective π) {T : ℕ → Set X} (hT : DefiningSequenceData π T)
    (hsh : ShrinksInside T ∅) : NearHomeomorphism π :=
  nearHomeomorphism_of_shrinkable π hπ hsurj (shrinkable_of_definingSequence hT hsh)

end Poincare4D.BingShrinking

end
