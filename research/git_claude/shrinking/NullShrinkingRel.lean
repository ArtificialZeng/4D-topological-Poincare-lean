import NullShrinking
import RelativeBing

/-!
# Relative version of "countable-null + Lemma 7.1 ⇒ shrinkable"

Relative companion of `NullShrinking` (Freedman 1982, p. 418: a countable null collection of
star-like-equivalent elements is shrinkable). This file adds a fixed set `A`: if every fibre is locally
shrinkable by homeomorphisms fixing `A` (`FibreLocallyShrinkableRel`), the decomposition is relatively
shrinkable (`ShrinkableRel`), hence (`RelativeBing`) approximable by homeomorphisms agreeing with the
quotient map on `A`. The finite induction of `NullShrinking` is repeated with the explicit composite
`k.trans h`, which fixes `A` when both factors do.

Attribution (corrected after Codex's specification review of CL-003-RELNULL, 2026-10-18): the
hypothesis `hnull` allows only countably many nondegenerate fibres (their values are the countable
union of the finite sets `LargeFiberValues π (1/(n+1))`), so this theorem does **not** cover Lemma 8.1
(p. 427), whose subdecomposition `S` consists of Cantor-many generalized Whitehead continua meeting
`d` (p. 425). Lemma 8.1 is routed through `nearHomeomorphismRel_of_definingSequence`
(`DefiningSequence.lean`), with `A` the disk `d` together with a closed neighbourhood of `∂d`. The
present theorem is kept as the relative form of the merged CL-003-NULL theorem; no step of Freedman's
text is currently registered as depending on it.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Lemma 7.1's conclusion for the fibre over `y`, with the shrinking homeomorphism fixing `A`. -/
def FibreLocallyShrinkableRel (π : X → Y) (y : Y) (A : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → π ⁻¹' {y} ⊆ U →
    ∃ h : X ≃ₜ X, (∀ x ∈ A, h x = x) ∧
      (∀ x, x ∉ U → h x = x) ∧
      (∀ x x', π x = y → π x' = y → dist (h x) (h x') < ε) ∧
      (∀ y' x₀, π x₀ = y' → h x₀ ≠ x₀ →
        ∀ x x', π x = y' → π x' = y' → dist (h x) (h x') < ε)

omit [MetricSpace Y] in
theorem FibreLocallyShrinkableRel.fibreLocallyShrinkable {π : X → Y} {y : Y} {A : Set X}
    (h : FibreLocallyShrinkableRel π y A) : FibreLocallyShrinkable π y :=
  fun ε hε U hU hTU => let ⟨h, _, h1, h2, h3⟩ := h ε hε U hU hTU; ⟨h, h1, h2, h3⟩

section Main

variable (π : X → Y) (hπ : Continuous π)

/-- The induction step of `NullShrinking.good_insert` with an explicit shrinking homeomorphism `h`
for the fibre over `y`: the composite `k.trans h` is `Good` for `insert y S`. -/
theorem good_trans [DecidableEq Y] {ε r : ℝ} (hr : 0 < r) {L : Set Y} (hL : L.Finite)
    (hsep : ∀ y ∈ hL.toFinset, ∀ y' ∈ hL.toFinset, y ≠ y' → 2 * r ≤ dist y y')
    {S : Finset Y} (hS : S ⊆ hL.toFinset) {y : Y} (hyL : y ∈ hL.toFinset) (hyS : y ∉ S)
    {k : X ≃ₜ X} (hk : Good π ε r L S k) {h : X ≃ₜ X}
    (hsupp : ∀ x, x ∉ satNbhd π y r → h x = x)
    (hshrink : ∀ x x', π x = y → π x' = y → dist (h x) (h x') < ε)
    (hmeets : ∀ y' x₀, π x₀ = y' → h x₀ ≠ x₀ →
      ∀ x x', π x = y' → π x' = y' → dist (h x) (h x') < ε) :
    Good π ε r L (insert y S) (k.trans h) := by
  obtain ⟨hk₁, hk₂, hk₃, hk₄⟩ := hk
  have hdisj : ∀ y' ∈ S, Disjoint (satNbhd π y r) (satNbhd π y' r) := by
    intro y' hy'
    have hne : y ≠ y' := fun h => hyS (h ▸ hy')
    exact satNbhd_disjoint π (hsep y hyL y' (hS hy') hne)
  have hkfix : ∀ x, x ∈ satNbhd π y r → k x = x := by
    intro x hx
    apply hk₁
    intro y' hy'
    exact (disjoint_left.1 (hdisj y' hy')) hx
  have hhfix : ∀ y' ∈ S, ∀ x, x ∈ satNbhd π y' r → h (k x) = k x := by
    intro y' hy' x hx
    apply hsupp
    exact (disjoint_right.1 (hdisj y' hy')) (hk₂ y' hy' x hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxy : x ∉ satNbhd π y r := hx y (Finset.mem_insert_self _ _)
    have hxS : ∀ y' ∈ S, x ∉ satNbhd π y' r := fun y' hy' => hx y' (Finset.mem_insert_of_mem hy')
    simp only [Homeomorph.trans_apply]
    rw [hk₁ x hxS]
    exact hsupp x hxy
  · intro y' hy' x hx
    simp only [Homeomorph.trans_apply]
    rcases Finset.mem_insert.1 hy' with rfl | hy'
    · rw [hkfix x hx]
      exact Homeomorph.mem_of_eqOn_compl h hsupp hx
    · rw [hhfix y' hy' x hx]
      exact hk₂ y' hy' x hx
  · intro y' hy' x x' hx hx'
    simp only [Homeomorph.trans_apply]
    rcases Finset.mem_insert.1 hy' with rfl | hy'
    · have hxU : x ∈ satNbhd π y' r := fibre_subset_satNbhd π y' hr (by simpa using hx)
      have hx'U : x' ∈ satNbhd π y' r := fibre_subset_satNbhd π y' hr (by simpa using hx')
      rw [hkfix x hxU, hkfix x' hx'U]
      exact hshrink x x' hx hx'
    · have hxU : x ∈ satNbhd π y' r := fibre_subset_satNbhd π y' hr (by simpa using hx)
      have hx'U : x' ∈ satNbhd π y' r := fibre_subset_satNbhd π y' hr (by simpa using hx')
      rw [hhfix y' hy' x hxU, hhfix y' hy' x' hx'U]
      exact hk₃ y' hy' x x' hx hx'
  · intro y'' hy'' x x' hx hx'
    simp only [Homeomorph.trans_apply]
    have hxF : x ∈ π ⁻¹' {y''} := by simpa using hx
    have hx'F : x' ∈ π ⁻¹' {y''} := by simpa using hx'
    rcases fibre_subset_or_disjoint π y y'' r with hin | hout
    · rw [hkfix x (hin hxF), hkfix x' (hin hx'F)]
      by_cases hmoved : ∃ x₀, π x₀ = y'' ∧ h x₀ ≠ x₀
      · obtain ⟨x₀, hx₀, hmv⟩ := hmoved
        exact hmeets y'' x₀ hx₀ hmv x x' hx hx'
      · push Not at hmoved
        rw [hmoved x hx, hmoved x' hx']
        have := hk₄ y'' hy'' x x' hx hx'
        rwa [hkfix x (hin hxF), hkfix x' (hin hx'F)] at this
    · have hkx : k x ∉ satNbhd π y r := by
        intro hmem
        by_cases hxS : ∃ y' ∈ S, x ∈ satNbhd π y' r
        · obtain ⟨y', hy', hxU⟩ := hxS
          exact (disjoint_right.1 (hdisj y' hy')) (hk₂ y' hy' x hxU) hmem
        · push Not at hxS
          rw [hk₁ x hxS] at hmem
          exact (disjoint_left.1 hout) hxF hmem
      have hkx' : k x' ∉ satNbhd π y r := by
        intro hmem
        by_cases hxS : ∃ y' ∈ S, x' ∈ satNbhd π y' r
        · obtain ⟨y', hy', hxU⟩ := hxS
          exact (disjoint_right.1 (hdisj y' hy')) (hk₂ y' hy' x' hxU) hmem
        · push Not at hxS
          rw [hk₁ x' hxS] at hmem
          exact (disjoint_left.1 hout) hx'F hmem
      rw [hsupp _ hkx, hsupp _ hkx']
      exact hk₄ y'' hy'' x x' hx hx'

/-- `Good` together with "fixes `A`". -/
def GoodRel (ε r : ℝ) (L : Set Y) (S : Finset Y) (A : Set X) (k : X ≃ₜ X) : Prop :=
  Good π ε r L S k ∧ ∀ x ∈ A, k x = x

include hπ in
theorem exists_goodRel {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {L : Set Y} (hL : L.Finite)
    (hLdef : ∀ y, y ∉ L → ∀ x x', π x = y → π x' = y → dist x x' < ε)
    (hsep : ∀ y ∈ hL.toFinset, ∀ y' ∈ hL.toFinset, y ≠ y' → 2 * r ≤ dist y y')
    {A : Set X} (hloc : ∀ y, FibreLocallyShrinkableRel π y A) :
    ∃ k : X ≃ₜ X, GoodRel π ε r L hL.toFinset A k := by
  classical
  suffices H : ∀ S : Finset Y, S ⊆ hL.toFinset → ∃ k : X ≃ₜ X, GoodRel π ε r L S A k from
    H _ (subset_refl _)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨Homeomorph.refl X, ⟨?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
    · intro x _; rfl
    · intro y hy; exact absurd hy (Finset.notMem_empty y)
    · intro y hy; exact absurd hy (Finset.notMem_empty y)
    · intro y' hy' x x' hx hx'
      simpa using hLdef y' hy' x x' hx hx'
  | insert y S hyS ih =>
    intro hsub
    have hS : S ⊆ hL.toFinset := fun z hz => hsub (Finset.mem_insert_of_mem hz)
    have hyL : y ∈ hL.toFinset := hsub (Finset.mem_insert_self _ _)
    obtain ⟨k, hk, hkA⟩ := ih hS
    have hUopen : IsOpen (satNbhd π y r) := isOpen_ball.preimage hπ
    obtain ⟨h, hA, hsupp, hshrink, hmeets⟩ :=
      hloc y ε hε (satNbhd π y r) hUopen (fibre_subset_satNbhd π y hr)
    refine ⟨k.trans h, good_trans π hr hL hsep hS hyL hyS hk hsupp hshrink hmeets, ?_⟩
    intro x hx
    simp only [Homeomorph.trans_apply]
    rw [hkA x hx, hA x hx]

include hπ in
/-- **Freedman p. 418 / p. 427, relative compact form.** A countable-null decomposition all of
whose elements are locally shrinkable by homeomorphisms fixing `A` is relatively shrinkable. -/
theorem shrinkableRel_of_countableNull_of_locallyShrinkableRel [CompactSpace X] [CompactSpace Y]
    {A : Set X} (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hloc : ∀ y, FibreLocallyShrinkableRel π y A) : ShrinkableRel π A := by
  classical
  intro ε hε
  have hL : (LargeFiberValues π ε).Finite := hnull ε hε
  have hLdef : ∀ y, y ∉ LargeFiberValues π ε → ∀ x x', π x = y → π x' = y → dist x x' < ε := by
    intro y hy x x' hx hx'
    by_contra hge
    exact hy ⟨x, x', hx, hx', not_lt.1 hge⟩
  obtain ⟨δ, hδ, hδsep⟩ := Finset.exists_pos_separation hL.toFinset
  set r := min (ε / 4) (δ / 2) with hr
  have hrpos : 0 < r := lt_min (by positivity) (by positivity)
  have hr1 : r ≤ ε / 4 := min_le_left _ _
  have hr2 : r ≤ δ / 2 := min_le_right _ _
  have hsep : ∀ y ∈ hL.toFinset, ∀ y' ∈ hL.toFinset, y ≠ y' → 2 * r ≤ dist y y' := by
    intro y hy y' hy' hne
    have := hδsep y hy y' hy' hne
    linarith
  obtain ⟨k, ⟨hk₁, hk₂, hk₃, hk₄⟩, hkA⟩ := exists_goodRel π hπ hε hrpos hL hLdef hsep hloc
  refine ⟨k, hkA, ?_, ?_⟩
  · intro x x' hxx'
    by_cases hy : π x ∈ LargeFiberValues π ε
    · exact hk₃ (π x) (hL.mem_toFinset.2 hy) x x' rfl hxx'.symm
    · exact hk₄ (π x) hy x x' rfl hxx'.symm
  · intro x
    by_cases hx : ∃ y ∈ hL.toFinset, x ∈ satNbhd π y r
    · obtain ⟨y, hy, hxU⟩ := hx
      have hkx : k x ∈ satNbhd π y r := hk₂ y hy x hxU
      simp only [satNbhd, mem_preimage, mem_ball] at hxU hkx
      calc dist (π x) (π (k x)) ≤ dist (π x) y + dist y (π (k x)) := dist_triangle _ _ _
        _ < r + r := by rw [dist_comm y]; exact add_lt_add hxU hkx
        _ ≤ ε / 2 := by linarith
        _ < ε := by linarith
    · push Not at hx
      rw [hk₁ x hx, dist_self]
      exact hε

include hπ in
/-- With the relative Bing criterion: the quotient map is approximable by homeomorphisms agreeing
with it on `A`. -/
theorem nearHomeomorphismRel_of_countableNull_of_locallyShrinkableRel [CompactSpace X]
    [CompactSpace Y] {A : Set X} (hsurj : Surjective π)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hloc : ∀ y, FibreLocallyShrinkableRel π y A) : NearHomeomorphismRel π A :=
  nearHomeomorphismRel_of_shrinkableRel π hπ hsurj
    (shrinkableRel_of_countableNull_of_locallyShrinkableRel π hπ hnull hloc)

end Main

end Poincare4D.BingShrinking

end
