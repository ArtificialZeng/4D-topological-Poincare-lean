import BingShrinking
import Poincare4D.SingularFiltration

/-!
# Countable-null decompositions with locally shrinkable elements are shrinkable

Freedman 1982, §7, printed pp. 417–418: *"any decomposition which is countable-null and whose
elements satisfy Lemma 7.1 is shrinkable"*. This file proves that combinatorial half of Theorem 7.2
in the compact, constant-`ε` setting of `BingShrinking`.

A decomposition is encoded by a continuous surjection `π : X → Y` of compact metric spaces (its point
inverses are the elements). It is *countable-null* when for every `δ > 0` only finitely many values
have fibres of diameter `≥ δ` (`Poincare4D.LargeFiberValues π δ` finite — the formulation already used
by the project's countable-null sphere shrinking). A fibre `π ⁻¹' {y}` is *locally shrinkable*
(the conclusion of Freedman's Lemma 7.1) when for every `ε > 0` and every open `U ⊇ π ⁻¹' {y}` there is a
self-homeomorphism `h` of `X` supported in `U` making the fibre `ε`-small, such that every fibre meeting
the support of `h` becomes `ε`-small.

Main result: `shrinkable_of_countableNull_of_locallyShrinkable`. Because `ε` is constant, only the
finitely many large fibres have to be shrunk; they are separated by saturated open sets
`π ⁻¹' (ball y r)` with pairwise disjoint balls of radius `r ≤ ε/4`, and the finitely many shrinking
homeomorphisms are composed. Together with `nearHomeomorphism_iff_shrinkable` this gives: a countable-null
decomposition with locally shrinkable elements has an ABH quotient map. The geometric input — that
"star-like"-equivalent sets (in particular flat cells) are locally shrinkable, Lemma 7.1 proper — is the
next batch.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The conclusion of Freedman's Lemma 7.1 for the fibre over `y`: it can be shrunk inside any
neighbourhood by a self-homeomorphism supported there, and every fibre meeting the support of that
homeomorphism becomes `ε`-small as well. -/
def FibreLocallyShrinkable (π : X → Y) (y : Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → π ⁻¹' {y} ⊆ U →
    ∃ h : X ≃ₜ X,
      (∀ x, x ∉ U → h x = x) ∧
      (∀ x x', π x = y → π x' = y → dist (h x) (h x') < ε) ∧
      (∀ y' x₀, π x₀ = y' → h x₀ ≠ x₀ →
        ∀ x x', π x = y' → π x' = y' → dist (h x) (h x') < ε)

/-- A self-homeomorphism that is the identity outside `U` maps `U` into itself. -/
theorem Homeomorph.mem_of_eqOn_compl (h : X ≃ₜ X) {U : Set X} (hsupp : ∀ x, x ∉ U → h x = x)
    {x : X} (hx : x ∈ U) : h x ∈ U := by
  by_contra hxU
  have h1 : h (h x) = h x := hsupp _ hxU
  have h2 : h x = x := h.injective h1
  rw [h2] at hxU
  exact hxU hx

/-- Finitely many points of a metric space are uniformly separated. -/
theorem Finset.exists_pos_separation (s : Finset Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → δ ≤ dist y y' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun y hy => absurd hy (Finset.notMem_empty y)⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ, hsep⟩ := ih
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      refine ⟨δ, hδ, ?_⟩
      intro y hy y' hy' hne
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hy hy'
      exact absurd (hy.trans hy'.symm) hne
    · obtain ⟨b, hb, hbmin⟩ := s.exists_min_image (fun y => dist a y) hs
      have hab : 0 < dist a b := dist_pos.2 (fun h => ha (h ▸ hb))
      refine ⟨min δ (dist a b), lt_min hδ hab, ?_⟩
      intro y hy y' hy' hne
      simp only [Finset.mem_insert] at hy hy'
      rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
      · exact absurd rfl hne
      · exact (min_le_right _ _).trans (hbmin y' hy')
      · exact (min_le_right _ _).trans ((hbmin y hy).trans_eq (dist_comm _ _))
      · exact (min_le_left _ _).trans (hsep y hy y' hy' hne)

section Main

variable (π : X → Y) (hπ : Continuous π)

/-- The saturated open neighbourhood `π ⁻¹' (ball y r)` of the fibre over `y`. -/
def satNbhd (y : Y) (r : ℝ) : Set X := π ⁻¹' ball y r

omit [MetricSpace X] in
theorem fibre_subset_satNbhd (y : Y) {r : ℝ} (hr : 0 < r) : π ⁻¹' {y} ⊆ satNbhd π y r := by
  intro x hx
  simp only [mem_preimage, mem_singleton_iff] at hx
  simp only [satNbhd, mem_preimage, mem_ball, hx, dist_self, hr]

omit [MetricSpace X] in
theorem fibre_subset_or_disjoint (y y' : Y) (r : ℝ) :
    π ⁻¹' {y'} ⊆ satNbhd π y r ∨ Disjoint (π ⁻¹' {y'}) (satNbhd π y r) := by
  by_cases hy : y' ∈ ball y r
  · left
    intro x hx
    simp only [mem_preimage, mem_singleton_iff] at hx
    simp only [satNbhd, mem_preimage, hx, hy]
  · right
    rw [disjoint_left]
    intro x hx hxU
    simp only [mem_preimage, mem_singleton_iff] at hx
    simp only [satNbhd, mem_preimage, hx] at hxU
    exact hy hxU

omit [MetricSpace X] in
theorem satNbhd_disjoint {y y' : Y} {r : ℝ} (hsep : 2 * r ≤ dist y y') :
    Disjoint (satNbhd π y r) (satNbhd π y' r) := by
  rw [disjoint_left]
  intro x hx hx'
  simp only [satNbhd, mem_preimage, mem_ball] at hx hx'
  have := dist_triangle y (π x) y'
  rw [dist_comm y (π x)] at this
  linarith

/-- The invariant of the finite induction: `k` is supported in the saturated neighbourhoods of the
values in `S`, preserves each of them, has made their fibres `ε`-small, and keeps every fibre of a
non-large value `ε`-small. -/
def Good (ε r : ℝ) (L : Set Y) (S : Finset Y) (k : X ≃ₜ X) : Prop :=
  (∀ x, (∀ y ∈ S, x ∉ satNbhd π y r) → k x = x) ∧
  (∀ y ∈ S, ∀ x, x ∈ satNbhd π y r → k x ∈ satNbhd π y r) ∧
  (∀ y ∈ S, ∀ x x', π x = y → π x' = y → dist (k x) (k x') < ε) ∧
  (∀ y', y' ∉ L → ∀ x x', π x = y' → π x' = y' → dist (k x) (k x') < ε)

include hπ in
theorem good_insert [DecidableEq Y] {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {L : Set Y} (hL : L.Finite)
    (hsep : ∀ y ∈ hL.toFinset, ∀ y' ∈ hL.toFinset, y ≠ y' → 2 * r ≤ dist y y')
    (hloc : ∀ y, FibreLocallyShrinkable π y)
    {S : Finset Y} (hS : S ⊆ hL.toFinset) {y : Y} (hyL : y ∈ hL.toFinset) (hyS : y ∉ S)
    {k : X ≃ₜ X} (hk : Good π ε r L S k) :
    ∃ k' : X ≃ₜ X, Good π ε r L (insert y S) k' := by
  obtain ⟨hk₁, hk₂, hk₃, hk₄⟩ := hk
  have hUopen : IsOpen (satNbhd π y r) := isOpen_ball.preimage hπ
  obtain ⟨h, hsupp, hshrink, hmeets⟩ :=
    hloc y ε hε (satNbhd π y r) hUopen (fibre_subset_satNbhd π y hr)
  -- the new neighbourhood is disjoint from the old ones
  have hdisj : ∀ y' ∈ S, Disjoint (satNbhd π y r) (satNbhd π y' r) := by
    intro y' hy'
    have hne : y ≠ y' := fun h => hyS (h ▸ hy')
    exact satNbhd_disjoint π (hsep y hyL y' (hS hy') hne)
  -- points of the new neighbourhood are fixed by `k`
  have hkfix : ∀ x, x ∈ satNbhd π y r → k x = x := by
    intro x hx
    apply hk₁
    intro y' hy'
    exact (disjoint_left.1 (hdisj y' hy')) hx
  -- points of an old neighbourhood stay outside the new one, hence are fixed by `h`
  have hhfix : ∀ y' ∈ S, ∀ x, x ∈ satNbhd π y' r → h (k x) = k x := by
    intro y' hy' x hx
    apply hsupp
    exact (disjoint_right.1 (hdisj y' hy')) (hk₂ y' hy' x hx)
  refine ⟨k.trans h, ?_, ?_, ?_, ?_⟩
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
    -- case analysis on the position of the saturated fibre of `y''`
    rcases fibre_subset_or_disjoint π y y'' r with hin | hout
    · -- the fibre lies in the new neighbourhood, where `k` is the identity
      rw [hkfix x (hin hxF), hkfix x' (hin hx'F)]
      by_cases hmoved : ∃ x₀, π x₀ = y'' ∧ h x₀ ≠ x₀
      · obtain ⟨x₀, hx₀, hmv⟩ := hmoved
        exact hmeets y'' x₀ hx₀ hmv x x' hx hx'
      · push Not at hmoved
        rw [hmoved x hx, hmoved x' hx']
        have := hk₄ y'' hy'' x x' hx hx'
        rwa [hkfix x (hin hxF), hkfix x' (hin hx'F)] at this
    · -- the fibre misses the new neighbourhood: `h` fixes the images under `k`
      have hkx : k x ∉ satNbhd π y r := by
        intro hmem
        -- `k x` lies in some old neighbourhood or is `x` itself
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

include hπ in
theorem exists_good {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {L : Set Y} (hL : L.Finite)
    (hLdef : ∀ y, y ∉ L → ∀ x x', π x = y → π x' = y → dist x x' < ε)
    (hsep : ∀ y ∈ hL.toFinset, ∀ y' ∈ hL.toFinset, y ≠ y' → 2 * r ≤ dist y y')
    (hloc : ∀ y, FibreLocallyShrinkable π y) :
    ∃ k : X ≃ₜ X, Good π ε r L hL.toFinset k := by
  classical
  suffices H : ∀ S : Finset Y, S ⊆ hL.toFinset → ∃ k : X ≃ₜ X, Good π ε r L S k from
    H _ (subset_refl _)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨Homeomorph.refl X, ?_, ?_, ?_, ?_⟩
    · intro x _; rfl
    · intro y hy; exact absurd hy (Finset.notMem_empty y)
    · intro y hy; exact absurd hy (Finset.notMem_empty y)
    · intro y' hy' x x' hx hx'
      simpa using hLdef y' hy' x x' hx hx'
  | insert y S hyS ih =>
    intro hsub
    have hS : S ⊆ hL.toFinset := fun z hz => hsub (Finset.mem_insert_of_mem hz)
    have hyL : y ∈ hL.toFinset := hsub (Finset.mem_insert_self _ _)
    obtain ⟨k, hk⟩ := ih hS
    exact good_insert π hπ hε hr hL hsep hloc hS hyL hyS hk

include hπ in
/-- **Freedman p. 418 (compact form).** A countable-null decomposition all of whose elements are
locally shrinkable is shrinkable. -/
theorem shrinkable_of_countableNull_of_locallyShrinkable [CompactSpace X] [CompactSpace Y]
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hloc : ∀ y, FibreLocallyShrinkable π y) : Shrinkable π := by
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
  obtain ⟨k, hk₁, hk₂, hk₃, hk₄⟩ := exists_good π hπ hε hrpos hL hLdef hsep hloc
  refine ⟨k, ?_, ?_⟩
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
/-- Consequence with the Bing criterion: a countable-null decomposition of a compact metric space
with locally shrinkable elements has a quotient map approximable by homeomorphisms. -/
theorem nearHomeomorphism_of_countableNull_of_locallyShrinkable [CompactSpace X] [CompactSpace Y]
    (hsurj : Surjective π)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hloc : ∀ y, FibreLocallyShrinkable π y) : NearHomeomorphism π :=
  nearHomeomorphism_of_shrinkable π hπ hsurj
    (shrinkable_of_countableNull_of_locallyShrinkable π hπ hnull hloc)

omit [MetricSpace Y] in
/-- Nonvacuity of `FibreLocallyShrinkable`: for an injective `π` every fibre is a point and `h = id`
works. -/
theorem fibreLocallyShrinkable_of_injective (hinj : Injective π) (y : Y) :
    FibreLocallyShrinkable π y := by
  intro ε hε U _ _
  refine ⟨Homeomorph.refl X, fun _ _ => by simp, ?_, ?_⟩
  · intro x x' hx hx'
    have hxx : x = x' := hinj (hx.trans hx'.symm)
    subst hxx
    simpa using hε
  · intro y' x₀ _ hne
    exact absurd (by simp) hne

omit [MetricSpace Y] in
/-- Nonvacuity of the countable-null hypothesis: an injective map has no large fibres. -/
theorem largeFiberValues_eq_empty_of_injective (hinj : Injective π) {δ : ℝ} (hδ : 0 < δ) :
    LargeFiberValues π δ = ∅ := by
  ext y
  refine ⟨fun hy => ?_, fun h => h.elim⟩
  obtain ⟨x, x', hx, hx', hd⟩ := hy
  have hxx : x = x' := hinj (hx.trans hx'.symm)
  subst hxx
  rw [dist_self] at hd
  exact absurd hd (not_le.2 hδ)

end Main

end Poincare4D.BingShrinking

end
