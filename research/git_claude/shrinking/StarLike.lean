import MetricCone
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# "Star-like" sets in the cone (Freedman §7, p. 417)

A subset of the cone `C(Z)` is "star-like" when it has the polar representation
`{(z,t) | 0 ≤ t ≤ q z}` for an upper semicontinuous `q : Z → [0,∞)`. We define the closed stars
`closedStar r = {radius ≤ r}` and open stars `openStar r = {radius < r}` for arbitrary radius functions
and prove the one geometric fact Freedman uses without comment ("`k(T)` has a neighbourhood base
consisting of such star-like sets" with *continuous* radius functions, p. 418): every open set
containing a star-like set contains a closed star with continuous radius function strictly above `q`
(`exists_continuous_radius`). The proof inserts a continuous function between the upper
semicontinuous `q` and the "exit radius" of the open set using a partition of unity
(`exists_continuous_forall_mem_convex_of_local_const`).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Filter
open Cone

variable {Z : Type*}

/-- The closed star `{w | radius w ≤ r (direction w)}` with radius function `r`. -/
def closedStar (r : Z → ℝ) : Set (Cone Z) := Cone.mk '' {p | p.2 ≤ r p.1}

/-- The open star `{w | radius w < r (direction w)}`. -/
def openStar (r : Z → ℝ) : Set (Cone Z) := Cone.mk '' {p | p.2 < r p.1}

/-- Freedman's "star-like" set with upper semicontinuous radius `q` (p. 417) is the closed star. -/
abbrev starLike (q : Z → ℝ) : Set (Cone Z) := closedStar q

theorem mk_mem_closedStar {r : Z → ℝ} {p : Z × ℝ} (h : p.2 ≤ r p.1) : Cone.mk p ∈ closedStar r :=
  ⟨p, h, rfl⟩

theorem mk_mem_openStar {r : Z → ℝ} {p : Z × ℝ} (h : p.2 < r p.1) : Cone.mk p ∈ openStar r :=
  ⟨p, h, rfl⟩

theorem mem_closedStar_mk {r : Z → ℝ} (hr : ∀ z, 0 ≤ r z) {p : Z × ℝ} :
    Cone.mk p ∈ closedStar r ↔ p.2 ≤ r p.1 := by
  refine ⟨?_, mk_mem_closedStar⟩
  rintro ⟨p', hp', hpp⟩
  rcases mk_eq_mk.1 hpp with rfl | ⟨h1, h2⟩
  · exact hp'
  · exact h2.trans (hr _)

theorem mem_openStar_mk {r : Z → ℝ} (hr : ∀ z, 0 < r z) {p : Z × ℝ} :
    Cone.mk p ∈ openStar r ↔ p.2 < r p.1 := by
  refine ⟨?_, mk_mem_openStar⟩
  rintro ⟨p', hp', hpp⟩
  rcases mk_eq_mk.1 hpp with rfl | ⟨h1, h2⟩
  · exact hp'
  · exact h2.trans_lt (hr _)

theorem preimage_openStar {r : Z → ℝ} (hr : ∀ z, 0 < r z) :
    Cone.mk ⁻¹' openStar r = {p : Z × ℝ | p.2 < r p.1} := by
  ext p; exact mem_openStar_mk hr

theorem preimage_closedStar {r : Z → ℝ} (hr : ∀ z, 0 ≤ r z) :
    Cone.mk ⁻¹' closedStar r = {p : Z × ℝ | p.2 ≤ r p.1} := by
  ext p; exact mem_closedStar_mk hr

theorem isOpen_openStar [TopologicalSpace Z] {r : Z → ℝ} (hrc : Continuous r) (hr : ∀ z, 0 < r z) :
    IsOpen (openStar r) := by
  rw [Cone.isOpen_iff, preimage_openStar hr]
  exact isOpen_lt continuous_snd (hrc.comp continuous_fst)

theorem openStar_subset_closedStar (r : Z → ℝ) : openStar r ⊆ closedStar r := by
  rintro w ⟨p, hp, rfl⟩; exact mk_mem_closedStar hp.le

theorem closedStar_subset_openStar {r r' : Z → ℝ} (h : ∀ z, r z < r' z) :
    closedStar r ⊆ openStar r' := by
  rintro w ⟨p, hp, rfl⟩; exact mk_mem_openStar (hp.trans_lt (h _))

theorem closedStar_mono {r r' : Z → ℝ} (h : ∀ z, r z ≤ r' z) : closedStar r ⊆ closedStar r' := by
  rintro w ⟨p, hp, rfl⟩; exact mk_mem_closedStar (hp.trans (h _))

theorem openStar_mono {r r' : Z → ℝ} (h : ∀ z, r z ≤ r' z) : openStar r ⊆ openStar r' := by
  rintro w ⟨p, hp, rfl⟩; exact mk_mem_openStar (hp.trans_le (h _))

/-- Points of an open star in polar form. -/
theorem exists_rep_of_mem_openStar {r : Z → ℝ} (hr : ∀ z, 0 < r z) {w : Cone Z}
    (hw : w ∈ openStar r) : ∃ z, w = Cone.mk (z, radius w) ∧ radius w < r z := by
  obtain ⟨p, hp, rfl⟩ := hw
  refine ⟨p.1, ?_, ?_⟩
  · rcases le_or_gt p.2 0 with h | h
    · exact mk_eq_mk_of_nonpos h (by simp [max_eq_right h])
    · simp [max_eq_left h.le]
  · rw [radius_mk]; exact max_lt hp (hr _)

theorem exists_rep_of_mem_closedStar {r : Z → ℝ} (hr : ∀ z, 0 ≤ r z) {w : Cone Z}
    (hw : w ∈ closedStar r) : ∃ z, w = Cone.mk (z, radius w) ∧ radius w ≤ r z := by
  obtain ⟨p, hp, rfl⟩ := hw
  refine ⟨p.1, ?_, ?_⟩
  · rcases le_or_gt p.2 0 with h | h
    · exact mk_eq_mk_of_nonpos h (by simp [max_eq_right h])
    · simp [max_eq_left h.le]
  · rw [radius_mk]; exact max_le hp (hr _)

/-- Constant-radius open stars are the balls about the cone point. -/
theorem mem_openStar_const {c : ℝ} (hc : 0 < c) {w : Cone Z} :
    w ∈ openStar (fun _ => c) ↔ radius w < c := by
  induction w using Cone.ind with
  | h p =>
    rw [mem_openStar_mk (fun _ => hc), radius_mk]
    constructor
    · intro h; exact max_lt h hc
    · intro h; exact (le_max_left _ _).trans_lt h

theorem mem_closedStar_const {c : ℝ} (hc : 0 ≤ c) {w : Cone Z} :
    w ∈ closedStar (fun _ => c) ↔ radius w ≤ c := by
  induction w using Cone.ind with
  | h p =>
    rw [mem_closedStar_mk (fun _ => hc), radius_mk]
    constructor
    · intro h; exact max_le h hc
    · intro h; exact (le_max_left _ _).trans h

theorem isCompact_closedStar [MetricSpace Z] [CompactSpace Z] {r : Z → ℝ} (hrc : Continuous r) (hr : ∀ z, 0 ≤ r z) :
    IsCompact (closedStar r) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ z, r z ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hrc.continuousOn
    exact ⟨M, fun z => hM ⟨z, mem_univ z, rfl⟩⟩
  have hK : IsCompact {p : Z × ℝ | 0 ≤ p.2 ∧ p.2 ≤ r p.1} := by
    refine (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := M))).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (hrc.comp continuous_fst))
    · rintro p ⟨h0, h1⟩
      exact ⟨mem_univ _, h0, h1.trans (hM _)⟩
  have heq : closedStar r = Cone.mk '' {p : Z × ℝ | 0 ≤ p.2 ∧ p.2 ≤ r p.1} := by
    apply Subset.antisymm
    · rintro w ⟨p, hp, rfl⟩
      rcases le_or_gt p.2 0 with h | h
      · refine ⟨(p.1, 0), ⟨le_rfl, hr _⟩, ?_⟩
        exact mk_eq_mk_of_nonpos le_rfl h
      · exact ⟨p, ⟨h.le, hp⟩, rfl⟩
    · rintro w ⟨p, ⟨-, hp⟩, rfl⟩
      exact mk_mem_closedStar hp
  rw [heq]
  exact hK.image continuous_mk

/-- Freedman p. 418: a star-like set has a neighbourhood base of closed stars with *continuous*
radius functions. Precisely: every open set containing `starLike q` (with `q` upper semicontinuous
and nonnegative) contains `closedStar r` for a continuous `r > q`. -/
theorem exists_continuous_radius [MetricSpace Z] {q : Z → ℝ} (hq : UpperSemicontinuous q) (hq0 : ∀ z, 0 ≤ q z)
    {O : Set (Cone Z)} (hO : IsOpen O) (hSO : starLike q ⊆ O) :
    ∃ r : Z → ℝ, Continuous r ∧ (∀ z, q z < r z) ∧ closedStar r ⊆ O := by
  have hO' : IsOpen (Cone.mk ⁻¹' O) := hO.preimage continuous_mk
  -- admissible radii over `z`: strictly above `q z`, and the whole segment lies in `O`
  let t : Z → Set ℝ := fun z => {c | q z < c ∧ ∀ s ∈ Icc (0 : ℝ) c, (z, s) ∈ Cone.mk ⁻¹' O}
  have ht : ∀ z, Convex ℝ (t z) := by
    intro z
    rw [convex_iff_ordConnected]
    refine ⟨fun c₁ h₁ c₂ h₂ c hc => ⟨lt_of_lt_of_le h₁.1 hc.1, fun s hs => h₂.2 s ⟨hs.1, hs.2.trans hc.2⟩⟩⟩
  have H : ∀ z₀ : Z, ∃ c : ℝ, ∀ᶠ z in 𝓝 z₀, c ∈ t z := by
    intro z₀
    have hseg : ({z₀} : Set Z) ×ˢ Icc (0 : ℝ) (q z₀) ⊆ Cone.mk ⁻¹' O := by
      rintro ⟨z, s⟩ ⟨hz, hs⟩
      simp only [mem_singleton_iff] at hz
      subst hz
      exact hSO (mk_mem_closedStar hs.2)
    obtain ⟨u, v, hu, hv, hz₀u, hIv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hO' hseg
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hv (q z₀) (hIv ⟨hq0 z₀, le_rfl⟩)
    refine ⟨q z₀ + η / 2, ?_⟩
    have h1 : ∀ᶠ z in 𝓝 z₀, q z < q z₀ + η / 2 := hq z₀ _ (by linarith)
    have h2 : ∀ᶠ z in 𝓝 z₀, z ∈ u := hu.mem_nhds (hz₀u rfl)
    filter_upwards [h1, h2] with z hz hzu
    refine ⟨hz, fun s hs => huv ⟨hzu, ?_⟩⟩
    rcases le_or_gt s (q z₀) with hsq | hsq
    · exact hIv ⟨hs.1, hsq⟩
    · apply hball
      rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hs.2]
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht H
  refine ⟨g, g.continuous, fun z => (hg z).1, ?_⟩
  rintro w ⟨p, hp, rfl⟩
  rcases le_or_gt p.2 0 with h | h
  · have : Cone.mk p = Cone.mk (p.1, 0) := mk_eq_mk_of_nonpos h le_rfl
    rw [this]
    exact (hg p.1).2 0 ⟨le_rfl, ((hq0 _).trans_lt (hg p.1).1).le⟩
  · exact (hg p.1).2 p.2 ⟨h.le, hp⟩

end Poincare4D.BingShrinking

end
