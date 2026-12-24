import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Decomposition.USC
import Submission.P4D.Poincare4DModern.Decomposition.BingShrinking
import Submission.P4D.Poincare4DModern.Decomposition.Starlike
import Mathlib.Topology.UnitInterval

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# The Collar Adding Lemma (BKKPR Chapter 25: Lemmas 25.1, 25.2, 25.3 = Lemma 26.11)

This module formalizes Chapter 25 of Behrens–Kalmár–Kim–Powell–Ray (2021),
*The Disc Embedding Theorem* (BKKPR), pp. 391–394:

1. **Part 1 — Radial Ball Contraction (`exists_ball_radial_contraction`,
   `exists_embedded_ball_contraction`)**:
   Explicit piecewise-linear radial self-homeomorphism of `ClosedUnitBall n` fixing `UnitSphere n`
   that contracts any compact subset of `OpenUnitBall n` to diameter `< δ`, together with its
   pasted global version on finitely many pairwise disjoint embedded closed `n`-balls in any
   metric space `X`.

2. **Part 2 — Properly Nested Ball-Defining Sequences Shrink (`ProperlyNestedBallSequence`,
   `properlyNestedBallSequence_shrinks`, BKKPR Lemma 25.3 Abstract Core)**:
   Any defining sequence of finite pairwise disjoint collections of embedded closed `n`-balls
   whose `(i + 1)`-st stage lies in the open ball interiors of the `i`-th stage defines a USC
   decomposition that shrinks rel any set `A` disjoint from stage `0` via the Bing Shrinking
   Criterion (`bing_shrinking_decomposition`).

3. **Part 3 — Concrete External Collar Extension on `ClosedBall 0 2 ⊂ Euc 4`
   (`collarExt`, `collarExt_iInter_eq`, `collarExt_subset_interior`,
   `handle_add_collar_homeomorph_ball4`, `CollaredDefiningSequence`,
   `collared_ball_quotient_homeomorph_ball4`, BKKPR Lemma 25.3 Concrete)**:
   Extending a boundary-touching defining sequence on `Ball4 = ClosedUnitBall 4` radially into
   the external collar `1 ≤ ‖x‖ ≤ 1 + 1/(i+2)` inside `CollaredBall4 = closedBall 0 2` preserves
   the infinite intersection, makes every stage properly nested in the interior of the previous
   stage, and shrinks the quotient to `Ball4` fixing the outer boundary.

4. **Part 4 — Boundary Collar Repositioning & Full Collar Adding Lemma
   (`AttachCollar`, `reposition_boundary_decomp_in_collar` = Lemma 25.2,
   `collar_adding_lemma` = Lemma 25.1 / 26.11)**:
   Using the tapered ambient isotopy sequence from Scholium 8.13 in an interior boundary collar,
   we reposition the boundary decomposition `∂D` to consist solely of singletons, identify the
   externally collared quotient `(X / D) ∪_{∂(X/D)} (∂(X/D) × [0, 1])` with
   `(X ∪_{∂X} (∂X × [0, 1])) / D'` (BKKPR eq. (25.1)), and combine with Lemma 25.3 to prove that
   attaching an external collar to a skyscraper yields `ClosedUnitBall 4` rel the outer boundary.
-/

set_option autoImplicit false

open scoped Topology BigOperators unitInterval
open Set Metric Topology Poincare4DModern.Decomposition

namespace Poincare4DModern.Core

/-! ## Section 0: Point-Set Pasting and Quotient-Map Helpers -/

section Helpers

private lemma continuousOn_union_isClosed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s t : Set α} (hs : IsClosed s) (ht : IsClosed t)
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) :
    ContinuousOn f (s ∪ t) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  obtain ⟨U₁, hU₁, hEq₁⟩ := continuousOn_iff_isClosed.mp hfs C hC
  obtain ⟨U₂, hU₂, hEq₂⟩ := continuousOn_iff_isClosed.mp hft C hC
  refine ⟨(U₁ ∩ s) ∪ (U₂ ∩ t), (hU₁.inter hs).union (hU₂.inter ht), ?_⟩
  ext x
  constructor
  · rintro ⟨hxC, hxst⟩
    rcases hxst with hxs | hxt
    · refine ⟨Or.inl ⟨?_, hxs⟩, Or.inl hxs⟩
      have hx : x ∈ U₁ ∩ s := hEq₁.symm ▸ ⟨hxC, hxs⟩
      exact hx.1
    · refine ⟨Or.inr ⟨?_, hxt⟩, Or.inr hxt⟩
      have hx : x ∈ U₂ ∩ t := hEq₂.symm ▸ ⟨hxC, hxt⟩
      exact hx.1
  · rintro ⟨hxU, hxst⟩
    refine ⟨?_, hxst⟩
    rcases hxU with hx₁ | hx₂
    · exact (hEq₁ ▸ hx₁).1
    · exact (hEq₂ ▸ hx₂).1

private lemma continuous_of_isClosed_cover {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s t : Set α} (hs : IsClosed s) (ht : IsClosed t) (hcov : s ∪ t = Set.univ)
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) :
    Continuous f := by
  rw [← continuousOn_univ, ← hcov]
  exact continuousOn_union_isClosed hs ht hfs hft

private lemma continuousOn_biUnion_finset_isClosed {α β ι : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (J : Finset ι) (S : ι → Set α)
    (hclosed : ∀ i ∈ J, IsClosed (S i)) (hcont : ∀ i ∈ J, ContinuousOn f (S i)) :
    ContinuousOn f (⋃ i ∈ J, S i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp [continuousOn_empty]
  | insert a s ha ih =>
    have hEq : (⋃ i ∈ insert a s, S i) = S a ∪ (⋃ i ∈ s, S i) := by
      ext x
      simp
    rw [hEq]
    refine continuousOn_union_isClosed
      (hclosed a (Finset.mem_insert_self a s))
      (isClosed_biUnion_finset fun i hi => hclosed i (Finset.mem_insert_of_mem hi))
      (hcont a (Finset.mem_insert_self a s))
      (ih (fun i hi => hclosed i (Finset.mem_insert_of_mem hi))
          (fun i hi => hcont i (Finset.mem_insert_of_mem hi)))

/-- Two quotient maps out of the same domain with identical point-equivalence kernels induce a
canonical homeomorphism between their codomains. -/
noncomputable def homeomorphOfQuotientMaps
    {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {p : A → B} {q : A → C}
    (hp : IsQuotientMap p) (hq : IsQuotientMap q)
    (hker : ∀ a₁ a₂, p a₁ = p a₂ ↔ q a₁ = q a₂) :
    { e : B ≃ₜ C // ∀ a, e (p a) = q a } := by
  let toFun : B → C := fun b => q (hp.surjective b).choose
  let invFun : C → B := fun c => p (hq.surjective c).choose
  have hto : ∀ a, toFun (p a) = q a := fun a =>
    (hker _ _).mp (hp.surjective (p a)).choose_spec
  have hinv : ∀ a, invFun (q a) = p a := fun a =>
    (hker _ _).mpr (hq.surjective (q a)).choose_spec
  have hleft : Function.LeftInverse invFun toFun := by
    intro b
    obtain ⟨a, rfl⟩ := hp.surjective b
    rw [hto a, hinv a]
  have hright : Function.RightInverse invFun toFun := by
    intro c
    obtain ⟨a, rfl⟩ := hq.surjective c
    rw [hinv a, hto a]
  have hto_cont : Continuous toFun := by
    rw [hp.continuous_iff]
    have hEq : toFun ∘ p = q := funext hto
    rw [hEq]
    exact hq.continuous
  have hinv_cont : Continuous invFun := by
    rw [hq.continuous_iff]
    have hEq : invFun ∘ q = p := funext hinv
    rw [hEq]
    exact hp.continuous
  exact ⟨{ toFun := toFun
           invFun := invFun
           left_inv := hleft
           right_inv := hright
           continuous_toFun := hto_cont
           continuous_invFun := hinv_cont }, hto⟩

/-- The disjoint-union map `Sum.map f g` of two quotient maps is a quotient map. -/
lemma isQuotientMap_sumMap {A₁ A₂ B₁ B₂ : Type*}
    [TopologicalSpace A₁] [TopologicalSpace A₂] [TopologicalSpace B₁] [TopologicalSpace B₂]
    {f : A₁ → B₁} {g : A₂ → B₂}
    (hf : IsQuotientMap f) (hg : IsQuotientMap g) :
    IsQuotientMap (Sum.map f g) := by
  rw [isQuotientMap_iff, isCoinducing_iff]
  refine ⟨fun U => ?_, hf.surjective.sumMap hg.surjective⟩
  rw [isOpen_sum_iff, isOpen_sum_iff]
  have h1 : Sum.inl ⁻¹' (Sum.map f g ⁻¹' U) = f ⁻¹' (Sum.inl ⁻¹' U) := rfl
  have h2 : Sum.inr ⁻¹' (Sum.map f g ⁻¹' U) = g ⁻¹' (Sum.inr ⁻¹' U) := rfl
  rw [h1, h2, ← hf.isOpen_preimage, ← hg.isOpen_preimage]

end Helpers

/-! ## Section 1: Radial Ball Contraction (`exists_ball_radial_contraction`,
`exists_embedded_ball_contraction`) -/

section RadialContraction

/-- The open interior of `ClosedUnitBall n` viewed as a subset of the subtype `ClosedUnitBall n`. -/
def ballInterior (n : ℕ) : Set (ClosedUnitBall n) :=
  ((↑) : ClosedUnitBall n → Euc n) ⁻¹' OpenUnitBall n

/-- The boundary sphere of `ClosedUnitBall n` viewed as a subset of `ClosedUnitBall n`. -/
def ballBoundary (n : ℕ) : Set (ClosedUnitBall n) :=
  ((↑) : ClosedUnitBall n → Euc n) ⁻¹' UnitSphere n

lemma mem_ballInterior_iff {n : ℕ} (u : ClosedUnitBall n) :
    u ∈ ballInterior n ↔ ‖(u : Euc n)‖ < 1 := by
  simp [ballInterior, OpenUnitBall, Metric.mem_ball, dist_zero_right]

lemma mem_ballBoundary_iff {n : ℕ} (u : ClosedUnitBall n) :
    u ∈ ballBoundary n ↔ ‖(u : Euc n)‖ = 1 := by
  simp [ballBoundary, UnitSphere]

lemma norm_le_one_of_closedUnitBall {n : ℕ} (u : ClosedUnitBall n) :
    ‖(u : Euc n)‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp u.2

lemma ballBoundary_eq_compl_ballInterior (n : ℕ) :
    ballBoundary n = (ballInterior n)ᶜ := by
  ext u
  rw [Set.mem_compl_iff, mem_ballBoundary_iff, mem_ballInterior_iff]
  have hle := norm_le_one_of_closedUnitBall u
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Explicit piecewise-linear radial scaling factor mapping `[0, r]` linearly to `[0, ε]` and
`[r, 1]` linearly to `[ε, 1]`, expressed as `φ(t) / t` with constant value `ε / r` on `t ≤ r`. -/
noncomputable def radialScale (r ε t : ℝ) : ℝ :=
  (ε + ((1 - ε) / (1 - r)) * max (t - r) 0) / max t r

private lemma continuous_radialScale {r ε : ℝ} (hr0 : 0 < r) :
    Continuous (radialScale r ε) := by
  unfold radialScale
  refine Continuous.div ?_ (continuous_id.max continuous_const) ?_
  · exact continuous_const.add
      (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))
  · intro t
    exact (lt_of_lt_of_le hr0 (le_max_right t r)).ne'

private lemma radialScale_of_le {r ε t : ℝ} (ht : t ≤ r) :
    radialScale r ε t = ε / r := by
  unfold radialScale
  rw [max_eq_right (sub_nonpos.mpr ht), mul_zero, add_zero, max_eq_right ht]

private lemma radialScale_of_ge {r ε t : ℝ} (ht : r ≤ t) :
    radialScale r ε t = (ε + ((1 - ε) / (1 - r)) * (t - r)) / t := by
  unfold radialScale
  rw [max_eq_left (sub_nonneg.mpr ht), max_eq_left ht]

private lemma radialScale_pos {r ε t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < radialScale r ε t := by
  unfold radialScale
  refine div_pos ?_ (lt_of_lt_of_le hr0 (le_max_right t r))
  have h1 : 0 ≤ (1 - ε) / (1 - r) := div_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ max (t - r) 0 := le_max_right _ _
  linarith [mul_nonneg h1 h2]

private lemma radialScale_one {r ε : ℝ} (hr1 : r < 1) :
    radialScale r ε 1 = 1 := by
  rw [radialScale_of_ge hr1.le, div_one, div_mul_cancel₀ _ (sub_pos.mpr hr1).ne']
  ring

/-- The ambient radial contraction map `x ↦ radialScale r ε ‖x‖ • x` on `ℝⁿ`. -/
noncomputable def radialContractMap (n : ℕ) (r ε : ℝ) (x : Euc n) : Euc n :=
  radialScale r ε ‖x‖ • x

private lemma continuous_radialContractMap (n : ℕ) {r ε : ℝ} (hr0 : 0 < r) :
    Continuous (radialContractMap n r ε) :=
  ((continuous_radialScale hr0).comp continuous_norm).smul continuous_id

private lemma norm_radialContractMap (n : ℕ) {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (x : Euc n) :
    ‖radialContractMap n r ε x‖ = radialScale r ε ‖x‖ * ‖x‖ := by
  rw [radialContractMap, norm_smul, Real.norm_eq_abs,
    abs_of_pos (radialScale_pos hr0 hr1 hε0 hε1)]

private lemma norm_radialContractMap_le_one (n : ℕ) {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {x : Euc n} (hx : ‖x‖ ≤ 1) :
    ‖radialContractMap n r ε x‖ ≤ 1 := by
  rw [norm_radialContractMap n hr0 hr1 hε0 hε1]
  by_cases hle : ‖x‖ ≤ r
  · rw [radialScale_of_le hle]
    have h1 : (ε / r) * ‖x‖ ≤ (ε / r) * r :=
      mul_le_mul_of_nonneg_left hle (div_nonneg hε0.le hr0.le)
    rw [div_mul_cancel₀ _ hr0.ne'] at h1
    linarith
  · push Not at hle
    have hpos : 0 < ‖x‖ := lt_trans hr0 hle
    rw [radialScale_of_ge hle.le, div_mul_cancel₀ _ hpos.ne']
    have hslope : 0 ≤ (1 - ε) / (1 - r) := div_nonneg (by linarith) (by linarith)
    have hmul : ((1 - ε) / (1 - r)) * (‖x‖ - r) ≤ ((1 - ε) / (1 - r)) * (1 - r) :=
      mul_le_mul_of_nonneg_left (by linarith) hslope
    rw [div_mul_cancel₀ _ (sub_pos.mpr hr1).ne'] at hmul
    linarith

private lemma radialContractMap_invol (n : ℕ) {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (x : Euc n) :
    radialContractMap n ε r (radialContractMap n r ε x) = x := by
  unfold radialContractMap
  rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (radialScale_pos hr0 hr1 hε0 hε1)]
  by_cases hle : ‖x‖ ≤ r
  · rw [radialScale_of_le hle]
    have hnorm_le : ε / r * ‖x‖ ≤ ε := by
      have h1 : ε / r * ‖x‖ ≤ ε / r * r :=
        mul_le_mul_of_nonneg_left hle (div_nonneg hε0.le hr0.le)
      rwa [div_mul_cancel₀ _ hr0.ne'] at h1
    rw [radialScale_of_le hnorm_le]
    have hmul : (r / ε) * (ε / r) = 1 := by field_simp [hr0.ne', hε0.ne']
    rw [hmul, one_smul]
  · push Not at hle
    have hx_pos : 0 < ‖x‖ := lt_trans hr0 hle
    rw [radialScale_of_ge hle.le]
    set s : ℝ := ε + (1 - ε) / (1 - r) * (‖x‖ - r)
    have hs_ge : ε ≤ s := by
      have hslope : 0 ≤ (1 - ε) / (1 - r) := div_nonneg (by linarith) (by linarith)
      have hprod : 0 ≤ (1 - ε) / (1 - r) * (‖x‖ - r) := mul_nonneg hslope (by linarith)
      linarith
    have hs_pos : 0 < s := lt_of_lt_of_le hε0 hs_ge
    have hs_eq : s / ‖x‖ * ‖x‖ = s := div_mul_cancel₀ _ hx_pos.ne'
    rw [hs_eq, radialScale_of_ge hs_ge]
    have hnum : r + (1 - r) / (1 - ε) * (s - ε) = ‖x‖ := by
      dsimp only [s]
      have h1 : ε + (1 - ε) / (1 - r) * (‖x‖ - r) - ε = (1 - ε) / (1 - r) * (‖x‖ - r) := by ring
      rw [h1]
      have hne1 : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
      have hne2 : 1 - ε ≠ 0 := (sub_pos.mpr hε1).ne'
      field_simp [hne1, hne2]
      ring
    rw [hnum]
    have hmul : (‖x‖ / s) * (s / ‖x‖) = 1 := by field_simp [hx_pos.ne', hs_pos.ne']
    rw [hmul, one_smul]

/-- Explicit piecewise-linear radial self-homeomorphism of `ClosedUnitBall n` mapping
`closedBall 0 r` onto `closedBall 0 ε` and fixing `UnitSphere n` pointwise. -/
noncomputable def radialContractHomeomorph (n : ℕ) {r ε : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ClosedUnitBall n ≃ₜ ClosedUnitBall n where
  toFun u := ⟨radialContractMap n r ε u.1, mem_closedBall_zero_iff.mpr
    (norm_radialContractMap_le_one n hr0 hr1 hε0 hε1 (norm_le_one_of_closedUnitBall u))⟩
  invFun u := ⟨radialContractMap n ε r u.1, mem_closedBall_zero_iff.mpr
    (norm_radialContractMap_le_one n hε0 hε1 hr0 hr1 (norm_le_one_of_closedUnitBall u))⟩
  left_inv u := Subtype.ext (radialContractMap_invol n hr0 hr1 hε0 hε1 u.1)
  right_inv u := Subtype.ext (radialContractMap_invol n hε0 hε1 hr0 hr1 u.1)
  continuous_toFun :=
    ((continuous_radialContractMap n hr0).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_radialContractMap n hε0).comp continuous_subtype_val).subtype_mk _

lemma radialContractHomeomorph_fixes_boundary (n : ℕ) {r ε : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {u : ClosedUnitBall n} (hu : u ∈ ballBoundary n) :
    radialContractHomeomorph n hr0 hr1 hε0 hε1 u = u := by
  apply Subtype.ext
  change radialScale r ε ‖(u : Euc n)‖ • (u : Euc n) = (u : Euc n)
  rw [(mem_ballBoundary_iff u).mp hu, radialScale_one hr1, one_smul]

/-- **Part 1 (Radial Ball Contraction)**: For any compact `K ⊆ OpenUnitBall n` and `δ > 0`, there
exists an explicit piecewise-linear radial self-homeomorphism `h : ClosedUnitBall n ≃ₜ ClosedUnitBall n`
fixing `ballBoundary n` pointwise such that `Metric.diam (h '' ((↑) ⁻¹' K)) < δ`. -/
theorem exists_ball_radial_contraction {n : ℕ} {K : Set (Euc n)}
    (hK_comp : IsCompact K) (hK_open : K ⊆ OpenUnitBall n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ClosedUnitBall n ≃ₜ ClosedUnitBall n,
      (∀ u ∈ ballBoundary n, h u = u) ∧
      Metric.diam (h '' (((↑) : ClosedUnitBall n → Euc n) ⁻¹' K)) < δ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨Homeomorph.refl _, fun _ _ => rfl, ?_⟩
    simpa [Metric.diam_empty] using hδ
  · obtain ⟨x₀, hx₀K, hmax⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
    have hx₀_lt : ‖x₀‖ < 1 := by
      simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using hK_open hx₀K
    let r : ℝ := (‖x₀‖ + 1) / 2
    have hr0 : 0 < r := by
      have : 0 ≤ ‖x₀‖ := norm_nonneg x₀
      dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    let ε : ℝ := min (1 / 2) (δ / 3)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let h := radialContractHomeomorph n hr0 hr1 hε0 hε1
    refine ⟨h, fun u hu => radialContractHomeomorph_fixes_boundary n hr0 hr1 hε0 hε1 hu, ?_⟩
    have hdiam_le : Metric.diam (h '' (((↑) : ClosedUnitBall n → Euc n) ⁻¹' K)) ≤ 2 * ε := by
      refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
      rintro _ ⟨u, huK, rfl⟩ _ ⟨v, hvK, rfl⟩
      have hu_le : ‖(u : Euc n)‖ ≤ r := by
        have h1 : ‖(u : Euc n)‖ ≤ ‖x₀‖ := hmax huK
        dsimp [r]; linarith
      have hv_le : ‖(v : Euc n)‖ ≤ r := by
        have h1 : ‖(v : Euc n)‖ ≤ ‖x₀‖ := hmax hvK
        dsimp [r]; linarith
      have hhu : ‖(h u : Euc n)‖ ≤ ε := by
        change ‖radialContractMap n r ε u.1‖ ≤ ε
        rw [norm_radialContractMap n hr0 hr1 hε0 hε1, radialScale_of_le hu_le]
        have h1 : ε / r * ‖(u : Euc n)‖ ≤ ε / r * r :=
          mul_le_mul_of_nonneg_left hu_le (div_nonneg hε0.le hr0.le)
        rwa [div_mul_cancel₀ _ hr0.ne'] at h1
      have hhv : ‖(h v : Euc n)‖ ≤ ε := by
        change ‖radialContractMap n r ε v.1‖ ≤ ε
        rw [norm_radialContractMap n hr0 hr1 hε0 hε1, radialScale_of_le hv_le]
        have h1 : ε / r * ‖(v : Euc n)‖ ≤ ε / r * r :=
          mul_le_mul_of_nonneg_left hv_le (div_nonneg hε0.le hr0.le)
        rwa [div_mul_cancel₀ _ hr0.ne'] at h1
      rw [Subtype.dist_eq, dist_eq_norm]
      calc
        ‖(h u : Euc n) - (h v : Euc n)‖ ≤ ‖(h u : Euc n)‖ + ‖(h v : Euc n)‖ := norm_sub_le _ _
        _ ≤ ε + ε := add_le_add hhu hhv
        _ = 2 * ε := by ring
    have h2ε : 2 * ε < δ := by
      have : ε ≤ δ / 3 := min_le_right _ _
      linarith
    exact lt_of_le_of_lt hdiam_le h2ε

/-- An embedded closed `n`-ball inside a topological space `X` whose ball interior is open in `X`. -/
structure EmbeddedClosedBall (X : Type*) [TopologicalSpace X] (n : ℕ) where
  toFun : ClosedUnitBall n → X
  isEmbedding : IsEmbedding toFun
  isOpen_interior : IsOpen (toFun '' ballInterior n)

namespace EmbeddedClosedBall

variable {X : Type*} {n : ℕ}

/-- The closed `n`-ball image `range toFun ⊆ X`. -/
def carrier [TopologicalSpace X] (b : EmbeddedClosedBall X n) : Set X :=
  Set.range b.toFun

/-- The open interior `toFun '' ballInterior n ⊆ X`. -/
def openCore [TopologicalSpace X] (b : EmbeddedClosedBall X n) : Set X :=
  b.toFun '' ballInterior n

lemma openCore_subset_carrier [TopologicalSpace X] (b : EmbeddedClosedBall X n) :
    b.openCore ⊆ b.carrier :=
  Set.image_subset_range _ _

lemma isCompact_carrier [TopologicalSpace X] (b : EmbeddedClosedBall X n) :
    IsCompact b.carrier := by
  have : CompactSpace (ClosedUnitBall n) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc n) 1)
  exact isCompact_range b.isEmbedding.continuous

lemma isClosed_carrier [TopologicalSpace X] [T2Space X] (b : EmbeddedClosedBall X n) :
    IsClosed b.carrier :=
  b.isCompact_carrier.isClosed

lemma nonempty_carrier [TopologicalSpace X] (b : EmbeddedClosedBall X n) :
    b.carrier.Nonempty :=
  ⟨b.toFun ⟨0, Metric.mem_closedBall_self zero_le_one⟩, ⟨⟨0, _⟩, rfl⟩⟩

end EmbeddedClosedBall

/-- Paste a boundary-fixing self-homeomorphism `g : ClosedUnitBall n ≃ₜ ClosedUnitBall n` into
`X` along an embedded closed `n`-ball `b` via the identity outside `b.openCore`. -/
noncomputable def extendBallHomeomorph {X : Type*} [MetricSpace X] {n : ℕ}
    (b : EmbeddedClosedBall X n)
    (g : ClosedUnitBall n ≃ₜ ClosedUnitBall n)
    (hg_fix : ∀ u ∈ ballBoundary n, g u = u) :
    { h : X ≃ₜ X //
      (∀ u : ClosedUnitBall n, h (b.toFun u) = b.toFun (g u)) ∧
      (∀ x ∉ b.openCore, h x = x) } := by
  classical
  let e : ClosedUnitBall n ≃ₜ b.carrier := b.isEmbedding.toHomeomorph
  let mkFun : ∀ (k : ClosedUnitBall n ≃ₜ ClosedUnitBall n),
      (∀ u ∈ ballBoundary n, k u = u) →
      { f : X → X //
        Continuous f ∧
        (∀ u : ClosedUnitBall n, f (b.toFun u) = b.toFun (k u)) ∧
        (∀ x ∉ b.openCore, f x = x) } := fun k hk_fix => by
    let f : X → X := fun x =>
      if hx : x ∈ b.carrier then b.toFun (k (e.symm ⟨x, hx⟩)) else x
    have hf_emb : ∀ u : ClosedUnitBall n, f (b.toFun u) = b.toFun (k u) := by
      intro u
      have hu : b.toFun u ∈ b.carrier := ⟨u, rfl⟩
      dsimp only [f]
      rw [dite_eq_left hu]
      have hsymm : e.symm ⟨b.toFun u, hu⟩ = u := by
        apply e.injective
        apply Subtype.ext
        rw [Homeomorph.apply_symm_apply]
        rfl
      rw [hsymm]
    have hf_out : ∀ x ∉ b.openCore, f x = x := by
      intro x hx
      dsimp only [f]
      split_ifs with hxc
      · obtain ⟨u, rfl⟩ := hxc
        have hu_not : u ∉ ballInterior n := fun hu => hx ⟨u, hu, rfl⟩
        have hu_bdy : u ∈ ballBoundary n := by
          rwa [ballBoundary_eq_compl_ballInterior]
        have hsymm : e.symm ⟨b.toFun u, ⟨u, rfl⟩⟩ = u := by
          apply e.injective
          apply Subtype.ext
          rw [Homeomorph.apply_symm_apply]
          rfl
        rw [hsymm, hk_fix u hu_bdy]
      · rfl
    have hf_cont_carrier : ContinuousOn f b.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : b.carrier.domRestrict f = fun x => b.toFun (k (e.symm x)) := by
        ext x
        change f x.1 = b.toFun (k (e.symm x))
        dsimp only [f]
        rw [dite_eq_left x.2]
      rw [hEq]
      exact b.isEmbedding.continuous.comp (k.continuous.comp e.symm.continuous)
    have hf_cont_compl : ContinuousOn f b.openCoreᶜ :=
      continuousOn_id.congr fun x hx => hf_out x hx
    have hcov : b.carrier ∪ b.openCoreᶜ = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hx : x ∈ b.openCore
      · exact Or.inl (b.openCore_subset_carrier hx)
      · exact Or.inr hx
    have hf_cont : Continuous f :=
      continuous_of_isClosed_cover b.isClosed_carrier b.isOpen_interior.isClosed_compl hcov
        hf_cont_carrier hf_cont_compl
    exact ⟨f, hf_cont, hf_emb, hf_out⟩
  have hg_symm_fix : ∀ u ∈ ballBoundary n, g.symm u = u := fun u hu =>
    (g.symm_apply_eq).mpr (hg_fix u hu).symm
  let r1 := mkFun g hg_fix
  let r2 := mkFun g.symm hg_symm_fix
  have hleft : Function.LeftInverse r2.1 r1.1 := by
    intro x
    by_cases hx : x ∈ b.carrier
    · rcases hx with ⟨u, rfl⟩
      rw [r1.2.2.1 u, r2.2.2.1 (g u), g.symm_apply_apply]
    · have hx' : x ∉ b.openCore := fun h => hx (b.openCore_subset_carrier h)
      rw [r1.2.2.2 x hx', r2.2.2.2 x hx']
  have hright : Function.RightInverse r2.1 r1.1 := by
    intro x
    by_cases hx : x ∈ b.carrier
    · rcases hx with ⟨u, rfl⟩
      rw [r2.2.2.1 u, r1.2.2.1 (g.symm u), g.apply_symm_apply]
    · have hx' : x ∉ b.openCore := fun h => hx (b.openCore_subset_carrier h)
      rw [r2.2.2.2 x hx', r1.2.2.2 x hx']
  exact ⟨{ toFun := r1.1
           invFun := r2.1
           left_inv := hleft
           right_inv := hright
           continuous_toFun := r1.2.1
           continuous_invFun := r2.2.1 }, r1.2.2.1, r1.2.2.2⟩

/-- Single embedded ball contraction corollary. -/
private theorem exists_single_embedded_ball_contraction {X : Type*} [MetricSpace X] {n : ℕ}
    (b : EmbeddedClosedBall X n) {K : Set X}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ b.openCore)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X,
      (∀ x ∉ b.openCore, h x = x) ∧
      (∀ x ∈ b.carrier, h x ∈ b.carrier) ∧
      Metric.diam (h '' K) < ε := by
  have : CompactSpace (ClosedUnitBall n) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc n) 1)
  have hb_uc : UniformContinuous b.toFun :=
    CompactSpace.uniformContinuous_of_continuous b.isEmbedding.continuous
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hb_uc (ε / 2) (half_pos hε)
  let K_pre : Set (ClosedUnitBall n) := b.toFun ⁻¹' K
  have hK_pre_comp : IsCompact K_pre :=
    (hK_comp.isClosed.preimage b.isEmbedding.continuous).isCompact
  let K' : Set (Euc n) := ((↑) : ClosedUnitBall n → Euc n) '' K_pre
  have hK'_comp : IsCompact K' := hK_pre_comp.image continuous_subtype_val
  have hK'_open : K' ⊆ OpenUnitBall n := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, heq⟩ := hK_sub hu
    have huv : v = u := b.isEmbedding.injective heq
    subst huv
    exact hv
  obtain ⟨g, hg_fix, hg_diam⟩ := exists_ball_radial_contraction hK'_comp hK'_open hδ
  have hpre_eq : (((↑) : ClosedUnitBall n → Euc n) ⁻¹' K') = K_pre := by
    ext u
    simp only [Set.mem_preimage, K', Set.mem_image, Subtype.coe_inj, exists_eq_right]
  rw [hpre_eq] at hg_diam
  obtain ⟨h, hh_emb, hh_out⟩ := extendBallHomeomorph b g hg_fix
  refine ⟨h, hh_out, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    rw [hh_emb u]
    exact ⟨g u, rfl⟩
  · have himg : h '' K = b.toFun '' (g '' K_pre) := by
      ext y
      constructor
      · rintro ⟨x, hxK, rfl⟩
        obtain ⟨u, _, rfl⟩ := hK_sub hxK
        exact ⟨g u, ⟨u, hxK, rfl⟩, (hh_emb u).symm⟩
      · rintro ⟨_, ⟨u, huK, rfl⟩, rfl⟩
        exact ⟨b.toFun u, huK, hh_emb u⟩
    rw [himg]
    have hbd : Bornology.IsBounded (g '' K_pre) := (hK_pre_comp.image g.continuous).isBounded
    have hdiam_le : Metric.diam (b.toFun '' (g '' K_pre)) ≤ ε / 2 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      have huv : dist u v < δ :=
        lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd hu hv) hg_diam
      exact le_of_lt (hδ_uc huv)
    exact lt_of_le_of_lt hdiam_le (half_lt_self hε)

/-- **Part 1 Corollary (`exists_embedded_ball_contraction`)**: Given finitely many pairwise disjoint
embedded closed `n`-balls `e_i : ClosedUnitBall n → X` (with `e_i '' ballInterior n` open in `X`),
compact subsets `K_i ⊆ e_i '' ballInterior n`, and `ε > 0`, there is a global self-homeomorphism
`h : X ≃ₜ X` fixing `(⋃ i, e_i '' ballInterior n)ᶜ` pointwise, preserving each ball `Set.range (e i)`,
and shrinking every `K_i` to diameter `< ε`. -/
theorem exists_embedded_ball_contraction {X ι : Type*} [MetricSpace X] [Fintype ι] {n : ℕ}
    (e : ι → ClosedUnitBall n → X)
    (he_emb : ∀ i, IsEmbedding (e i))
    (he_open : ∀ i, IsOpen (e i '' ballInterior n))
    (he_disj : Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j)))
    (K : ι → Set X)
    (hK_comp : ∀ i, IsCompact (K i))
    (hK_sub : ∀ i, K i ⊆ e i '' ballInterior n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X,
      (∀ x ∉ ⋃ i, e i '' ballInterior n, h x = x) ∧
      (∀ i, ∀ x ∈ Set.range (e i), h x ∈ Set.range (e i)) ∧
      (∀ i, Metric.diam (h '' K i) < ε) := by
  classical
  let b : ι → EmbeddedClosedBall X n := fun i => ⟨e i, he_emb i, he_open i⟩
  have hfin : ∀ s : Finset ι,
      ∃ h : X ≃ₜ X,
        (∀ x ∉ ⋃ i ∈ s, (b i).openCore, h x = x) ∧
        (∀ i, ∀ x ∈ (b i).carrier, h x ∈ (b i).carrier) ∧
        (∀ i ∈ s, Metric.diam (h '' K i) < ε) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl X, fun _ _ => rfl, fun _ _ hx => hx, fun _ hi => by simp at hi⟩
    | insert a s ha ih =>
      obtain ⟨h₁, hh₁_out, hh₁_pres, hh₁_diam⟩ := ih
      obtain ⟨h₂, hh₂_out, hh₂_pres, hh₂_diam⟩ :=
        exists_single_embedded_ball_contraction (b a) (hK_comp a) (hK_sub a) hε
      refine ⟨h₁.trans h₂, ?_, ?_, ?_⟩
      · intro x hx
        have hx_s : x ∉ ⋃ i ∈ s, (b i).openCore := fun hmem =>
          hx (by
            rcases Set.mem_iUnion₂.mp hmem with ⟨i, hi, hxi⟩
            exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hxi⟩)
        have hx_a : x ∉ (b a).openCore := fun hmem =>
          hx (Set.mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a s, hmem⟩)
        change h₂ (h₁ x) = x
        rw [hh₁_out x hx_s, hh₂_out x hx_a]
      · intro i x hx
        change h₂ (h₁ x) ∈ (b i).carrier
        have hx₁ : h₁ x ∈ (b i).carrier := hh₁_pres i x hx
        by_cases hia : i = a
        · subst hia
          exact hh₂_pres _ hx₁
        · have hnot : h₁ x ∉ (b a).openCore := fun hmem =>
            Set.disjoint_left.mp (he_disj hia) hx₁ ((b a).openCore_subset_carrier hmem)
          rwa [hh₂_out (h₁ x) hnot]
      · intro i hi
        rcases Finset.mem_insert.mp hi with hia | his
        · subst hia
          have hx_not_s : ∀ x ∈ K i, x ∉ ⋃ j ∈ s, (b j).openCore := by
            intro x hxK hmem
            rcases Set.mem_iUnion₂.mp hmem with ⟨j, hj, hxj⟩
            have hji : j ≠ i := fun h => ha (h ▸ hj)
            exact Set.disjoint_left.mp (he_disj hji)
              ((b j).openCore_subset_carrier hxj)
              ((b i).openCore_subset_carrier (hK_sub i hxK))
          have himg : (h₁.trans h₂) '' K i = h₂ '' K i := by
            ext y
            constructor
            · rintro ⟨x, hxK, rfl⟩
              exact ⟨x, hxK, by change h₂ x = h₂ (h₁ x); rw [hh₁_out x (hx_not_s x hxK)]⟩
            · rintro ⟨x, hxK, rfl⟩
              exact ⟨x, hxK, by change h₂ (h₁ x) = h₂ x; rw [hh₁_out x (hx_not_s x hxK)]⟩
          rw [himg]
          exact hh₂_diam
        · have hia : i ≠ a := fun h => ha (h ▸ his)
          have hnot_a : ∀ x ∈ K i, h₁ x ∉ (b a).openCore := by
            intro x hxK hmem
            have hx₁ : h₁ x ∈ (b i).carrier :=
              hh₁_pres i x ((b i).openCore_subset_carrier (hK_sub i hxK))
            exact Set.disjoint_left.mp (he_disj hia) hx₁ ((b a).openCore_subset_carrier hmem)
          have himg : (h₁.trans h₂) '' K i = h₁ '' K i := by
            ext y
            constructor
            · rintro ⟨x, hxK, rfl⟩
              exact ⟨x, hxK, by change h₁ x = h₂ (h₁ x); rw [hh₂_out (h₁ x) (hnot_a x hxK)]⟩
            · rintro ⟨x, hxK, rfl⟩
              exact ⟨x, hxK, by change h₂ (h₁ x) = h₁ x; rw [hh₂_out (h₁ x) (hnot_a x hxK)]⟩
          rw [himg]
          exact hh₁_diam i his
  obtain ⟨h, hout, hpres, hdiam⟩ := hfin Finset.univ
  refine ⟨h, ?_, hpres, fun i => hdiam i (Finset.mem_univ i)⟩
  intro x hx
  apply hout
  intro hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨i, -, hxi⟩
  exact hx (Set.mem_iUnion.mpr ⟨i, hxi⟩)

end RadialContraction

/-! ## Section 2: Properly Nested Ball-Defining Sequences Shrink (BKKPR Lemma 25.3 Abstract Core) -/

section ProperlyNestedBallSequence

/-- A defining sequence of finitely many pairwise disjoint embedded closed `n`-balls in a compact
metric space `X` such that every ball at stage `i + 1` lies inside the open ball interior of some
ball at stage `i`. -/
structure ProperlyNestedBallSequence (X : Type*) [MetricSpace X] [CompactSpace X] (n : ℕ) where
  stage : ℕ → Finset (Set X)
  pairwiseDisjoint : ∀ i, (stage i : Set (Set X)).PairwiseDisjoint id
  ball : ∀ (i : ℕ), stage i → EmbeddedClosedBall X n
  ball_carrier : ∀ i (B : stage i), (ball i B).carrier = B.1
  nested_interior : ∀ i (B' : stage (i + 1)), ∃ B : stage i, B'.1 ⊆ (ball i B).openCore

namespace ProperlyNestedBallSequence

variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}

lemma isCompact_stage (S : ProperlyNestedBallSequence X n) {i : ℕ} {B : Set X} (hB : B ∈ S.stage i) :
    IsCompact B := by
  have hEq : (S.ball i ⟨B, hB⟩).carrier = B := S.ball_carrier i ⟨B, hB⟩
  rw [← hEq]
  exact (S.ball i ⟨B, hB⟩).isCompact_carrier

lemma isClosed_stage (S : ProperlyNestedBallSequence X n) {i : ℕ} {B : Set X} (hB : B ∈ S.stage i) :
    IsClosed B :=
  (S.isCompact_stage hB).isClosed

lemma nonempty_stage (S : ProperlyNestedBallSequence X n) {i : ℕ} {B : Set X} (hB : B ∈ S.stage i) :
    B.Nonempty := by
  have hEq : (S.ball i ⟨B, hB⟩).carrier = B := S.ball_carrier i ⟨B, hB⟩
  rw [← hEq]
  exact (S.ball i ⟨B, hB⟩).nonempty_carrier

lemma exists_parent (S : ProperlyNestedBallSequence X n) {i : ℕ} {B' : Set X}
    (hB' : B' ∈ S.stage (i + 1)) :
    ∃ B ∈ S.stage i, B' ⊆ B := by
  obtain ⟨B, hsub⟩ := S.nested_interior i ⟨B', hB'⟩
  refine ⟨B.1, B.2, hsub.trans ?_⟩
  have hEq : (S.ball i B).carrier = B.1 := S.ball_carrier i B
  rw [← hEq]
  exact (S.ball i B).openCore_subset_carrier

lemma exists_ancestor (S : ProperlyNestedBallSequence X n) {m k : ℕ} (hmk : m ≤ k)
    {B : Set X} (hB : B ∈ S.stage k) :
    ∃ C ∈ S.stage m, B ⊆ C := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d generalizing B with
  | zero => exact ⟨B, hB, Set.Subset.rfl⟩
  | succ d ih =>
    have hB' : B ∈ S.stage ((m + d) + 1) := by simpa [Nat.add_assoc] using hB
    obtain ⟨B₁, hB₁, hsub₁⟩ := S.exists_parent hB'
    obtain ⟨C, hC, hsub₂⟩ := ih hB₁
    exact ⟨C, hC, hsub₁.trans hsub₂⟩

lemma eq_of_mem_stage (S : ProperlyNestedBallSequence X n) {i : ℕ} {B₁ B₂ : Set X}
    (hB₁ : B₁ ∈ S.stage i) (hB₂ : B₂ ∈ S.stage i) {x : X} (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂) :
    B₁ = B₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (S.pairwiseDisjoint i hB₁ hB₂ hne) hx₁ hx₂

/-- The decomposition associated with a properly nested ball-defining sequence: its elements are the
nested intersections `⋂ i, f i` with `f i ∈ stage i` and `f (i + 1) ⊆ f i`. -/
def decomp (S : ProperlyNestedBallSequence X n) : Decomposition X where
  elements :=
    {Δ : Set X | ∃ f : ℕ → Set X, (∀ i, f i ∈ S.stage i) ∧ (∀ i, f (i + 1) ⊆ f i) ∧ Δ = ⋂ i, f i}
  pairwiseDisjoint := by
    rintro Δ₁ ⟨f₁, hf₁, -, rfl⟩ Δ₂ ⟨f₂, hf₂, -, rfl⟩ hne
    show Disjoint (⋂ i, f₁ i) (⋂ i, f₂ i)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    have hEq : f₁ = f₂ := funext fun i =>
      S.eq_of_mem_stage (hf₁ i) (hf₂ i) (Set.mem_iInter.mp hx₁ i) (Set.mem_iInter.mp hx₂ i)
    rw [hEq]

lemma isCompact_and_closed_elem (S : ProperlyNestedBallSequence X n) {Δ : Set X}
    (hΔ : Δ ∈ S.decomp.elements) :
    IsClosed Δ ∧ IsCompact Δ := by
  rcases hΔ with ⟨f, hf, -, rfl⟩
  have hcl : IsClosed (⋂ i, f i) := isClosed_iInter fun i => S.isClosed_stage (hf i)
  exact ⟨hcl, hcl.isCompact⟩

lemma nonempty_elem (S : ProperlyNestedBallSequence X n) {Δ : Set X}
    (hΔ : Δ ∈ S.decomp.elements) :
    Δ.Nonempty := by
  rcases hΔ with ⟨f, hf, hanti, rfl⟩
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed f
    hanti (fun i => S.nonempty_stage (hf i)) (S.isCompact_stage (hf 0))
    (fun i => S.isClosed_stage (hf i))

/-- Every properly nested ball-defining sequence defines an upper semicontinuous decomposition. -/
theorem isUSC (S : ProperlyNestedBallSequence X n) : S.decomp.IsUSC := by
  refine ⟨fun Δ hΔ => S.isCompact_and_closed_elem hΔ, fun U hU => ?_⟩
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hfibU : S.decomp.proj ⁻¹' {S.decomp.proj x} ⊆ U :=
    (S.decomp.mem_saturatedInterior_iff).mp hx
  by_cases hall : ∀ i : ℕ, ∃ B ∈ S.stage i, x ∈ B
  · choose f hf hxf using hall
    have hanti : ∀ i, f (i + 1) ⊆ f i := by
      intro i
      obtain ⟨B, hB, hsub⟩ := S.exists_parent (hf (i + 1))
      have hEq : B = f i := S.eq_of_mem_stage hB (hf i) (hsub (hxf (i + 1))) (hxf i)
      exact hEq ▸ hsub
    have hΔ_mem : (⋂ i, f i) ∈ S.decomp.elements := ⟨f, hf, hanti, rfl⟩
    have hxΔ : x ∈ ⋂ i, f i := Set.mem_iInter.mpr hxf
    have hΔsub : (⋂ i, f i) ⊆ U := by
      rwa [S.decomp.preimage_proj_singleton_of_mem hΔ_mem hxΔ] at hfibU
    have hex : ∃ k : ℕ, f k ⊆ U := by
      by_contra hno
      push Not at hno
      have hne : ∀ i : ℕ, (f i ∩ Uᶜ).Nonempty := by
        intro i
        obtain ⟨y, hyf, hyU⟩ := Set.not_subset.mp (hno i)
        exact ⟨y, hyf, hyU⟩
      have hanti' : ∀ i : ℕ, f (i + 1) ∩ Uᶜ ⊆ f i ∩ Uᶜ := fun i =>
        Set.inter_subset_inter_left _ (hanti i)
      have hcl' : ∀ i : ℕ, IsClosed (f i ∩ Uᶜ) := fun i =>
        (S.isClosed_stage (hf i)).inter hU.isClosed_compl
      have hinter : (⋂ i, (f i ∩ Uᶜ)).Nonempty :=
        IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          (fun i => f i ∩ Uᶜ) hanti' hne (hcl' 0).isCompact hcl'
      rcases hinter with ⟨y, hy⟩
      have hy_i : y ∈ ⋂ i, f i := Set.mem_iInter.mpr fun i => (Set.mem_iInter.mp hy i).1
      have hy_c : y ∈ Uᶜ := (Set.mem_iInter.mp hy 0).2
      exact hy_c (hΔsub hy_i)
    obtain ⟨k, hfkU⟩ := hex
    let W : Set X := (S.ball k ⟨f k, hf k⟩).openCore
    have hW_sub_fk : W ⊆ f k := by
      have hEq : (S.ball k ⟨f k, hf k⟩).carrier = f k := S.ball_carrier k ⟨f k, hf k⟩
      rw [← hEq]
      exact (S.ball k ⟨f k, hf k⟩).openCore_subset_carrier
    have hxW : x ∈ W := by
      obtain ⟨B, hsub⟩ := S.nested_interior k ⟨f (k + 1), hf (k + 1)⟩
      have hB_eq : B.1 = f k := by
        have hxB : x ∈ B.1 := by
          have hEq : (S.ball k B).carrier = B.1 := S.ball_carrier k B
          rw [← hEq]
          exact (S.ball k B).openCore_subset_carrier (hsub (hxf (k + 1)))
        exact S.eq_of_mem_stage B.2 (hf k) hxB (hxf k)
      have hB_sub : B = ⟨f k, hf k⟩ := Subtype.ext hB_eq
      subst hB_sub
      exact hsub (hxf (k + 1))
    refine ⟨W, ?_, (S.ball k ⟨f k, hf k⟩).isOpen_interior, hxW⟩
    intro z hzW
    rw [S.decomp.mem_saturatedInterior_iff]
    intro w hw
    have hrel : S.decomp.rel w z := S.decomp.proj_eq_iff.mp hw
    rcases hrel with rfl | ⟨Δ', ⟨g, hg, -, rfl⟩, hwΔ', hzΔ'⟩
    · exact hfkU (hW_sub_fk hzW)
    · have hgk : g k = f k :=
        S.eq_of_mem_stage (hg k) (hf k) (Set.mem_iInter.mp hzΔ' k) (hW_sub_fk hzW)
      exact hfkU (hgk ▸ Set.mem_iInter.mp hwΔ' k)
  · push Not at hall
    rcases hall with ⟨i, hi⟩
    let W : Set X := U ∩ (⋃ B ∈ S.stage i, B)ᶜ
    have hW_open : IsOpen W :=
      hU.inter (isClosed_biUnion_finset fun B hB => S.isClosed_stage hB).isOpen_compl
    have hxW : x ∈ W := by
      refine ⟨S.decomp.saturatedInterior_subset U hx, ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact hi
    refine ⟨W, ?_, hW_open, hxW⟩
    intro z hzW
    rw [S.decomp.mem_saturatedInterior_iff]
    intro w hw
    have hrel : S.decomp.rel w z := S.decomp.proj_eq_iff.mp hw
    rcases hrel with rfl | ⟨Δ', ⟨g, hg, -, rfl⟩, -, hzΔ'⟩
    · exact hzW.1
    · exfalso
      apply hzW.2
      exact Set.mem_iUnion₂.mpr ⟨g i, hg i, Set.mem_iInter.mp hzΔ' i⟩

/-- **BKKPR Lemma 25.3 (Abstract Core)**: Any properly nested ball-defining sequence `S` in a
compact metric space `X` disjoint at stage `0` from `A ⊆ X` shrinks rel `A`, i.e., its quotient
projection `S.decomp.proj : X → X / D` is approximable by homeomorphisms rel `A`. -/
theorem properlyNestedBallSequence_shrinks
    (S : ProperlyNestedBallSequence X n)
    (A : Set X) (hA : ∀ B ∈ S.stage 0, Disjoint B A)
    (m : MetricSpace S.decomp.QuotSpace)
    (hm : m.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace S.decomp.QuotSpace)) :
    @ApproximableByHomeomorphsRel X S.decomp.QuotSpace _ (m.replaceTopology hm.symm)
      ⟨S.decomp.proj, S.decomp.proj_continuous⟩ A := by
  classical
  let D := S.decomp
  have hD : D.IsUSC := S.isUSC
  let _ : MetricSpace D.QuotSpace := m.replaceTopology hm.symm
  have hdist_eq : ∀ q₁ q₂ : D.QuotSpace, @dist D.QuotSpace m.toDist q₁ q₂ = dist q₁ q₂ :=
    fun _ _ => rfl
  rw [bing_shrinking_decomposition D hD m hm A]
  intro ε hε
  -- Step 1 (BKKPR p. 393 Claim): Find a stage `s` whose projected balls all have diameter `< ε`.
  have hex_stage : ∃ s : ℕ, ∀ B ∈ S.stage s, Metric.diam (D.proj '' B) < ε := by
    by_contra hno
    push Not at hno
    have hpair : ∀ i : ℕ, ∃ B ∈ S.stage i, ∃ x ∈ B, ∃ y ∈ B,
        ε / 2 < dist (D.proj x) (D.proj y) := by
      intro i
      obtain ⟨B, hB, hdiam⟩ := hno i
      refine ⟨B, hB, ?_⟩
      by_contra hle
      push Not at hle
      have hdiam_le : Metric.diam (D.proj '' B) ≤ ε / 2 := by
        refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact hle x hx y hy
      linarith
    choose B_seq hB_seq x_seq hx_seq y_seq hy_seq hdist_seq using hpair
    -- Pass to a convergent subsequence of `(x_i, y_i)` in compact `X × X`.
    obtain ⟨⟨x, y⟩, -, φ, hφ_mono, hφ_tend⟩ :=
      isCompact_univ.tendsto_subseq (x := fun i => (x_seq i, y_seq i)) (fun _ => Set.mem_univ _)
    have hx_tend : Filter.Tendsto (fun k => x_seq (φ k)) Filter.atTop (nhds x) :=
      (continuous_fst.tendsto (x, y)).comp hφ_tend
    have hy_tend : Filter.Tendsto (fun k => y_seq (φ k)) Filter.atTop (nhds y) :=
      (continuous_snd.tendsto (x, y)).comp hφ_tend
    have hdist_tend :
        Filter.Tendsto (fun k => dist (D.proj (x_seq (φ k))) (D.proj (y_seq (φ k))))
          Filter.atTop (nhds (dist (D.proj x) (D.proj y))) :=
      ((D.proj_continuous.tendsto x).comp hx_tend).dist ((D.proj_continuous.tendsto y).comp hy_tend)
    have hge_lim : ε / 2 ≤ dist (D.proj x) (D.proj y) :=
      ge_of_tendsto hdist_tend (Filter.Eventually.of_forall fun k => (hdist_seq (φ k)).le)
    -- Show `x` and `y` lie in a common ball `C_m ∈ stage m` for every `m` by finite pigeonhole.
    have hcommon : ∀ m : ℕ, ∃ C ∈ S.stage m, x ∈ C ∧ y ∈ C := by
      intro m
      have hanc : ∀ k : ℕ, ∃ C : S.stage m,
          x_seq (φ (k + m)) ∈ C.1 ∧ y_seq (φ (k + m)) ∈ C.1 := by
        intro k
        have hm_le : m ≤ φ (k + m) := le_trans (Nat.le_add_left m k) (hφ_mono.id_le (k + m))
        obtain ⟨C, hCm, hsub⟩ := S.exists_ancestor hm_le (hB_seq (φ (k + m)))
        exact ⟨⟨C, hCm⟩, hsub (hx_seq (φ (k + m))), hsub (hy_seq (φ (k + m)))⟩
      choose g hg using hanc
      obtain ⟨C, hC_inf⟩ := Finite.exists_infinite_fiber g
      have hfreq : ∃ᶠ k in Filter.atTop, g k = C := by
        rw [Filter.frequently_atTop]
        intro N
        have hinf : (g ⁻¹' {C}).Infinite := Set.infinite_coe_iff.mp hC_inf
        obtain ⟨k, hk_mem, hk_gt⟩ := hinf.exists_gt N
        exact ⟨k, hk_gt.le, hk_mem⟩
      have hx_shift : Filter.Tendsto (fun k => x_seq (φ (k + m))) Filter.atTop (nhds x) :=
        hx_tend.comp (Filter.tendsto_add_atTop_nat m)
      have hy_shift : Filter.Tendsto (fun k => y_seq (φ (k + m))) Filter.atTop (nhds y) :=
        hy_tend.comp (Filter.tendsto_add_atTop_nat m)
      have hmem_of : ∀ {u : ℕ → X} {a : X},
          Filter.Tendsto u Filter.atTop (nhds a) →
          (∃ᶠ k in Filter.atTop, u k ∈ C.1) → a ∈ C.1 := by
        intro u a hu hfu
        by_contra ha
        have hev : ∀ᶠ k in Filter.atTop, u k ∈ C.1ᶜ :=
          hu.eventually ((S.isClosed_stage C.2).isOpen_compl.mem_nhds ha)
        exact (hfu.and_eventually hev).exists.elim fun _ hk => hk.2 hk.1
      refine ⟨C.1, C.2, ?_, ?_⟩
      · exact hmem_of hx_shift (hfreq.mono fun k hk => hk ▸ (hg k).1)
      · exact hmem_of hy_shift (hfreq.mono fun k hk => hk ▸ (hg k).2)
    choose f hf hxy using hcommon
    have hanti : ∀ m, f (m + 1) ⊆ f m := by
      intro m
      obtain ⟨B, hB, hsub⟩ := S.exists_parent (hf (m + 1))
      have hEq : B = f m := S.eq_of_mem_stage hB (hf m) (hsub (hxy (m + 1)).1) (hxy m).1
      exact hEq ▸ hsub
    have hrel : D.rel x y :=
      Or.inr ⟨⋂ m, f m, ⟨f, hf, hanti, rfl⟩,
        Set.mem_iInter.mpr fun m => (hxy m).1,
        Set.mem_iInter.mpr fun m => (hxy m).2⟩
    have heq : D.proj x = D.proj y := D.proj_eq_iff.mpr hrel
    rw [heq, dist_self] at hge_lim
    linarith
  obtain ⟨s, hs_diam⟩ := hex_stage
  -- Step 2: Apply `exists_embedded_ball_contraction` to the finitely many balls in `stage s`.
  let ι := S.stage s
  let e : ι → ClosedUnitBall n → X := fun B => (S.ball s B).toFun
  have he_range : ∀ B : ι, Set.range (e B) = B.1 := fun B => S.ball_carrier s B
  have he_disj : Pairwise fun B₁ B₂ : ι => Disjoint (Set.range (e B₁)) (Set.range (e B₂)) := by
    intro B₁ B₂ hne
    rw [he_range B₁, he_range B₂]
    exact S.pairwiseDisjoint s B₁.2 B₂.2 (fun h => hne (Subtype.ext h))
  let K : ι → Set X := fun B =>
    ⋃ B' ∈ (S.stage (s + 1)).filter (fun B' => B' ⊆ B.1), B'
  have hK_comp : ∀ B : ι, IsCompact (K B) := fun B =>
    ((S.stage (s + 1)).filter _).isCompact_biUnion fun B' hB' =>
      S.isCompact_stage (Finset.mem_filter.mp hB').1
  have hK_sub : ∀ B : ι, K B ⊆ e B '' ballInterior n := by
    intro B x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨B', hB'f, hxB'⟩
    rcases Finset.mem_filter.mp hB'f with ⟨hB', hB'_sub⟩
    obtain ⟨B₀, hsub₀⟩ := S.nested_interior s ⟨B', hB'⟩
    have hB₀_eq : B₀ = B := by
      apply Subtype.ext
      have hxB₀ : x ∈ B₀.1 := by
        have hEq : (S.ball s B₀).carrier = B₀.1 := S.ball_carrier s B₀
        rw [← hEq]
        exact (S.ball s B₀).openCore_subset_carrier (hsub₀ hxB')
      exact S.eq_of_mem_stage B₀.2 B.2 hxB₀ (hB'_sub hxB')
    subst hB₀_eq
    exact hsub₀ hxB'
  obtain ⟨h, hh_out, hh_pres, hh_diam⟩ :=
    exists_embedded_ball_contraction e
      (fun B => (S.ball s B).isEmbedding)
      (fun B => (S.ball s B).isOpen_interior)
      he_disj K hK_comp hK_sub hε
  -- Step 3: Verify the three Bing shrinking conditions rel `A`.
  refine ⟨h, ?_, ?_, ?_⟩
  · -- Fixes `A` pointwise
    intro x hxA
    apply hh_out
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨B, hxB⟩
    have hxB_car : x ∈ B.1 := by
      rw [← he_range B]
      exact (S.ball s B).openCore_subset_carrier hxB
    obtain ⟨B₀, hB₀, hsub₀⟩ := S.exists_ancestor (Nat.zero_le s) B.2
    exact Set.disjoint_left.mp (hA B₀ hB₀) (hsub₀ hxB_car) hxA
  · -- Moves quotient points by `< ε`
    intro x
    rw [hdist_eq]
    by_cases hmem : x ∈ ⋃ B : ι, e B '' ballInterior n
    · rcases Set.mem_iUnion.mp hmem with ⟨B, hxB⟩
      have hx_car : x ∈ Set.range (e B) := (S.ball s B).openCore_subset_carrier hxB
      have hhx_car : h x ∈ Set.range (e B) := hh_pres B x hx_car
      rw [he_range B] at hx_car hhx_car
      have hbd : Bornology.IsBounded (D.proj '' B.1) :=
        ((S.isCompact_stage B.2).image D.proj_continuous).isBounded
      exact lt_of_le_of_lt
        (Metric.dist_le_diam_of_mem hbd ⟨x, hx_car, rfl⟩ ⟨h x, hhx_car, rfl⟩)
        (hs_diam B.1 B.2)
    · rw [hh_out x hmem, dist_self]
      exact hε
  · -- Shrinks every decomposition element to diameter `< ε`
    rintro Δ ⟨f, hf, hanti, rfl⟩
    let B : ι := ⟨f s, hf s⟩
    have hsub : (⋂ i, f i) ⊆ K B := by
      intro x hx
      refine Set.mem_iUnion₂.mpr ⟨f (s + 1), ?_, Set.mem_iInter.mp hx (s + 1)⟩
      exact Finset.mem_filter.mpr ⟨hf (s + 1), hanti s⟩
    have hbd : Bornology.IsBounded (h '' K B) := ((hK_comp B).image h.continuous).isBounded
    exact lt_of_le_of_lt (Metric.diam_mono (Set.image_mono hsub) hbd) (hh_diam B)

/-- Metric-free corollary of `properlyNestedBallSequence_shrinks`: `X ≃ₜ S.decomp.QuotSpace`
agreeing with `S.decomp.proj` on `A`. -/
theorem properlyNestedBallSequence_homeomorph
    (S : ProperlyNestedBallSequence X n)
    (A : Set X) (hA : ∀ B ∈ S.stage 0, Disjoint B A) :
    ∃ h : X ≃ₜ S.decomp.QuotSpace, ∀ x ∈ A, h x = S.decomp.proj x := by
  have : TopologicalSpace.MetrizableSpace S.decomp.QuotSpace :=
    S.decomp.metrizableSpace_quotSpace S.isUSC
  let m : MetricSpace S.decomp.QuotSpace := TopologicalSpace.metrizableSpaceMetric _
  have hm : m.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace S.decomp.QuotSpace) := rfl
  obtain ⟨h, hhA, -⟩ := S.properlyNestedBallSequence_shrinks A hA m hm 1 zero_lt_one
  exact ⟨h, hhA⟩

end ProperlyNestedBallSequence

export ProperlyNestedBallSequence
  (properlyNestedBallSequence_shrinks properlyNestedBallSequence_homeomorph)

end ProperlyNestedBallSequence

/-! ## Section 3: Concrete External Collar Extension on `ClosedBall 0 2 ⊂ Euc 4`
(BKKPR Lemma 25.3 Concrete) -/

section ConcreteCollar4D

/-- The closed unit 4-ball `D⁴ ⊆ ℝ⁴`. -/
abbrev Ball4 : Set (Euc 4) := ClosedUnitBall 4

/-- The externally collared 4-ball `closedBall 0 2 ⊆ ℝ⁴` (containing `Ball4` plus the radial
collar `1 ≤ ‖x‖ ≤ 2`). -/
abbrev CollaredBall4 : Set (Euc 4) := Metric.closedBall (0 : Euc 4) 2

/-- The outer boundary `S³(2) = sphere 0 2` of `CollaredBall4`. -/
abbrev OuterBoundary4 : Set (Euc 4) := Metric.sphere (0 : Euc 4) 2

instance instCompactSpaceBall4 : CompactSpace Ball4 :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 4) 1)

instance instCompactSpaceCollaredBall4 : CompactSpace CollaredBall4 :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 4) 2)

/-- Inclusion `UnitSphere 4 ↪ Ball4`. -/
def sphereToBall4 (u : UnitSphere 4) : Ball4 :=
  ⟨u.1, mem_closedBall_zero_iff.mpr (le_of_eq (norm_unitSphere u))⟩

lemma isEmbedding_sphereToBall4 : IsEmbedding sphereToBall4 := by
  have hcomp : ((↑) : Ball4 → Euc 4) ∘ sphereToBall4 = ((↑) : UnitSphere 4 → Euc 4) := rfl
  exact IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    (hcomp ▸ IsEmbedding.subtypeVal)

/-- Inclusion `Ball4 ↪ CollaredBall4`. -/
def ball4ToCollared (x : Ball4) : CollaredBall4 :=
  ⟨x.1, mem_closedBall_zero_iff.mpr (le_trans (norm_le_one_of_closedUnitBall x) (by norm_num))⟩

lemma isEmbedding_ball4ToCollared : IsEmbedding ball4ToCollared := by
  have hcomp : ((↑) : CollaredBall4 → Euc 4) ∘ ball4ToCollared = ((↑) : Ball4 → Euc 4) := rfl
  exact IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    (hcomp ▸ IsEmbedding.subtypeVal)

/-- Outer boundary embedding `UnitSphere 4 ↪ CollaredBall4` sending `u ↦ 2 • u`. -/
def outerSphereToCollared (u : UnitSphere 4) : CollaredBall4 :=
  ⟨(2 : ℝ) • u.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_unitSphere, mul_one]⟩

lemma outerSphereToCollared_mem_outerBoundary (u : UnitSphere 4) :
    (outerSphereToCollared u : Euc 4) ∈ OuterBoundary4 := by
  rw [mem_sphere_zero_iff_norm]
  change ‖(2 : ℝ) • u.1‖ = 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_unitSphere, mul_one]

/-- Explicit radial homeomorphism `CollaredBall4 ≃ₜ Ball4` given by `x ↦ (1/2) • x`. -/
noncomputable def collaredBall4_homeomorph_ball4 : CollaredBall4 ≃ₜ Ball4 where
  toFun x := ⟨(1 / 2 : ℝ) • x.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hx : ‖(x : Euc 4)‖ ≤ 2 := mem_closedBall_zero_iff.mp x.2
    linarith⟩
  invFun y := ⟨(2 : ℝ) • y.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hy : ‖(y : Euc 4)‖ ≤ 1 := norm_le_one_of_closedUnitBall y
    linarith⟩
  left_inv x := by
    apply Subtype.ext
    change (2 : ℝ) • ((1 / 2 : ℝ) • x.1) = x.1
    rw [smul_smul]; norm_num
  right_inv y := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • ((2 : ℝ) • y.1) = y.1
    rw [smul_smul]; norm_num
  continuous_toFun :=
    continuous_induced_rng.mpr ((continuous_const (y := (1 / 2 : ℝ))).smul continuous_subtype_val)
  continuous_invFun :=
    continuous_induced_rng.mpr ((continuous_const (y := (2 : ℝ))).smul continuous_subtype_val)

lemma collaredBall4_homeomorph_ball4_outer (u : UnitSphere 4) :
    collaredBall4_homeomorph_ball4 (outerSphereToCollared u) = sphereToBall4 u := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • ((2 : ℝ) • u.1) = u.1
  rw [smul_smul]; norm_num

/-! ### Explicit Homeomorphism `(D²(1 + δ) × D²) ≃ₜ ClosedUnitBall 4` -/

/-- Coordinate splitting `Euc 4 → Euc 2 × Euc 2` via `(x₀, x₁)` and `(x₂, x₃)`. -/
private noncomputable def euc4ToProd (x : Euc 4) : Euc 2 × Euc 2 :=
  (WithLp.toLp 2 ![x 0, x 1], WithLp.toLp 2 ![x 2, x 3])

private noncomputable def prodToEuc4 (p : Euc 2 × Euc 2) : Euc 4 :=
  WithLp.toLp 2 ![p.1 0, p.1 1, p.2 0, p.2 1]

private lemma euc4ToProd_prodToEuc4 (p : Euc 2 × Euc 2) : euc4ToProd (prodToEuc4 p) = p := by
  ext i
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

private lemma prodToEuc4_euc4ToProd (x : Euc 4) : prodToEuc4 (euc4ToProd x) = x := by
  ext i
  fin_cases i <;> rfl

private lemma prodToEuc4_smul (c : ℝ) (p : Euc 2 × Euc 2) :
    prodToEuc4 (c • p) = c • prodToEuc4 p := by
  ext i
  fin_cases i <;> simp [prodToEuc4]

private lemma euc4ToProd_smul (c : ℝ) (x : Euc 4) :
    euc4ToProd (c • x) = c • euc4ToProd x := by
  ext i
  · fin_cases i <;> simp [euc4ToProd]
  · fin_cases i <;> simp [euc4ToProd]

private lemma norm_sq_prodToEuc4 (p : Euc 2 × Euc 2) :
    ‖prodToEuc4 p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, prodToEuc4, Fin.sum_univ_four, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]
  change p.1 0 ^ 2 + p.1 1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2 =
    p.1 0 ^ 2 + p.1 1 ^ 2 + (p.2 0 ^ 2 + p.2 1 ^ 2)
  ring

private lemma norm_prodToEuc4_ge_max (p : Euc 2 × Euc 2) :
    max ‖p.1‖ ‖p.2‖ ≤ ‖prodToEuc4 p‖ := by
  refine max_le ?_ ?_
  · have h1 : ‖p.1‖ ^ 2 ≤ ‖prodToEuc4 p‖ ^ 2 := by
      rw [norm_sq_prodToEuc4]; nlinarith [sq_nonneg ‖p.2‖]
    nlinarith [norm_nonneg p.1, norm_nonneg (prodToEuc4 p)]
  · have h2 : ‖p.2‖ ^ 2 ≤ ‖prodToEuc4 p‖ ^ 2 := by
      rw [norm_sq_prodToEuc4]; nlinarith [sq_nonneg ‖p.1‖]
    nlinarith [norm_nonneg p.2, norm_nonneg (prodToEuc4 p)]

private lemma continuous_prodToEuc4 : Continuous prodToEuc4 := by
  have h : Continuous (fun p : Euc 2 × Euc 2 => ![p.1 0, p.1 1, p.2 0, p.2 1]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp h

private lemma continuous_euc4ToProd : Continuous euc4ToProd := by
  refine Continuous.prodMk ?_ ?_
  · have h : Continuous (fun x : Euc 4 => ![x 0, x 1]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (0 : Fin 4)).continuous
      · exact (EuclideanSpace.proj (1 : Fin 4)).continuous
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h
  · have h : Continuous (fun x : Euc 4 => ![x 2, x 3]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (2 : Fin 4)).continuous
      · exact (EuclideanSpace.proj (3 : Fin 4)).continuous
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

/-- Explicit radial homeomorphism `D² × D² ≃ₜ D⁴` rescaling the product max-norm to the
Euclidean `ℓ²`-norm. -/
noncomputable def prodDiscs_homeomorph_ball4 :
    (ClosedUnitBall 2 × ClosedUnitBall 2) ≃ₜ ClosedUnitBall 4 := by
  let f : Euc 2 × Euc 2 → Euc 4 := fun p =>
    if p = 0 then 0 else (max ‖p.1‖ ‖p.2‖ / ‖prodToEuc4 p‖) • prodToEuc4 p
  let g : Euc 4 → Euc 2 × Euc 2 := fun x =>
    if x = 0 then 0 else (‖x‖ / max ‖(euc4ToProd x).1‖ ‖(euc4ToProd x).2‖) • euc4ToProd x
  have hmax_pos : ∀ {p : Euc 2 × Euc 2}, p ≠ 0 → 0 < max ‖p.1‖ ‖p.2‖ := by
    intro p hp
    by_contra hle
    push Not at hle
    have h1 : p.1 = 0 := norm_le_zero_iff.mp (le_trans (le_max_left _ _) hle)
    have h2 : p.2 = 0 := norm_le_zero_iff.mp (le_trans (le_max_right _ _) hle)
    exact hp (Prod.ext h1 h2)
  have hnorm_pos : ∀ {p : Euc 2 × Euc 2}, p ≠ 0 → 0 < ‖prodToEuc4 p‖ := fun {p} hp =>
    lt_of_lt_of_le (hmax_pos hp) (norm_prodToEuc4_ge_max p)
  have hf_norm : ∀ p : Euc 2 × Euc 2, ‖f p‖ = max ‖p.1‖ ‖p.2‖ := by
    intro p
    dsimp only [f]
    split_ifs with hp
    · subst hp; simp
    · have hm := hmax_pos hp
      have hn := hnorm_pos hp
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hm hn), div_mul_cancel₀ _ hn.ne']
  have hg_max : ∀ x : Euc 4, max ‖(g x).1‖ ‖(g x).2‖ = ‖x‖ := by
    intro x
    dsimp only [g]
    split_ifs with hx
    · subst hx; simp
    · have hp : euc4ToProd x ≠ 0 := by
        intro h0
        apply hx
        rw [← prodToEuc4_euc4ToProd x, h0]
        ext i; fin_cases i <;> rfl
      have hm := hmax_pos hp
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hc : 0 < ‖x‖ / max ‖(euc4ToProd x).1‖ ‖(euc4ToProd x).2‖ := div_pos hxpos hm
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
        ← mul_max_of_nonneg _ _ hc.le, div_mul_cancel₀ _ hm.ne']
  have hgf : ∀ p : Euc 2 × Euc 2, g (f p) = p := by
    intro p
    by_cases hp : p = 0
    · subst hp; simp [f, g]
    · have hfp_ne : f p ≠ 0 := by
        intro h0
        have := hf_norm p
        rw [h0, norm_zero] at this
        linarith [hmax_pos hp]
      have hm := hmax_pos hp
      have hn := hnorm_pos hp
      have hc : 0 < max ‖p.1‖ ‖p.2‖ / ‖prodToEuc4 p‖ := div_pos hm hn
      have he : euc4ToProd (f p) = (max ‖p.1‖ ‖p.2‖ / ‖prodToEuc4 p‖) • p := by
        dsimp only [f]
        rw [ite_eq_right hp, euc4ToProd_smul, euc4ToProd_prodToEuc4]
      dsimp only [g]
      rw [ite_eq_right hfp_ne, hf_norm p, he]
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
        ← mul_max_of_nonneg _ _ hc.le, smul_smul]
      have hscal : max ‖p.1‖ ‖p.2‖ / (max ‖p.1‖ ‖p.2‖ / ‖prodToEuc4 p‖ * max ‖p.1‖ ‖p.2‖) *
          (max ‖p.1‖ ‖p.2‖ / ‖prodToEuc4 p‖) = 1 := by
        field_simp [hm.ne', hn.ne']
      rw [hscal, one_smul]
  have hfg : ∀ x : Euc 4, f (g x) = x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [f, g]
    · have hp : euc4ToProd x ≠ 0 := by
        intro h0
        apply hx
        rw [← prodToEuc4_euc4ToProd x, h0]
        ext i; fin_cases i <;> rfl
      have hgx_ne : g x ≠ 0 := by
        intro h0
        have := hg_max x
        rw [h0] at this
        simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, max_self] at this
        exact hx (norm_eq_zero.mp this.symm)
      have hm := hmax_pos hp
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hc : 0 < ‖x‖ / max ‖(euc4ToProd x).1‖ ‖(euc4ToProd x).2‖ := div_pos hxpos hm
      have hpe : prodToEuc4 (g x) = (‖x‖ / max ‖(euc4ToProd x).1‖ ‖(euc4ToProd x).2‖) • x := by
        dsimp only [g]
        rw [ite_eq_right hx, prodToEuc4_smul, prodToEuc4_euc4ToProd]
      dsimp only [f]
      rw [ite_eq_right hgx_ne, hg_max x, hpe, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
      have hscal : ‖x‖ / (‖x‖ / max ‖(euc4ToProd x).1‖ ‖(euc4ToProd x).2‖ * ‖x‖) *
          (‖x‖ / max ‖(euc4ToProd x).1‖ ‖(euc4ToProd x).2‖) = 1 := by
        field_simp [hm.ne', hxpos.ne']
      rw [hscal, one_smul]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p = 0
    · subst hp
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun q hq => ?_⟩
      have hq' : max ‖q.1‖ ‖q.2‖ < ε := by
        rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right, dist_zero_right] at hq
        exact hq
      simpa [f, dist_zero_right, hf_norm q] using hq'
    · have hsc : ContinuousAt (fun q : Euc 2 × Euc 2 => max ‖q.1‖ ‖q.2‖ / ‖prodToEuc4 q‖) p :=
        ((continuous_norm.comp continuous_fst).continuousAt.max
          (continuous_norm.comp continuous_snd).continuousAt).div
          (continuous_norm.comp continuous_prodToEuc4).continuousAt (hnorm_pos hp).ne'
      have hcont : ContinuousAt
          (fun q : Euc 2 × Euc 2 => (max ‖q.1‖ ‖q.2‖ / ‖prodToEuc4 q‖) • prodToEuc4 q) p :=
        hsc.smul continuous_prodToEuc4.continuousAt
      refine hcont.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hp] with q hq
      simp [f, hq]
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun y hy => ?_⟩
      have hy' : ‖y‖ < ε := by simpa [dist_zero_right] using hy
      have hgy : dist (g y) 0 = max ‖(g y).1‖ ‖(g y).2‖ := by
        rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right, dist_zero_right]
      simpa [g, hgy, hg_max y] using hy'
    · have hp : euc4ToProd x ≠ 0 := by
        intro h0
        apply hx
        rw [← prodToEuc4_euc4ToProd x, h0]
        ext i; fin_cases i <;> rfl
      have hsc : ContinuousAt
          (fun y : Euc 4 => ‖y‖ / max ‖(euc4ToProd y).1‖ ‖(euc4ToProd y).2‖) x :=
        continuous_norm.continuousAt.div
          ((continuous_norm.comp (continuous_fst.comp continuous_euc4ToProd)).continuousAt.max
            (continuous_norm.comp (continuous_snd.comp continuous_euc4ToProd)).continuousAt)
          (hmax_pos hp).ne'
      have hcont : ContinuousAt
          (fun y : Euc 4 => (‖y‖ / max ‖(euc4ToProd y).1‖ ‖(euc4ToProd y).2‖) • euc4ToProd y) x :=
        hsc.smul continuous_euc4ToProd.continuousAt
      refine hcont.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      simp [g, hy]
  refine
    { toFun := fun p => ⟨f (p.1.1, p.2.1), by
        rw [mem_closedBall_zero_iff, hf_norm]
        exact max_le (norm_le_one_of_closedUnitBall p.1) (norm_le_one_of_closedUnitBall p.2)⟩
      invFun := fun x =>
        (⟨(g x.1).1, by
            rw [mem_closedBall_zero_iff]
            exact le_trans (le_max_left _ _) ((hg_max x.1).symm ▸ norm_le_one_of_closedUnitBall x)⟩,
         ⟨(g x.1).2, by
            rw [mem_closedBall_zero_iff]
            exact le_trans (le_max_right _ _) ((hg_max x.1).symm ▸ norm_le_one_of_closedUnitBall x)⟩)
      left_inv := fun p => by
        ext1
        · exact Subtype.ext (congrArg Prod.fst (hgf (p.1.1, p.2.1)))
        · exact Subtype.ext (congrArg Prod.snd (hgf (p.1.1, p.2.1)))
      right_inv := fun x => Subtype.ext (hfg x.1)
      continuous_toFun :=
        continuous_induced_rng.mpr
          (hf_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
      continuous_invFun := by
        refine Continuous.prodMk ?_ ?_
        · exact continuous_induced_rng.mpr (continuous_fst.comp (hg_cont.comp continuous_subtype_val))
        · exact continuous_induced_rng.mpr (continuous_snd.comp (hg_cont.comp continuous_subtype_val)) }

/-- Adding a radial collar `[1, 1 + δ]` to the standard 2-handle `D² × D²` along its boundary solid
torus `S¹ × D²` yields `D²(1 + δ) × D²`, which is explicitly homeomorphic to `ClosedUnitBall 4`. -/
noncomputable def handle_add_collar_homeomorph_ball4 {δ : ℝ} (hδ : 0 < δ) :
    (Metric.closedBall (0 : Euc 2) (1 + δ) × ClosedUnitBall 2) ≃ₜ ClosedUnitBall 4 := by
  have hpos : 0 < 1 + δ := by linarith
  let scaleDisc : Metric.closedBall (0 : Euc 2) (1 + δ) ≃ₜ ClosedUnitBall 2 :=
    { toFun := fun z => ⟨(1 + δ)⁻¹ • z.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos)]
        have hz : ‖(z : Euc 2)‖ ≤ 1 + δ := mem_closedBall_zero_iff.mp z.2
        calc
          (1 + δ)⁻¹ * ‖(z : Euc 2)‖ ≤ (1 + δ)⁻¹ * (1 + δ) :=
            mul_le_mul_of_nonneg_left hz (inv_pos.mpr hpos).le
          _ = 1 := inv_mul_cancel₀ hpos.ne'⟩
      invFun := fun z => ⟨(1 + δ) • z.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
        have hz : ‖(z : Euc 2)‖ ≤ 1 := norm_le_one_of_closedUnitBall z
        calc
          (1 + δ) * ‖(z : Euc 2)‖ ≤ (1 + δ) * 1 := mul_le_mul_of_nonneg_left hz hpos.le
          _ = 1 + δ := mul_one _⟩
      left_inv := fun z => by
        apply Subtype.ext
        change (1 + δ) • ((1 + δ)⁻¹ • z.1) = z.1
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      right_inv := fun z => by
        apply Subtype.ext
        change (1 + δ)⁻¹ • ((1 + δ) • z.1) = z.1
        rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      continuous_toFun :=
        continuous_induced_rng.mpr
          ((continuous_const (y := (1 + δ)⁻¹)).smul continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.mpr
          ((continuous_const (y := (1 + δ))).smul continuous_subtype_val) }
  exact (Homeomorph.prodCongr scaleDisc (Homeomorph.refl _)).trans prodDiscs_homeomorph_ball4

/-! ### Radial External Collar Extension `collarExt` (BKKPR Lemma 25.3, p. 392) -/

/-- Radial extension of a subset `Δ ⊆ Ball4` into the external collar up to radius
`1 + 1 / (i + 2)`. -/
def collarExt (Δ : Set (Euc 4)) (i : ℕ) : Set (Euc 4) :=
  Δ ∪ {x : Euc 4 | ∃ (u : Euc 4) (r : ℝ),
    u ∈ Δ ∩ UnitSphere 4 ∧ 1 ≤ r ∧ r ≤ 1 + 1 / ((i : ℝ) + 2) ∧ x = r • u}

lemma subset_collarExt (Δ : Set (Euc 4)) (i : ℕ) : Δ ⊆ collarExt Δ i :=
  Set.subset_union_left

lemma collarExt_inter_ball4 {Δ : Set (Euc 4)} (hΔ : Δ ⊆ Ball4) (i : ℕ) :
    collarExt Δ i ∩ Ball4 = Δ := by
  ext x
  constructor
  · rintro ⟨hx, hxB⟩
    rcases hx with hxΔ | ⟨u, r, ⟨huΔ, huS⟩, hr1, -, rfl⟩
    · exact hxΔ
    · have hnorm_u : ‖u‖ = 1 := by simpa [UnitSphere] using huS
      have hnorm_x : ‖r • u‖ ≤ 1 := mem_closedBall_zero_iff.mp hxB
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hnorm_u, mul_one] at hnorm_x
      have hr : r = 1 := le_antisymm hnorm_x hr1
      simpa [hr] using huΔ
  · intro hxΔ
    exact ⟨Set.subset_union_left hxΔ, hΔ hxΔ⟩

lemma collarExt_subset_openBall2 {Δ : Set (Euc 4)} (hΔ : Δ ⊆ Ball4) (i : ℕ) :
    collarExt Δ i ⊆ Metric.ball (0 : Euc 4) 2 := by
  intro x hx
  rw [mem_ball_zero_iff]
  have hrad : 1 + 1 / ((i : ℝ) + 2) < 2 := by
    have hi : (2 : ℝ) ≤ (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hdiv : 1 / ((i : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hi
    linarith
  rcases hx with hxΔ | ⟨u, r, ⟨-, huS⟩, hr1, hr2, rfl⟩
  · have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hΔ hxΔ)
    linarith
  · have hnorm_u : ‖u‖ = 1 := by simpa [UnitSphere] using huS
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hnorm_u, mul_one]
    exact lt_of_le_of_lt hr2 hrad

lemma collarExt_disjoint_outerBoundary {Δ : Set (Euc 4)} (hΔ : Δ ⊆ Ball4) (i : ℕ) :
    Disjoint (collarExt Δ i) OuterBoundary4 := by
  rw [Set.disjoint_left]
  intro x hx hxO
  have hlt : ‖x‖ < 2 := mem_ball_zero_iff.mp (collarExt_subset_openBall2 hΔ i hx)
  have heq : ‖x‖ = 2 := by simpa [OuterBoundary4] using hxO
  linarith

lemma collarExt_disjoint {Δ₁ Δ₂ : Set (Euc 4)} (h₁ : Δ₁ ⊆ Ball4) (h₂ : Δ₂ ⊆ Ball4)
    (hdisj : Disjoint Δ₁ Δ₂) (i : ℕ) :
    Disjoint (collarExt Δ₁ i) (collarExt Δ₂ i) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  by_cases hnorm : ‖x‖ ≤ 1
  · have hxB : x ∈ Ball4 := mem_closedBall_zero_iff.mpr hnorm
    have h1 : x ∈ Δ₁ := (collarExt_inter_ball4 h₁ i) ▸ ⟨hx₁, hxB⟩
    have h2 : x ∈ Δ₂ := (collarExt_inter_ball4 h₂ i) ▸ ⟨hx₂, hxB⟩
    exact Set.disjoint_left.mp hdisj h1 h2
  · push Not at hnorm
    have hnot1 : x ∉ Δ₁ := fun h => by
      have : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (h₁ h)
      linarith
    have hnot2 : x ∉ Δ₂ := fun h => by
      have : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (h₂ h)
      linarith
    rcases hx₁ with h | ⟨u₁, r₁, ⟨hu₁Δ, hu₁S⟩, hr₁, -, hx_eq₁⟩
    · exact hnot1 h
    rcases hx₂ with h | ⟨u₂, r₂, ⟨hu₂Δ, hu₂S⟩, hr₂, -, hx_eq₂⟩
    · exact hnot2 h
    have hn1 : ‖u₁‖ = 1 := by simpa [UnitSphere] using hu₁S
    have hn2 : ‖u₂‖ = 1 := by simpa [UnitSphere] using hu₂S
    have hr1_eq : r₁ = ‖x‖ := by
      rw [hx_eq₁, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hn1, mul_one]
    have hr2_eq : r₂ = ‖x‖ := by
      rw [hx_eq₂, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hn2, mul_one]
    have hu_eq : u₁ = u₂ := by
      have hsmul : r₁ • u₁ = r₁ • u₂ := by rw [← hx_eq₁, hx_eq₂, hr2_eq, hr1_eq]
      exact smul_right_injective (Euc 4) (by linarith : r₁ ≠ 0) hsmul
    exact Set.disjoint_left.mp hdisj hu₁Δ (hu_eq ▸ hu₂Δ)

/-- **BKKPR Lemma 25.3 (Exact Intersection Preservation)**: Radially extending each stage into the
collar by thickness `1 / (i + 2)` does not change the infinite intersection. -/
theorem collarExt_iInter_eq {f : ℕ → Set (Euc 4)} (hf : ∀ i, f i ⊆ Ball4) :
    (⋂ i : ℕ, collarExt (f i) i) = ⋂ i : ℕ, f i := by
  apply Set.Subset.antisymm
  · intro x hx
    have hnorm_le : ∀ i : ℕ, ‖x‖ ≤ 1 + 1 / ((i : ℝ) + 2) := by
      intro i
      rcases Set.mem_iInter.mp hx i with hxf | ⟨u, r, ⟨-, huS⟩, hr1, hr2, rfl⟩
      · have h1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hf i hxf)
        have hpos : (0 : ℝ) ≤ 1 / ((i : ℝ) + 2) := by positivity
        linarith
      · have hnu : ‖u‖ = 1 := by simpa [UnitSphere] using huS
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hnu, mul_one]
        exact hr2
    have hx1 : ‖x‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      have h1 := hnorm_le N
      have h2 : 1 / ((N : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    have hxB : x ∈ Ball4 := mem_closedBall_zero_iff.mpr hx1
    refine Set.mem_iInter.mpr fun i => ?_
    exact (collarExt_inter_ball4 (hf i) i) ▸ ⟨Set.mem_iInter.mp hx i, hxB⟩
  · exact Set.iInter_mono fun i => subset_collarExt (f i) i

/-- **BKKPR Lemma 25.3 (Proper Nesting into Interior)**: If `Δ' ⊆ interior_{Ball4} Δ`, then
`collarExt Δ' (i + 1) ⊆ interior (collarExt Δ i)` in `ℝ⁴`. -/
theorem collarExt_subset_interior {Δ Δ' : Set (Euc 4)}
    (hΔ' : Δ' ⊆ Ball4)
    (hnest : Δ' ⊆ ((↑) : Ball4 → Euc 4) '' interior (((↑) : Ball4 → Euc 4) ⁻¹' Δ))
    (i : ℕ) :
    collarExt Δ' (i + 1) ⊆ interior (collarExt Δ i) := by
  have hnbhd : ∀ z ∈ Δ', ∃ δ > 0, Metric.ball z δ ∩ Ball4 ⊆ Δ := by
    intro z hz
    obtain ⟨w, hw_int, rfl⟩ := hnest hz
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw_int
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hy' : (⟨y, hy.2⟩ : Ball4) ∈ Metric.ball w δ := by
      simpa [Metric.mem_ball, Subtype.dist_eq] using hy.1
    have hmem : (⟨y, hy.2⟩ : Ball4) ∈ ((↑) : Ball4 → Euc 4) ⁻¹' Δ := interior_subset (hball hy')
    exact hmem
  intro x hx
  by_cases hlt1 : ‖x‖ < 1
  · -- Case A: `‖x‖ < 1` (`x ∈ Δ' ∩ OpenUnitBall 4`)
    have hxB : x ∈ Ball4 := mem_closedBall_zero_iff.mpr hlt1.le
    have hxΔ' : x ∈ Δ' := (collarExt_inter_ball4 hΔ' (i + 1)) ▸ ⟨hx, hxB⟩
    obtain ⟨δ, hδ, hball⟩ := hnbhd x hxΔ'
    let δ' := min δ (1 - ‖x‖)
    have hδ' : 0 < δ' := lt_min hδ (sub_pos.mpr hlt1)
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨δ', hδ', fun y hy => ?_⟩
    have hy_norm : ‖y‖ ≤ 1 := by
      have h1 : ‖y - x‖ < 1 - ‖x‖ := by
        have hlt := lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
        rwa [dist_eq_norm] at hlt
      have h2 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        simpa [add_sub_cancel] using norm_add_le x (y - x)
      linarith
    have hyB : y ∈ Ball4 := mem_closedBall_zero_iff.mpr hy_norm
    have hyδ : y ∈ Metric.ball x δ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _))
    exact Set.subset_union_left (hball ⟨hyδ, hyB⟩)
  · push Not at hlt1
    rcases eq_or_lt_of_le hlt1 with hx1 | hxgt1
    · -- Case B: `‖x‖ = 1` (`x ∈ Δ' ∩ UnitSphere 4`)
      have hxB : x ∈ Ball4 := mem_closedBall_zero_iff.mpr hx1.symm.le
      have hxΔ' : x ∈ Δ' := (collarExt_inter_ball4 hΔ' (i + 1)) ▸ ⟨hx, hxB⟩
      obtain ⟨δ₁, hδ₁, hball⟩ := hnbhd x hxΔ'
      let δ₂ : ℝ := min (min (δ₁ / 3) (1 / ((i : ℝ) + 2))) (1 / 2)
      have hδ₂ : 0 < δ₂ := lt_min (lt_min (by linarith) (by positivity)) (by norm_num)
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨δ₂, hδ₂, fun y hy => ?_⟩
      have hyx : ‖y - x‖ < δ₂ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hyx_δ₁ : ‖y - x‖ < δ₁ / 3 :=
        lt_of_lt_of_le hyx (le_trans (min_le_left _ _) (min_le_left _ _))
      have hyx_rad : ‖y - x‖ < 1 / ((i : ℝ) + 2) :=
        lt_of_lt_of_le hyx (le_trans (min_le_left _ _) (min_le_right _ _))
      by_cases hy_le : ‖y‖ ≤ 1
      · have hyB : y ∈ Ball4 := mem_closedBall_zero_iff.mpr hy_le
        have hyδ : y ∈ Metric.ball x δ₁ := by
          rw [Metric.mem_ball, dist_eq_norm]; linarith
        exact Set.subset_union_left (hball ⟨hyδ, hyB⟩)
      · push Not at hy_le
        have hy_pos : 0 < ‖y‖ := lt_trans zero_lt_one hy_le
        let v : Euc 4 := ‖y‖⁻¹ • y
        have hv_norm : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos),
            inv_mul_cancel₀ hy_pos.ne']
        have hv_ball : v ∈ Ball4 := mem_closedBall_zero_iff.mpr hv_norm.le
        have hv_sphere : v ∈ UnitSphere 4 := mem_sphere_zero_iff_norm.mpr hv_norm
        have hvy : ‖v - y‖ ≤ ‖y - x‖ := by
          have hsub : v - y = (‖y‖⁻¹ - 1) • y := by
            dsimp only [v]; rw [sub_smul, one_smul]
          rw [hsub, norm_smul, Real.norm_eq_abs]
          have h1 : |‖y‖⁻¹ - 1| * ‖y‖ = |(‖y‖⁻¹ - 1) * ‖y‖| := by
            rw [abs_mul, abs_of_pos hy_pos]
          have h2 : (‖y‖⁻¹ - 1) * ‖y‖ = 1 - ‖y‖ := by
            rw [sub_mul, inv_mul_cancel₀ hy_pos.ne', one_mul]
          rw [h1, h2, abs_of_neg (by linarith), neg_sub]
          have h3 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
          linarith
        have hvx : ‖v - x‖ < δ₁ := by
          calc
            ‖v - x‖ = ‖(v - y) + (y - x)‖ := by abel_nf
            _ ≤ ‖v - y‖ + ‖y - x‖ := norm_add_le _ _
            _ ≤ ‖y - x‖ + ‖y - x‖ := add_le_add hvy le_rfl
            _ < δ₁ := by linarith
        have hvΔ : v ∈ Δ := hball ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hvx, hv_ball⟩
        have hy_rad : ‖y‖ ≤ 1 + 1 / ((i : ℝ) + 2) := by
          have h3 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
          linarith
        have hy_eq : y = ‖y‖ • v := by
          dsimp only [v]
          rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
        exact Or.inr ⟨v, ‖y‖, ⟨hvΔ, hv_sphere⟩, hy_le.le, hy_rad, hy_eq⟩
    · -- Case C: `1 < ‖x‖` (`x = r • u` in the exterior collar)
      have hx_not : x ∉ Δ' := fun h => by
        have : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hΔ' h)
        linarith
      rcases hx with h | ⟨u, r, ⟨huΔ', huS⟩, hr1, hr2, rfl⟩
      · exact (hx_not h).elim
      have hnu : ‖u‖ = 1 := by simpa [UnitSphere] using huS
      have hnr : ‖r • u‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hnu, mul_one]
      have hr_gt1 : 1 < r := hnr ▸ hxgt1
      have hrad_lt : 1 + 1 / (((i + 1 : ℕ) : ℝ) + 2) < 1 + 1 / ((i : ℝ) + 2) := by
        have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
        have hlt : (i : ℝ) + 2 < ((i + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
        linarith [one_div_lt_one_div_of_lt hpos hlt]
      have hr_lt : r < 1 + 1 / ((i : ℝ) + 2) := lt_of_le_of_lt hr2 hrad_lt
      obtain ⟨δ₁, hδ₁, hball⟩ := hnbhd u huΔ'
      let V₁ : Set (Euc 4) := {y : Euc 4 | 1 < ‖y‖ ∧ ‖y‖ < 1 + 1 / ((i : ℝ) + 2)}
      have hV₁_open : IsOpen V₁ :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      let dirMap : Euc 4 → Euc 4 := fun y => ‖y‖⁻¹ • y
      have hdir_cont : ContinuousOn dirMap V₁ :=
        (continuous_norm.continuousOn.inv₀ fun y hy => (lt_trans zero_lt_one (by exact hy.1)).ne').smul
          continuousOn_id
      let V : Set (Euc 4) := V₁ ∩ dirMap ⁻¹' Metric.ball u δ₁
      have hV_open : IsOpen V := hdir_cont.isOpen_inter_preimage hV₁_open Metric.isOpen_ball
      have hxV : r • u ∈ V := by
        refine ⟨⟨by rw [hnr]; exact hr_gt1, by rw [hnr]; exact hr_lt⟩, ?_⟩
        simp only [Set.mem_preimage, dirMap, hnr, smul_smul,
          inv_mul_cancel₀ (lt_trans zero_lt_one hr_gt1).ne', one_smul]
        exact Metric.mem_ball_self hδ₁
      refine mem_interior.mpr ⟨V, ?_, hV_open, hxV⟩
      rintro y ⟨⟨hy1, hy2⟩, hyball⟩
      have hy_pos : 0 < ‖y‖ := lt_trans zero_lt_one hy1
      let v : Euc 4 := dirMap y
      have hv_norm : ‖v‖ = 1 := by
        dsimp only [v, dirMap]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos),
          inv_mul_cancel₀ hy_pos.ne']
      have hv_ball : v ∈ Ball4 := mem_closedBall_zero_iff.mpr hv_norm.le
      have hv_sphere : v ∈ UnitSphere 4 := mem_sphere_zero_iff_norm.mpr hv_norm
      have hvΔ : v ∈ Δ := hball ⟨hyball, hv_ball⟩
      have hy_eq : y = ‖y‖ • v := by
        dsimp only [v, dirMap]
        rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
      exact Or.inr ⟨v, ‖y‖, ⟨hvΔ, hv_sphere⟩, hy1.le, hy2.le, hy_eq⟩

/-- A boundary-touching defining sequence on `Ball4` whose radial collar extensions
`collarExt Δ i ⊆ CollaredBall4` are embedded closed 4-balls (BKKPR Lemma 25.3 setup). -/
structure CollaredDefiningSequence where
  stage : ℕ → Finset (Set (Euc 4))
  subset_ball4 : ∀ i, ∀ Δ ∈ stage i, Δ ⊆ Ball4
  pairwiseDisjoint : ∀ i, (stage i : Set (Set (Euc 4))).PairwiseDisjoint id
  nested_ball4 : ∀ i, ∀ Δ' ∈ stage (i + 1),
    ∃ Δ ∈ stage i, Δ' ⊆ ((↑) : Ball4 → Euc 4) '' interior (((↑) : Ball4 → Euc 4) ⁻¹' Δ)
  collarExt_ball : ∀ (i : ℕ), stage i → EmbeddedClosedBall CollaredBall4 4
  collarExt_ball_carrier : ∀ i (Δ : stage i),
    (collarExt_ball i Δ).carrier = ((↑) : CollaredBall4 → Euc 4) ⁻¹' collarExt Δ.1 i
  collarExt_ball_openCore : ∀ i (Δ : stage i),
    (collarExt_ball i Δ).openCore = ((↑) : CollaredBall4 → Euc 4) ⁻¹' interior (collarExt Δ.1 i)

namespace CollaredDefiningSequence

/-- The decomposition on `Ball4` defined by the nested intersections of `S.stage`. -/
def ball4Decomp (S : CollaredDefiningSequence) : Decomposition Ball4 where
  elements :=
    {E : Set Ball4 | ∃ f : ℕ → Set (Euc 4),
      (∀ i, f i ∈ S.stage i) ∧ (∀ i, f (i + 1) ⊆ f i) ∧
      E = ((↑) : Ball4 → Euc 4) ⁻¹' (⋂ i, f i)}
  pairwiseDisjoint := by
    rintro E₁ ⟨f₁, hf₁, -, rfl⟩ E₂ ⟨f₂, hf₂, -, rfl⟩ hne
    show Disjoint (((↑) : Ball4 → Euc 4) ⁻¹' ⋂ i, f₁ i) (((↑) : Ball4 → Euc 4) ⁻¹' ⋂ i, f₂ i)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    have hEq : f₁ = f₂ := funext fun i => by
      by_contra hneq
      exact Set.disjoint_left.mp (S.pairwiseDisjoint i (hf₁ i) (hf₂ i) hneq)
        (Set.mem_iInter.mp hx₁ i) (Set.mem_iInter.mp hx₂ i)
    rw [hEq]

/-- The same decomposition regarded as a decomposition of `CollaredBall4` (with singletons in
the external collar). -/
def collaredDecomp (S : CollaredDefiningSequence) : Decomposition CollaredBall4 where
  elements :=
    {E : Set CollaredBall4 | ∃ f : ℕ → Set (Euc 4),
      (∀ i, f i ∈ S.stage i) ∧ (∀ i, f (i + 1) ⊆ f i) ∧
      E = ((↑) : CollaredBall4 → Euc 4) ⁻¹' (⋂ i, f i)}
  pairwiseDisjoint := by
    rintro E₁ ⟨f₁, hf₁, -, rfl⟩ E₂ ⟨f₂, hf₂, -, rfl⟩ hne
    show Disjoint (((↑) : CollaredBall4 → Euc 4) ⁻¹' ⋂ i, f₁ i)
      (((↑) : CollaredBall4 → Euc 4) ⁻¹' ⋂ i, f₂ i)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    have hEq : f₁ = f₂ := funext fun i => by
      by_contra hneq
      exact Set.disjoint_left.mp (S.pairwiseDisjoint i (hf₁ i) (hf₂ i) hneq)
        (Set.mem_iInter.mp hx₁ i) (Set.mem_iInter.mp hx₂ i)
    rw [hEq]

private def extSet (i : ℕ) (Δ : Set (Euc 4)) : Set CollaredBall4 :=
  ((↑) : CollaredBall4 → Euc 4) ⁻¹' collarExt Δ i

private lemma extSet_injOn (S : CollaredDefiningSequence) (i : ℕ) :
    Set.InjOn (extSet i) (S.stage i) := by
  intro Δ₁ hΔ₁ Δ₂ hΔ₂ hEq
  have h1 := S.subset_ball4 i Δ₁ hΔ₁
  have h2 := S.subset_ball4 i Δ₂ hΔ₂
  ext x
  constructor
  · intro hx
    have hxC : x ∈ CollaredBall4 :=
      Metric.ball_subset_closedBall (collarExt_subset_openBall2 h1 i (subset_collarExt Δ₁ i hx))
    have hmem : (⟨x, hxC⟩ : CollaredBall4) ∈ extSet i Δ₂ :=
      hEq ▸ subset_collarExt Δ₁ i hx
    exact (collarExt_inter_ball4 h2 i) ▸ ⟨hmem, h1 hx⟩
  · intro hx
    have hxC : x ∈ CollaredBall4 :=
      Metric.ball_subset_closedBall (collarExt_subset_openBall2 h2 i (subset_collarExt Δ₂ i hx))
    have hmem : (⟨x, hxC⟩ : CollaredBall4) ∈ extSet i Δ₁ :=
      hEq.symm ▸ subset_collarExt Δ₂ i hx
    exact (collarExt_inter_ball4 h1 i) ▸ ⟨hmem, h2 hx⟩

/-- Extending `S` radially into the collar produces a `ProperlyNestedBallSequence` in
`CollaredBall4`. -/
noncomputable def toProperlyNestedBallSequence (S : CollaredDefiningSequence) :
    ProperlyNestedBallSequence CollaredBall4 4 := by
  classical
  let st : ℕ → Finset (Set CollaredBall4) := fun i => (S.stage i).image (extSet i)
  have hmem_iff : ∀ i B, B ∈ st i ↔ ∃ Δ ∈ S.stage i, extSet i Δ = B :=
    fun i B => Finset.mem_image
  refine
    { stage := st
      pairwiseDisjoint := ?_
      ball := fun i B =>
        let Δ := ((hmem_iff i B.1).mp B.2).choose
        let hΔ := ((hmem_iff i B.1).mp B.2).choose_spec.1
        S.collarExt_ball i ⟨Δ, hΔ⟩
      ball_carrier := ?_
      nested_interior := ?_ }
  · intro i B₁ hB₁ B₂ hB₂ hne
    rcases (hmem_iff i B₁).mp hB₁ with ⟨Δ₁, hΔ₁, rfl⟩
    rcases (hmem_iff i B₂).mp hB₂ with ⟨Δ₂, hΔ₂, rfl⟩
    have hΔne : Δ₁ ≠ Δ₂ := fun h => hne (by rw [h])
    show Disjoint (extSet i Δ₁) (extSet i Δ₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp
      (collarExt_disjoint (S.subset_ball4 i Δ₁ hΔ₁) (S.subset_ball4 i Δ₂ hΔ₂)
        (S.pairwiseDisjoint i hΔ₁ hΔ₂ hΔne) i) hx₁ hx₂
  · intro i B
    dsimp only
    rw [S.collarExt_ball_carrier]
    exact ((hmem_iff i B.1).mp B.2).choose_spec.2
  · intro i B'
    rcases (hmem_iff (i + 1) B'.1).mp B'.2 with ⟨Δ', hΔ', hB'eq⟩
    obtain ⟨Δ, hΔ, hnest⟩ := S.nested_ball4 i Δ' hΔ'
    let B : st i := ⟨extSet i Δ, (hmem_iff i _).mpr ⟨Δ, hΔ, rfl⟩⟩
    refine ⟨B, ?_⟩
    dsimp only
    rw [S.collarExt_ball_openCore]
    have hch : ((hmem_iff i B.1).mp B.2).choose = Δ :=
      S.extSet_injOn i ((hmem_iff i B.1).mp B.2).choose_spec.1 hΔ
        ((hmem_iff i B.1).mp B.2).choose_spec.2
    have hsub_eq : (⟨((hmem_iff i B.1).mp B.2).choose,
        ((hmem_iff i B.1).mp B.2).choose_spec.1⟩ : S.stage i) = ⟨Δ, hΔ⟩ := Subtype.ext hch
    rw [hsub_eq, ← hB'eq]
    intro x hx
    exact collarExt_subset_interior (S.subset_ball4 (i + 1) Δ' hΔ') hnest i hx

/-- The decomposition defined by the collar-extended sequence equals `S.collaredDecomp`. -/
theorem toProperlyNestedBallSequence_decomp_eq (S : CollaredDefiningSequence) :
    S.toProperlyNestedBallSequence.decomp = S.collaredDecomp := by
  classical
  have hE : S.toProperlyNestedBallSequence.decomp.elements = S.collaredDecomp.elements := by
    ext E
    constructor
    · rintro ⟨g, hg, hg_anti, rfl⟩
      have hchoose : ∀ i, ∃ Δ ∈ S.stage i, extSet i Δ = g i := fun i =>
        Finset.mem_image.mp (hg i)
      choose f hf hfg using hchoose
      have hf_anti : ∀ i, f (i + 1) ⊆ f i := by
        intro i x hx
        have hxC : x ∈ CollaredBall4 :=
          Metric.ball_subset_closedBall
            (collarExt_subset_openBall2 (S.subset_ball4 (i + 1) (f (i + 1)) (hf (i + 1)))
              (i + 1) (subset_collarExt _ _ hx))
        have hmem1 : (⟨x, hxC⟩ : CollaredBall4) ∈ g (i + 1) :=
          hfg (i + 1) ▸ subset_collarExt _ _ hx
        have hmem2 : (⟨x, hxC⟩ : CollaredBall4) ∈ extSet i (f i) :=
          hfg i ▸ hg_anti i hmem1
        exact (collarExt_inter_ball4 (S.subset_ball4 i (f i) (hf i)) i) ▸
          ⟨hmem2, S.subset_ball4 (i + 1) (f (i + 1)) (hf (i + 1)) hx⟩
      refine ⟨f, hf, hf_anti, ?_⟩
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage]
      have h1 : (∀ i, x ∈ g i) ↔ x.1 ∈ ⋂ i, collarExt (f i) i := by
        simp only [Set.mem_iInter]
        exact forall_congr' fun i => by rw [← hfg i]; rfl
      rw [h1, collarExt_iInter_eq (fun i => S.subset_ball4 i (f i) (hf i)), Set.mem_iInter]
    · rintro ⟨f, hf, hf_anti, rfl⟩
      refine ⟨fun i => extSet i (f i),
        fun i => Finset.mem_image.mpr ⟨f i, hf i, rfl⟩,
        fun i x hx => ?_, ?_⟩
      · obtain ⟨Δ, hΔ, hnest⟩ := S.nested_ball4 i (f (i + 1)) (hf (i + 1))
        have hΔ_eq : Δ = f i := by
          have hne : (extSet (i + 1) (f (i + 1))).Nonempty := by
            have hcar : (S.collarExt_ball (i + 1) ⟨f (i + 1), hf (i + 1)⟩).carrier =
                extSet (i + 1) (f (i + 1)) :=
              S.collarExt_ball_carrier (i + 1) ⟨f (i + 1), hf (i + 1)⟩
            rw [← hcar]
            exact (S.collarExt_ball (i + 1) ⟨f (i + 1), hf (i + 1)⟩).nonempty_carrier
          obtain ⟨y, hy⟩ := hne
          have hy' : y.1 ∈ collarExt Δ i :=
            interior_subset (collarExt_subset_interior
              (S.subset_ball4 (i + 1) (f (i + 1)) (hf (i + 1))) hnest i hy)
          have hyf : y.1 ∈ collarExt (f i) i := by
            rcases hy with hy1 | ⟨u, r, ⟨hu1, huS⟩, hr1, hr2, heq⟩
            · exact Set.subset_union_left (hf_anti i hy1)
            · have hrad : 1 + 1 / (((i + 1 : ℕ) : ℝ) + 2) ≤ 1 + 1 / ((i : ℝ) + 2) := by
                have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
                have hle : (i : ℝ) + 2 ≤ ((i + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
                linarith [one_div_le_one_div_of_le hpos hle]
              exact Or.inr ⟨u, r, ⟨hf_anti i hu1, huS⟩, hr1, le_trans hr2 hrad, heq⟩
          by_contra hne'
          exact Set.disjoint_left.mp
            (collarExt_disjoint (S.subset_ball4 i Δ hΔ) (S.subset_ball4 i (f i) (hf i))
              (S.pairwiseDisjoint i hΔ (hf i) hne') i) hy' hyf
        subst hΔ_eq
        have hmem : x.1 ∈ collarExt (f i) i :=
          interior_subset (collarExt_subset_interior
            (S.subset_ball4 (i + 1) (f (i + 1)) (hf (i + 1))) hnest i hx)
        exact hmem
      · ext x
        have heq := collarExt_iInter_eq (fun i => S.subset_ball4 i (f i) (hf i))
        have hxiff : x.1 ∈ ⋂ i, f i ↔ x.1 ∈ ⋂ i, collarExt (f i) i := by rw [heq]
        simpa only [Set.mem_preimage, Set.mem_iInter, extSet] using hxiff
  cases h1 : S.toProperlyNestedBallSequence.decomp with
  | mk e1 p1 =>
    cases h2 : S.collaredDecomp with
    | mk e2 p2 =>
      simp only [h1, h2] at hE
      subst hE
      rfl

/-- **BKKPR Lemma 25.3 (Concrete Form)**: For any `CollaredDefiningSequence S` on `Ball4`, the
collared quotient `CollaredBall4 / D` is homeomorphic to `CollaredBall4` fixing `OuterBoundary4`,
and hence homeomorphic to `Ball4` sending `2 • u ↦ u` for all `u ∈ UnitSphere 4`. -/
theorem collared_ball_quotient_homeomorph_ball4 (S : CollaredDefiningSequence) :
    ∃ h : S.collaredDecomp.QuotSpace ≃ₜ Ball4,
      ∀ u : UnitSphere 4, h (S.collaredDecomp.proj (outerSphereToCollared u)) = sphereToBall4 u := by
  let P := S.toProperlyNestedBallSequence
  let A : Set CollaredBall4 := ((↑) : CollaredBall4 → Euc 4) ⁻¹' OuterBoundary4
  have hA : ∀ B ∈ P.stage 0, Disjoint B A := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨Δ, hΔ, rfl⟩
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp
      (collarExt_disjoint_outerBoundary (S.subset_ball4 0 Δ hΔ) 0) hx₁ hx₂
  obtain ⟨e₁, he₁⟩ := P.properlyNestedBallSequence_homeomorph A hA
  have htransfer : ∀ (D₁ D₂ : Decomposition CollaredBall4), D₁ = D₂ →
      (∃ e : CollaredBall4 ≃ₜ D₁.QuotSpace, ∀ x ∈ A, e x = D₁.proj x) →
      (∃ e : CollaredBall4 ≃ₜ D₂.QuotSpace, ∀ x ∈ A, e x = D₂.proj x) := by
    rintro D₁ _ rfl h; exact h
  obtain ⟨e₂, he₂⟩ := htransfer P.decomp S.collaredDecomp
    S.toProperlyNestedBallSequence_decomp_eq ⟨e₁, he₁⟩
  refine ⟨e₂.symm.trans collaredBall4_homeomorph_ball4, fun u => ?_⟩
  have huA : outerSphereToCollared u ∈ A := outerSphereToCollared_mem_outerBoundary u
  change collaredBall4_homeomorph_ball4 (e₂.symm (S.collaredDecomp.proj (outerSphereToCollared u))) =
    sphereToBall4 u
  rw [← he₂ _ huA, e₂.symm_apply_apply, collaredBall4_homeomorph_ball4_outer]

end CollaredDefiningSequence

export CollaredDefiningSequence (collared_ball_quotient_homeomorph_ball4)

end ConcreteCollar4D

/-! ## Section 4: Collar Gluing, Boundary Repositioning (Lemma 25.2),
and the Full Collar Adding Lemma (Lemma 25.1 / 26.11) -/

section CollarGluing

/-- Equivalence relation gluing `B × [0, 1]` onto `Y` along `i : B → Y` via `inl (i b) ~ inr (b, 0)`. -/
def AttachCollarRel {Y B : Type*} (i : B → Y) :
    (Y ⊕ (B × I)) → (Y ⊕ (B × I)) → Prop
  | Sum.inl y₁, Sum.inl y₂ => y₁ = y₂
  | Sum.inl y, Sum.inr (b, t) => t = 0 ∧ y = i b
  | Sum.inr (b, t), Sum.inl y => t = 0 ∧ y = i b
  | Sum.inr (b₁, t₁), Sum.inr (b₂, t₂) =>
      (b₁ = b₂ ∧ t₁ = t₂) ∨ (t₁ = 0 ∧ t₂ = 0 ∧ i b₁ = i b₂)

/-- `Setoid` for attaching an external collar `B × [0, 1]` along `i : B → Y`. -/
def AttachCollarSetoid {Y B : Type*} (i : B → Y) : Setoid (Y ⊕ (B × I)) where
  r := AttachCollarRel i
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (y | ⟨b, t⟩)
      · exact rfl
      · exact Or.inl ⟨rfl, rfl⟩
    · rintro (y₁ | ⟨b₁, t₁⟩) (y₂ | ⟨b₂, t₂⟩) h
      · exact h.symm
      · exact h
      · exact h
      · rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨h2, h1, h3.symm⟩
    · rintro (y₁ | ⟨b₁, t₁⟩) (y₂ | ⟨b₂, t₂⟩) (y₃ | ⟨b₃, t₃⟩) h12 h23
      · exact h12.trans h23
      · exact ⟨h23.1, h12.trans h23.2⟩
      · exact h12.2.trans h23.2.symm
      · rcases h23 with ⟨rfl, rfl⟩ | ⟨-, ht3, hi⟩
        · exact h12
        · exact ⟨ht3, h12.2.trans hi⟩
      · exact ⟨h12.1, h23.symm.trans h12.2⟩
      · exact Or.inr ⟨h12.1, h23.1, h12.2.symm.trans h23.2⟩
      · rcases h12 with ⟨rfl, rfl⟩ | ⟨ht1, -, hi⟩
        · exact h23
        · exact ⟨ht1, h23.2.trans hi.symm⟩
      · rcases h12 with ⟨rfl, rfl⟩ | ⟨ht1, ht2, hi12⟩
        · exact h23
        · rcases h23 with ⟨rfl, rfl⟩ | ⟨-, ht3, hi23⟩
          · exact Or.inr ⟨ht1, ht2, hi12⟩
          · exact Or.inr ⟨ht1, ht3, hi12.trans hi23⟩

/-- The externally collared space `Y ∪_{i} (B × [0, 1])`. -/
abbrev AttachCollar (Y B : Type*) [TopologicalSpace Y] [TopologicalSpace B] (i : B → Y) :=
  Quotient (AttachCollarSetoid i)

/-- Canonical quotient map `Y ⊕ (B × I) → AttachCollar Y B i`. -/
def attachCollarProj {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B] (i : B → Y) :
    Y ⊕ (B × I) → AttachCollar Y B i :=
  Quotient.mk (AttachCollarSetoid i)

/-- Inclusion of `Y` into `AttachCollar Y B i`. -/
def attachCollarInl {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B] (i : B → Y) (y : Y) :
    AttachCollar Y B i :=
  attachCollarProj i (Sum.inl y)

/-- Inclusion of the collar `B × [0, 1]` into `AttachCollar Y B i`. -/
def attachCollarInr {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B] (i : B → Y)
    (p : B × I) : AttachCollar Y B i :=
  attachCollarProj i (Sum.inr p)

lemma isQuotientMap_attachCollarProj {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    (i : B → Y) :
    IsQuotientMap (attachCollarProj i) :=
  isQuotientMap_quotient_mk'

lemma attachCollarInl_injective {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    (i : B → Y) :
    Function.Injective (attachCollarInl i) := fun _ _ h => Quotient.exact h

/-- Pushforward of a decomposition `D` of `X` into `AttachCollar X B i` (treating points in the
open external collar as singletons). -/
def extendDecompToCollar {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (D : Decomposition X) (i : B → X) :
    Decomposition (AttachCollar X B i) where
  elements := (fun Δ => attachCollarInl i '' Δ) '' D.elements
  pairwiseDisjoint := by
    rintro _ ⟨Δ₁, hΔ₁, rfl⟩ _ ⟨Δ₂, hΔ₂, rfl⟩ hne
    have hΔne : Δ₁ ≠ Δ₂ := fun h => hne (by rw [h])
    show Disjoint (attachCollarInl i '' Δ₁) (attachCollarInl i '' Δ₂)
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hx : x₂ = x₁ := attachCollarInl_injective i heq
    exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ₁ hΔ₂ hΔne) hx₁ (hx ▸ hx₂)

/-- Functoriality of `AttachCollar` under homeomorphisms `eY : Y₁ ≃ₜ Y₂`, `eB : B₁ ≃ₜ B₂`
commuting with the attaching maps `i₁, i₂`. -/
noncomputable def attachCollar_map_homeomorph
    {Y₁ Y₂ B₁ B₂ : Type*}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace B₁] [TopologicalSpace B₂]
    {i₁ : B₁ → Y₁} {i₂ : B₂ → Y₂}
    (eY : Y₁ ≃ₜ Y₂) (eB : B₁ ≃ₜ B₂)
    (hcomm : ∀ b : B₁, eY (i₁ b) = i₂ (eB b)) :
    { e : AttachCollar Y₁ B₁ i₁ ≃ₜ AttachCollar Y₂ B₂ i₂ //
      (∀ y, e (attachCollarInl i₁ y) = attachCollarInl i₂ (eY y)) ∧
      (∀ b t, e (attachCollarInr i₁ (b, t)) = attachCollarInr i₂ (eB b, t)) } := by
  let Φ : (Y₁ ⊕ (B₁ × I)) ≃ₜ (Y₂ ⊕ (B₂ × I)) :=
    Homeomorph.sumCongr eY (Homeomorph.prodCongr eB (Homeomorph.refl I))
  have hp : IsQuotientMap (attachCollarProj i₁) := isQuotientMap_attachCollarProj i₁
  have hq : IsQuotientMap (attachCollarProj i₂ ∘ Φ) :=
    (isQuotientMap_attachCollarProj i₂).comp Φ.isQuotientMap
  have hker : ∀ a₁ a₂, attachCollarProj i₁ a₁ = attachCollarProj i₁ a₂ ↔
      attachCollarProj i₂ (Φ a₁) = attachCollarProj i₂ (Φ a₂) := by
    intro a₁ a₂
    simp only [attachCollarProj, Quotient.eq]
    cases a₁ with
    | inl y₁ =>
      cases a₂ with
      | inl y₂ =>
        change y₁ = y₂ ↔ eY y₁ = eY y₂
        exact eY.injective.eq_iff.symm
      | inr p₂ =>
        rcases p₂ with ⟨b₂, t₂⟩
        change (t₂ = 0 ∧ y₁ = i₁ b₂) ↔ (t₂ = 0 ∧ eY y₁ = i₂ (eB b₂))
        rw [← hcomm b₂, eY.injective.eq_iff]
    | inr p₁ =>
      rcases p₁ with ⟨b₁, t₁⟩
      cases a₂ with
      | inl y₂ =>
        change (t₁ = 0 ∧ y₂ = i₁ b₁) ↔ (t₁ = 0 ∧ eY y₂ = i₂ (eB b₁))
        rw [← hcomm b₁, eY.injective.eq_iff]
      | inr p₂ =>
        rcases p₂ with ⟨b₂, t₂⟩
        change ((b₁ = b₂ ∧ t₁ = t₂) ∨ (t₁ = 0 ∧ t₂ = 0 ∧ i₁ b₁ = i₁ b₂)) ↔
          ((eB b₁ = eB b₂ ∧ t₁ = t₂) ∨ (t₁ = 0 ∧ t₂ = 0 ∧ i₂ (eB b₁) = i₂ (eB b₂)))
        rw [← hcomm b₁, ← hcomm b₂, eY.injective.eq_iff, eB.injective.eq_iff]
  obtain ⟨e, he⟩ := homeomorphOfQuotientMaps hp hq hker
  exact ⟨e, fun y => he (Sum.inl y), fun b t => he (Sum.inr (b, t))⟩

/-- **BKKPR Equation (25.1), second identification**: When a decomposition `D'` of `X` has
singleton boundary elements (i.e., `D'.proj ∘ i` is injective), attaching an external collar to
`X / D'` is canonically homeomorphic to quotienting the externally collared space `X ∪_i (B × I)`
by `D'`. -/
noncomputable def attachCollar_quotient_homeomorph
    {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (D' : Decomposition X) (i : B → X)
    (hinj : Function.Injective (fun b => D'.proj (i b))) :
    { e : AttachCollar D'.QuotSpace B (D'.proj ∘ i) ≃ₜ (extendDecompToCollar D' i).QuotSpace //
      (∀ x, e (attachCollarInl (D'.proj ∘ i) (D'.proj x)) =
        (extendDecompToCollar D' i).proj (attachCollarInl i x)) ∧
      (∀ b t, e (attachCollarInr (D'.proj ∘ i) (b, t)) =
        (extendDecompToCollar D' i).proj (attachCollarInr i (b, t))) } := by
  let p₁ : X ⊕ (B × I) → AttachCollar D'.QuotSpace B (D'.proj ∘ i) :=
    attachCollarProj (D'.proj ∘ i) ∘ Sum.map D'.proj id
  let p₂ : X ⊕ (B × I) → (extendDecompToCollar D' i).QuotSpace :=
    (extendDecompToCollar D' i).proj ∘ attachCollarProj i
  have hp₁ : IsQuotientMap p₁ :=
    (isQuotientMap_attachCollarProj _).comp
      (isQuotientMap_sumMap D'.proj_isQuotientMap IsQuotientMap.id)
  have hp₂ : IsQuotientMap p₂ :=
    (extendDecompToCollar D' i).proj_isQuotientMap.comp (isQuotientMap_attachCollarProj i)
  have hrel_inl : ∀ x₁ x₂ : X,
      (extendDecompToCollar D' i).rel (attachCollarInl i x₁) (attachCollarInl i x₂) ↔ D'.rel x₁ x₂ := by
    intro x₁ x₂
    constructor
    · rintro (heq | ⟨_, ⟨Δ, hΔ, rfl⟩, ⟨a₁, ha₁, h1⟩, ⟨a₂, ha₂, h2⟩⟩)
      · exact Or.inl (attachCollarInl_injective i heq)
      · rw [attachCollarInl_injective i h1] at ha₁
        rw [attachCollarInl_injective i h2] at ha₂
        exact Or.inr ⟨Δ, hΔ, ha₁, ha₂⟩
    · rintro (rfl | ⟨Δ, hΔ, hx₁, hx₂⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨attachCollarInl i '' Δ, ⟨Δ, hΔ, rfl⟩, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
  have hnot_inl_of_pos : ∀ (b : B) (t : I), t ≠ 0 →
      ∀ x : X, attachCollarInr i (b, t) ≠ attachCollarInl i x := by
    intro b t ht x h
    have hrel : AttachCollarRel i (Sum.inr (b, t)) (Sum.inl x) := Quotient.exact h
    exact ht hrel.1
  have hker : ∀ a₁ a₂, p₁ a₁ = p₁ a₂ ↔ p₂ a₁ = p₂ a₂ := by
    intro a₁ a₂
    change attachCollarProj (D'.proj ∘ i) (Sum.map D'.proj id a₁) =
        attachCollarProj (D'.proj ∘ i) (Sum.map D'.proj id a₂) ↔
      (extendDecompToCollar D' i).proj (attachCollarProj i a₁) =
        (extendDecompToCollar D' i).proj (attachCollarProj i a₂)
    rw [Decomposition.proj_eq_iff]
    cases a₁ with
    | inl x₁ =>
      cases a₂ with
      | inl x₂ =>
        change Quotient.mk (AttachCollarSetoid (D'.proj ∘ i)) (Sum.inl (D'.proj x₁)) =
            Quotient.mk (AttachCollarSetoid (D'.proj ∘ i)) (Sum.inl (D'.proj x₂)) ↔ _
        rw [Quotient.eq]
        change D'.proj x₁ = D'.proj x₂ ↔
          (extendDecompToCollar D' i).rel (attachCollarInl i x₁) (attachCollarInl i x₂)
        rw [D'.proj_eq_iff, hrel_inl]
      | inr q₂ =>
        rcases q₂ with ⟨b₂, t₂⟩
        change Quotient.mk (AttachCollarSetoid (D'.proj ∘ i)) (Sum.inl (D'.proj x₁)) =
            Quotient.mk (AttachCollarSetoid (D'.proj ∘ i)) (Sum.inr (b₂, t₂)) ↔ _
        rw [Quotient.eq]
        change (t₂ = 0 ∧ D'.proj x₁ = D'.proj (i b₂)) ↔
          (extendDecompToCollar D' i).rel (attachCollarInl i x₁) (attachCollarInr i (b₂, t₂))
        constructor
        · rintro ⟨rfl, hEq⟩
          have hglue : attachCollarInr i (b₂, 0) = attachCollarInl i (i b₂) :=
            Quotient.sound ⟨rfl, rfl⟩
          rw [hglue, hrel_inl]
          exact D'.proj_eq_iff.mp hEq
        · intro hrel
          by_cases ht : t₂ = 0
          · subst ht
            have hglue : attachCollarInr i (b₂, 0) = attachCollarInl i (i b₂) :=
              Quotient.sound ⟨rfl, rfl⟩
            rw [hglue, hrel_inl] at hrel
            exact ⟨rfl, D'.proj_eq_iff.mpr hrel⟩
          · exfalso
            rcases hrel with heq | ⟨_, ⟨Δ, -, rfl⟩, -, ⟨x₂, -, hx₂⟩⟩
            · exact hnot_inl_of_pos b₂ t₂ ht x₁ heq.symm
            · exact hnot_inl_of_pos b₂ t₂ ht x₂ hx₂.symm
    | inr q₁ =>
      rcases q₁ with ⟨b₁, t₁⟩
      cases a₂ with
      | inl x₂ =>
        change Quotient.mk (AttachCollarSetoid (D'.proj ∘ i)) (Sum.inr (b₁, t₁)) =
            Quotient.mk (AttachCollarSetoid (D'.proj ∘ i)) (Sum.inl (D'.proj x₂)) ↔ _
        rw [Quotient.eq]
        change (t₁ = 0 ∧ D'.proj x₂ = D'.proj (i b₁)) ↔
          (extendDecompToCollar D' i).rel (attachCollarInr i (b₁, t₁)) (attachCollarInl i x₂)
        constructor
        · rintro ⟨rfl, hEq⟩
          have hglue : attachCollarInr i (b₁, 0) = attachCollarInl i (i b₁) :=
            Quotient.sound ⟨rfl, rfl⟩
          rw [hglue, hrel_inl]
          exact D'.proj_eq_iff.mp hEq.symm
        · intro hrel
          by_cases ht : t₁ = 0
          · subst ht
            have hglue : attachCollarInr i (b₁, 0) = attachCollarInl i (i b₁) :=
              Quotient.sound ⟨rfl, rfl⟩
            rw [hglue, hrel_inl] at hrel
            exact ⟨rfl, (D'.proj_eq_iff.mpr hrel).symm⟩
          · exfalso
            rcases hrel with heq | ⟨_, ⟨Δ, -, rfl⟩, ⟨x₁, -, hx₁⟩, -⟩
            · exact hnot_inl_of_pos b₁ t₁ ht x₂ heq
            · exact hnot_inl_of_pos b₁ t₁ ht x₁ hx₁.symm
      | inr q₂ =>
        rcases q₂ with ⟨b₂, t₂⟩
        change Quotient.mk (AttachCollarSetoid (D'.proj ∘ i)) (Sum.inr (b₁, t₁)) =
            Quotient.mk (AttachCollarSetoid (D'.proj ∘ i)) (Sum.inr (b₂, t₂)) ↔ _
        rw [Quotient.eq]
        change ((b₁ = b₂ ∧ t₁ = t₂) ∨ (t₁ = 0 ∧ t₂ = 0 ∧ D'.proj (i b₁) = D'.proj (i b₂))) ↔
          (extendDecompToCollar D' i).rel (attachCollarInr i (b₁, t₁)) (attachCollarInr i (b₂, t₂))
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, hEq⟩)
          · exact Or.inl rfl
          · have hb : b₁ = b₂ := hinj hEq
            subst hb
            exact Or.inl rfl
        · intro hrel
          rcases hrel with heq | ⟨_, ⟨Δ, hΔ, rfl⟩, ⟨x₁, hx₁Δ, hx₁⟩, ⟨x₂, hx₂Δ, hx₂⟩⟩
          · have hq : AttachCollarRel i (Sum.inr (b₁, t₁)) (Sum.inr (b₂, t₂)) := Quotient.exact heq
            rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hi⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl, congrArg D'.proj hi⟩
          · have ht1 : t₁ = 0 := by
              by_contra ht; exact hnot_inl_of_pos b₁ t₁ ht x₁ hx₁.symm
            have ht2 : t₂ = 0 := by
              by_contra ht; exact hnot_inl_of_pos b₂ t₂ ht x₂ hx₂.symm
            subst ht1; subst ht2
            have h1 : attachCollarInr i (b₁, 0) = attachCollarInl i (i b₁) :=
              Quotient.sound ⟨rfl, rfl⟩
            have h2 : attachCollarInr i (b₂, 0) = attachCollarInl i (i b₂) :=
              Quotient.sound ⟨rfl, rfl⟩
            have hrel_orig : (extendDecompToCollar D' i).rel (attachCollarInl i (i b₁))
                (attachCollarInl i (i b₂)) := by
              rw [← h1, ← h2]
              exact Or.inr ⟨attachCollarInl i '' Δ, ⟨Δ, hΔ, rfl⟩,
                ⟨x₁, hx₁Δ, hx₁⟩, ⟨x₂, hx₂Δ, hx₂⟩⟩
            have hEq : D'.proj (i b₁) = D'.proj (i b₂) :=
              D'.proj_eq_iff.mpr ((hrel_inl _ _).mp hrel_orig)
            exact Or.inr ⟨rfl, rfl, hEq⟩
  obtain ⟨e, he⟩ := homeomorphOfQuotientMaps hp₁ hp₂ hker
  exact ⟨e, fun x => he (Sum.inl x), fun b t => he (Sum.inr (b, t))⟩

/-- Concrete identification `AttachCollar Ball4 (UnitSphere 4) sphereToBall4 ≃ₜ CollaredBall4`
mapping `inl x ↦ ball4ToCollared x` and `inr (u, t) ↦ (1 + t) • u`. -/
noncomputable def attachCollar_ball4_homeomorph_collaredBall4 :
    { e : AttachCollar Ball4 (UnitSphere 4) sphereToBall4 ≃ₜ CollaredBall4 //
      (∀ x : Ball4, e (attachCollarInl sphereToBall4 x) = ball4ToCollared x) ∧
      (∀ (u : UnitSphere 4) (t : I),
        (e (attachCollarInr sphereToBall4 (u, t)) : Euc 4) = (1 + (t : ℝ)) • u.1) } := by
  let q : Ball4 ⊕ (UnitSphere 4 × I) → CollaredBall4 := fun a =>
    match a with
    | Sum.inl x => ball4ToCollared x
    | Sum.inr (u, t) =>
      ⟨(1 + (t : ℝ)) • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [t.2.1]), norm_unitSphere, mul_one]
        linarith [t.2.2]⟩
  have hq_cont : Continuous q := by
    refine continuous_sum_dom.mpr ⟨isEmbedding_ball4ToCollared.continuous, ?_⟩
    have h1 : Continuous (fun p : UnitSphere 4 × I => (1 + (p.2 : ℝ)) • (p.1 : Euc 4)) :=
      (continuous_const.add (continuous_subtype_val.comp continuous_snd)).smul
        (continuous_subtype_val.comp continuous_fst)
    exact h1.subtype_mk _
  have hq_surj : Function.Surjective q := by
    intro y
    by_cases hy : ‖(y : Euc 4)‖ ≤ 1
    · exact ⟨Sum.inl ⟨y.1, mem_closedBall_zero_iff.mpr hy⟩, Subtype.ext rfl⟩
    · push Not at hy
      have hy_pos : 0 < ‖(y : Euc 4)‖ := lt_trans zero_lt_one hy
      have hy_le2 : ‖(y : Euc 4)‖ ≤ 2 := mem_closedBall_zero_iff.mp y.2
      let u : UnitSphere 4 := ⟨‖(y : Euc 4)‖⁻¹ • y.1, by
        rw [UnitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']⟩
      let t : I := ⟨‖(y : Euc 4)‖ - 1, ⟨by linarith, by linarith⟩⟩
      refine ⟨Sum.inr (u, t), Subtype.ext ?_⟩
      change (1 + (‖(y : Euc 4)‖ - 1)) • (‖(y : Euc 4)‖⁻¹ • y.1) = y.1
      have hsum : 1 + (‖(y : Euc 4)‖ - 1) = ‖(y : Euc 4)‖ := by ring
      rw [hsum, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
  have hq_quot : IsQuotientMap q :=
    hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
  have hker : ∀ a₁ a₂, attachCollarProj sphereToBall4 a₁ = attachCollarProj sphereToBall4 a₂ ↔
      q a₁ = q a₂ := by
    intro a₁ a₂
    rw [attachCollarProj, Quotient.eq]
    cases a₁ with
    | inl x₁ =>
      cases a₂ with
      | inl x₂ =>
        change x₁ = x₂ ↔ ball4ToCollared x₁ = ball4ToCollared x₂
        exact isEmbedding_ball4ToCollared.injective.eq_iff.symm
      | inr p₂ =>
        rcases p₂ with ⟨u₂, t₂⟩
        change (t₂ = 0 ∧ x₁ = sphereToBall4 u₂) ↔
          ball4ToCollared x₁ = q (Sum.inr (u₂, t₂))
        constructor
        · rintro ⟨rfl, rfl⟩
          apply Subtype.ext
          change (u₂ : Euc 4) = (1 + (0 : ℝ)) • u₂.1
          simp
        · intro heq
          have hval : (x₁ : Euc 4) = (1 + (t₂ : ℝ)) • u₂.1 := congrArg Subtype.val heq
          have hnorm : ‖(x₁ : Euc 4)‖ = 1 + (t₂ : ℝ) := by
            rw [hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t₂.2.1]),
              norm_unitSphere, mul_one]
          have ht0 : (t₂ : ℝ) = 0 := by
            linarith [norm_le_one_of_closedUnitBall x₁, t₂.2.1]
          have ht : t₂ = 0 := Subtype.ext ht0
          subst ht
          refine ⟨rfl, Subtype.ext ?_⟩
          change (x₁ : Euc 4) = u₂.1
          simpa using hval
    | inr p₁ =>
      rcases p₁ with ⟨u₁, t₁⟩
      cases a₂ with
      | inl x₂ =>
        change (t₁ = 0 ∧ x₂ = sphereToBall4 u₁) ↔
          q (Sum.inr (u₁, t₁)) = ball4ToCollared x₂
        constructor
        · rintro ⟨rfl, rfl⟩
          apply Subtype.ext
          change (1 + (0 : ℝ)) • u₁.1 = (u₁ : Euc 4)
          simp
        · intro heq
          have hval : (1 + (t₁ : ℝ)) • u₁.1 = (x₂ : Euc 4) := congrArg Subtype.val heq
          have hnorm : ‖(x₂ : Euc 4)‖ = 1 + (t₁ : ℝ) := by
            rw [← hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t₁.2.1]),
              norm_unitSphere, mul_one]
          have ht0 : (t₁ : ℝ) = 0 := by
            linarith [norm_le_one_of_closedUnitBall x₂, t₁.2.1]
          have ht : t₁ = 0 := Subtype.ext ht0
          subst ht
          refine ⟨rfl, Subtype.ext ?_⟩
          change (x₂ : Euc 4) = u₁.1
          simpa using hval.symm
      | inr p₂ =>
        rcases p₂ with ⟨u₂, t₂⟩
        change ((u₁ = u₂ ∧ t₁ = t₂) ∨ (t₁ = 0 ∧ t₂ = 0 ∧ sphereToBall4 u₁ = sphereToBall4 u₂)) ↔
          q (Sum.inr (u₁, t₁)) = q (Sum.inr (u₂, t₂))
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, hu⟩)
          · rfl
          · have : u₁ = u₂ := isEmbedding_sphereToBall4.injective hu
            subst this; rfl
        · intro heq
          have hval : (1 + (t₁ : ℝ)) • u₁.1 = (1 + (t₂ : ℝ)) • u₂.1 := congrArg Subtype.val heq
          have hnorm1 : ‖(1 + (t₁ : ℝ)) • u₁.1‖ = 1 + (t₁ : ℝ) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t₁.2.1]),
              norm_unitSphere, mul_one]
          have hnorm2 : ‖(1 + (t₂ : ℝ)) • u₂.1‖ = 1 + (t₂ : ℝ) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t₂.2.1]),
              norm_unitSphere, mul_one]
          have ht_eq : (t₁ : ℝ) = (t₂ : ℝ) := by
            have := congrArg norm hval
            rw [hnorm1, hnorm2] at this
            linarith
          have ht : t₁ = t₂ := Subtype.ext ht_eq
          subst ht
          have hpos : (1 + (t₁ : ℝ)) ≠ 0 := by linarith [t₁.2.1]
          have hu : u₁ = u₂ := Subtype.ext (smul_right_injective (Euc 4) hpos hval)
          exact Or.inl ⟨hu, rfl⟩
  obtain ⟨e, he⟩ := homeomorphOfQuotientMaps (isQuotientMap_attachCollarProj _) hq_quot hker
  exact ⟨e, fun x => he (Sum.inl x), fun u t => congrArg Subtype.val (he (Sum.inr (u, t)))⟩

/-- Standard radial interior collar `UnitSphere 4 × [0, 1] ↪ Ball4` given by
`(u, t) ↦ (1 - t/2) • u`. -/
noncomputable def standardBall4Collar (p : UnitSphere 4 × I) : Ball4 :=
  ⟨(1 - (p.2 : ℝ) / 2) • p.1.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [p.2.2.2]), norm_unitSphere, mul_one]
    linarith [p.2.2.1]⟩

lemma standardBall4Collar_zero (u : UnitSphere 4) :
    standardBall4Collar (u, 0) = sphereToBall4 u := by
  apply Subtype.ext
  change (1 - (0 : ℝ) / 2) • u.1 = u.1
  simp

lemma isEmbedding_standardBall4Collar : IsEmbedding standardBall4Collar := by
  have hcont : Continuous standardBall4Collar := by
    have h1 : Continuous (fun p : UnitSphere 4 × I => (1 - (p.2 : ℝ) / 2) • (p.1 : Euc 4)) :=
      (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2)).smul
        (continuous_subtype_val.comp continuous_fst)
    exact h1.subtype_mk _
  have hinj : Function.Injective standardBall4Collar := by
    rintro ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ h
    have hval : (1 - (t₁ : ℝ) / 2) • u₁.1 = (1 - (t₂ : ℝ) / 2) • u₂.1 := congrArg Subtype.val h
    have hn1 : ‖(1 - (t₁ : ℝ) / 2) • u₁.1‖ = 1 - (t₁ : ℝ) / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t₁.2.2]),
        norm_unitSphere, mul_one]
    have hn2 : ‖(1 - (t₂ : ℝ) / 2) • u₂.1‖ = 1 - (t₂ : ℝ) / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t₂.2.2]),
        norm_unitSphere, mul_one]
    have ht : t₁ = t₂ := by
      apply Subtype.ext
      have := congrArg norm hval
      rw [hn1, hn2] at this
      linarith
    subst ht
    have hpos : (1 - (t₁ : ℝ) / 2) ≠ 0 := by linarith [t₁.2.2]
    have hu : u₁ = u₂ := Subtype.ext (smul_right_injective (Euc 4) hpos hval)
    exact Prod.ext hu rfl
  exact (hcont.isClosedEmbedding hinj).isEmbedding

lemma isOpen_standardBall4Collar_open :
    IsOpen (standardBall4Collar '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1})) := by
  have hEq : standardBall4Collar '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}) =
      {x : Ball4 | (1 / 2 : ℝ) < ‖(x : Euc 4)‖} := by
    ext x
    constructor
    · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      have ht' : (t : ℝ) < 1 := ht
      change (1 / 2 : ℝ) < ‖(1 - (t : ℝ) / 2) • u.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.2]),
        norm_unitSphere, mul_one]
      linarith
    · intro hx
      have hx' : (1 / 2 : ℝ) < ‖(x : Euc 4)‖ := hx
      have hx_pos : 0 < ‖(x : Euc 4)‖ := lt_trans (by norm_num) hx'
      have hx_le : ‖(x : Euc 4)‖ ≤ 1 := norm_le_one_of_closedUnitBall x
      let u : UnitSphere 4 := ⟨‖(x : Euc 4)‖⁻¹ • x.1, by
        rw [UnitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']⟩
      let t : I := ⟨2 * (1 - ‖(x : Euc 4)‖), ⟨by linarith, by linarith⟩⟩
      refine ⟨(u, t), ⟨Set.mem_univ _, by change 2 * (1 - ‖(x : Euc 4)‖) < 1; linarith⟩,
        Subtype.ext ?_⟩
      change (1 - 2 * (1 - ‖(x : Euc 4)‖) / 2) • (‖(x : Euc 4)‖⁻¹ • x.1) = x.1
      have h1 : 1 - 2 * (1 - ‖(x : Euc 4)‖) / 2 = ‖(x : Euc 4)‖ := by ring
      rw [h1, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  rw [hEq]
  exact isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)

end CollarGluing

/-! ### Tapered Boundary Isotopy and BKKPR Lemma 25.2 (`reposition_boundary_decomp_in_collar`) -/

section Repositioning

/-- Partial compositions `G 0 = id`, `G (k + 1) = (H k 1) ∘ (G k)` of a sequence of isotopies
`H : ℕ → I → (Bdy ≃ₜ Bdy)`. -/
def partialComp {Bdy : Type*} [TopologicalSpace Bdy] (H : ℕ → I → (Bdy ≃ₜ Bdy)) :
    ℕ → (Bdy ≃ₜ Bdy)
  | 0 => Homeomorph.refl Bdy
  | k + 1 => (partialComp H k).trans (H k 1)

/-- Slab index `k(t) = ⌊1 / t⌋₊ - 1` placing `t ∈ (0, 1]` into `(1 / (k + 2), 1 / (k + 1)]`. -/
noncomputable def slabIdx (t : ℝ) : ℕ :=
  Nat.floor (1 / t) - 1

/-- Clamped linear interpolation parameter on the `k`-th slab `[1/(k+2), 1/(k+1)]`, sending
`1/(k+1) ↦ 0` and `1/(k+2) ↦ 1`. -/
noncomputable def slabParam (k : ℕ) (t : ℝ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one
    ((1 / ((k : ℝ) + 1) - t) / (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)))

private lemma continuous_slabParam (k : ℕ) : Continuous (slabParam k) :=
  continuous_projIcc.comp ((continuous_const.sub continuous_id).div_const _)

private lemma slabWidth_pos (k : ℕ) :
    0 < 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))

private lemma slabParam_right (k : ℕ) : slabParam k (1 / ((k : ℝ) + 1)) = 0 := by
  apply Subtype.ext
  change (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = 0
  rw [sub_self, zero_div, Set.coe_projIcc]
  norm_num

private lemma slabParam_left (k : ℕ) : slabParam k (1 / ((k : ℝ) + 2)) = 1 := by
  apply Subtype.ext
  change (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = 1
  rw [div_self (slabWidth_pos k).ne', Set.coe_projIcc]
  norm_num

private lemma slabIdx_spec {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 / ((slabIdx t : ℝ) + 2) < t ∧ t ≤ 1 / ((slabIdx t : ℝ) + 1) := by
  have hge1 : ((1 : ℕ) : ℝ) ≤ 1 / t := by
    rw [Nat.cast_one]
    exact (one_le_div ht0).mpr ht1
  have hm_ge1 : 1 ≤ Nat.floor (1 / t) := Nat.le_floor hge1
  have hm_eq : (slabIdx t : ℝ) + 1 = (Nat.floor (1 / t) : ℝ) := by
    unfold slabIdx
    rw [Nat.cast_sub hm_ge1, Nat.cast_one]
    ring
  have h1 : (slabIdx t : ℝ) + 1 ≤ 1 / t := by
    rw [hm_eq]
    exact Nat.floor_le (by positivity)
  have h2 : 1 / t < (slabIdx t : ℝ) + 2 := by
    have hlt := Nat.lt_floor_add_one (1 / t)
    linarith
  constructor
  · exact (div_lt_iff₀ (by positivity)).mpr (by
      have := (div_lt_iff₀ ht0).mp h2
      linarith)
  · exact (le_div_iff₀ (by positivity)).mpr (by
      have := (le_div_iff₀ ht0).mp h1
      linarith)

private lemma slabIdx_eq_of_Ioc {k : ℕ} {t : ℝ}
    (ht1 : 1 / ((k : ℝ) + 2) < t) (ht2 : t ≤ 1 / ((k : ℝ) + 1)) :
    slabIdx t = k := by
  have ht0 : 0 < t := lt_trans (by positivity) ht1
  have hle : (k : ℝ) + 1 ≤ 1 / t := by
    rw [le_div_iff₀ ht0]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp ht2
    linarith
  have hlt : 1 / t < (k : ℝ) + 2 := by
    rw [div_lt_iff₀ ht0]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mp ht1
    linarith
  have hfl : Nat.floor (1 / t) = k + 1 := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    exact ⟨hle, by linarith⟩
  unfold slabIdx
  omega

/-- The tapered collar map `Φ : Bdy × I → Bdy × I` interpolating from `G_k` to `G_{k+1}` via `H k`
on `[1/(k+2), 1/(k+1)]` and collapsing to `G_inf` at `t = 0`. -/
noncomputable def taperedCollarMap {Bdy : Type*} [TopologicalSpace Bdy]
    (H : ℕ → I → (Bdy ≃ₜ Bdy)) (G_inf : Bdy → Bdy) (p : Bdy × I) : Bdy × I :=
  if (p.2 : ℝ) = 0 then (G_inf p.1, 0)
  else (H (slabIdx (p.2 : ℝ)) (slabParam (slabIdx (p.2 : ℝ)) (p.2 : ℝ))
    (partialComp H (slabIdx (p.2 : ℝ)) p.1), p.2)

lemma taperedCollarMap_snd {Bdy : Type*} [TopologicalSpace Bdy]
    (H : ℕ → I → (Bdy ≃ₜ Bdy)) (G_inf : Bdy → Bdy) (p : Bdy × I) :
    (taperedCollarMap H G_inf p).2 = p.2 := by
  unfold taperedCollarMap
  split_ifs with h
  · exact (Subtype.ext h).symm
  · rfl

lemma taperedCollarMap_at_zero {Bdy : Type*} [TopologicalSpace Bdy]
    (H : ℕ → I → (Bdy ≃ₜ Bdy)) (G_inf : Bdy → Bdy) (y : Bdy) :
    taperedCollarMap H G_inf (y, 0) = (G_inf y, 0) := by
  simp [taperedCollarMap]

lemma taperedCollarMap_at_one {Bdy : Type*} [TopologicalSpace Bdy]
    (H : ℕ → I → (Bdy ≃ₜ Bdy)) (hH0 : ∀ k, H k 0 = Homeomorph.refl Bdy)
    (G_inf : Bdy → Bdy) (y : Bdy) :
    taperedCollarMap H G_inf (y, 1) = (y, 1) := by
  unfold taperedCollarMap
  have h1 : ((1 : I) : ℝ) ≠ 0 := one_ne_zero
  rw [ite_eq_right h1]
  have hk : slabIdx (1 : ℝ) = 0 := by
    unfold slabIdx; norm_num
  have hs : slabParam 0 (1 : ℝ) = 0 := by
    simpa using slabParam_right 0
  simp only [Set.Icc.coe_one, hk, hs, hH0 0, partialComp, Homeomorph.refl_apply, id_eq]

lemma taperedCollarMap_on_slab {Bdy : Type*} [TopologicalSpace Bdy]
    (H : ℕ → I → (Bdy ≃ₜ Bdy)) (hH0 : ∀ k, H k 0 = Homeomorph.refl Bdy)
    (G_inf : Bdy → Bdy) {k : ℕ} {p : Bdy × I}
    (ht1 : 1 / ((k : ℝ) + 2) ≤ (p.2 : ℝ)) (ht2 : (p.2 : ℝ) ≤ 1 / ((k : ℝ) + 1)) :
    taperedCollarMap H G_inf p = (H k (slabParam k (p.2 : ℝ)) (partialComp H k p.1), p.2) := by
  have ht_pos : 0 < (p.2 : ℝ) := lt_of_lt_of_le (by positivity) ht1
  unfold taperedCollarMap
  rw [ite_eq_right ht_pos.ne']
  rcases eq_or_lt_of_le ht1 with hleft | hgt
  · have hk2 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    have hk1 : slabIdx (p.2 : ℝ) = k + 1 := by
      refine slabIdx_eq_of_Ioc ?_ ?_
      · rw [← hleft]
        exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
      · rw [← hleft, hk2]
    have hsp1 : slabParam (k + 1) (p.2 : ℝ) = 0 := by
      rw [← hleft, ← hk2]
      exact slabParam_right (k + 1)
    have hsp0 : slabParam k (p.2 : ℝ) = 1 := by
      rw [← hleft]; exact slabParam_left k
    rw [hk1, hsp1, hsp0, hH0 (k + 1)]
    rfl
  · rw [slabIdx_eq_of_Ioc hgt ht2]

/-- Continuity and surjectivity of the limit map `G_inf` follow directly from uniform convergence
with shrinking isotopy tracks. -/
lemma continuous_and_surjective_of_tapered_conv {Bdy : Type*} [MetricSpace Bdy] [CompactSpace Bdy]
    (H : ℕ → I → (Bdy ≃ₜ Bdy)) (hH0 : ∀ k, H k 0 = Homeomorph.refl Bdy)
    (G_inf : Bdy → Bdy)
    (hconv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : I, ∀ y : Bdy,
      dist (H k s (partialComp H k y)) (G_inf y) < ε) :
    Continuous G_inf ∧ Function.Surjective G_inf := by
  have hG_unif : TendstoUniformly (fun k y => partialComp H k y) G_inf Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk y => ?_⟩
    rw [dist_comm]
    simpa [hH0 k] using hN k hk 0 y
  have hG_cont : Continuous G_inf :=
    hG_unif.continuous (Filter.Frequently.of_forall fun k => (partialComp H k).continuous)
  have hG_surj : Function.Surjective G_inf := by
    intro z
    have hcl : IsClosed (Set.range G_inf) := (isCompact_range hG_cont).isClosed
    suffices hz : z ∈ closure (Set.range G_inf) by rwa [hcl.closure_eq] at hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    let y : Bdy := (partialComp H N).symm z
    refine ⟨G_inf y, ⟨y, rfl⟩, ?_⟩
    have h1 := hN N le_rfl 0 y
    simpa [y, hH0 N, dist_comm] using h1
  exact ⟨hG_cont, hG_surj⟩

/-- Continuity of `taperedCollarMap` on all of `Bdy × [0, 1]`. -/
lemma continuous_taperedCollarMap {Bdy : Type*} [MetricSpace Bdy] [CompactSpace Bdy]
    (H : ℕ → I → (Bdy ≃ₜ Bdy))
    (hH_cont : ∀ k, Continuous (fun p : I × Bdy => H k p.1 p.2))
    (hH0 : ∀ k, H k 0 = Homeomorph.refl Bdy)
    (G_inf : Bdy → Bdy)
    (hconv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : I, ∀ y : Bdy,
      dist (H k s (partialComp H k y)) (G_inf y) < ε) :
    Continuous (taperedCollarMap H G_inf) := by
  obtain ⟨hG_cont, -⟩ := continuous_and_surjective_of_tapered_conv H hH0 G_inf hconv
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, t₀⟩
  by_cases ht0 : (t₀ : ℝ) = 0
  · -- Continuity at `(y₀, 0)` from uniform convergence of isotopy tracks
    have ht0_eq : t₀ = 0 := Subtype.ext ht0
    subst ht0_eq
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_cont⟩ := Metric.continuousAt_iff.mp hG_cont.continuousAt (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := hconv (ε / 2) (half_pos hε)
    let δ : ℝ := min (min δ₁ (1 / ((N : ℝ) + 1))) ε
    have hδ : 0 < δ := lt_min (lt_min hδ₁ (by positivity)) hε
    refine ⟨δ, hδ, fun ⟨y, t⟩ hyt => ?_⟩
    have hyt_max : max (dist y y₀) (dist t (0 : I)) < δ := by
      simpa [Prod.dist_eq] using hyt
    have hy_dist : dist y y₀ < δ₁ :=
      lt_of_le_of_lt (le_max_left _ _)
        (lt_of_lt_of_le hyt_max (le_trans (min_le_left _ _) (min_le_left _ _)))
    have ht_lt_N : (t : ℝ) < 1 / ((N : ℝ) + 1) := by
      have h1 : dist t (0 : I) < 1 / ((N : ℝ) + 1) :=
        lt_of_le_of_lt (le_max_right _ _)
          (lt_of_lt_of_le hyt_max (le_trans (min_le_left _ _) (min_le_right _ _)))
      simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg t.2.1] using h1
    have ht_lt_ε : dist t (0 : I) < ε :=
      lt_of_le_of_lt (le_max_right _ _)
        (lt_of_lt_of_le hyt_max (min_le_right _ _))
    rw [taperedCollarMap_at_zero, Prod.dist_eq, taperedCollarMap_snd]
    refine max_lt ?_ ht_lt_ε
    by_cases ht_zero : (t : ℝ) = 0
    · have ht_eq : t = 0 := Subtype.ext ht_zero
      subst ht_eq
      rw [taperedCollarMap_at_zero]
      exact lt_trans (hδ₁_cont hy_dist) (half_lt_self hε)
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht_zero)
      unfold taperedCollarMap
      rw [ite_eq_right ht_zero]
      have hk_ge : N ≤ slabIdx (t : ℝ) := by
        have hspec := (slabIdx_spec ht_pos t.2.2).1
        have hlt : 1 / ((slabIdx (t : ℝ) : ℝ) + 2) < 1 / ((N : ℝ) + 1) := lt_trans hspec ht_lt_N
        have hinv : (N : ℝ) + 1 < (slabIdx (t : ℝ) : ℝ) + 2 := by
          by_contra hge
          push Not at hge
          exact not_lt_of_ge (one_div_le_one_div_of_le (by positivity) hge) hlt
        have hnat : N + 1 < slabIdx (t : ℝ) + 2 := by exact_mod_cast hinv
        omega
      calc
        dist (H (slabIdx (t : ℝ)) (slabParam (slabIdx (t : ℝ)) (t : ℝ))
            (partialComp H (slabIdx (t : ℝ)) y)) (G_inf y₀)
          ≤ dist (H (slabIdx (t : ℝ)) (slabParam (slabIdx (t : ℝ)) (t : ℝ))
              (partialComp H (slabIdx (t : ℝ)) y)) (G_inf y) +
            dist (G_inf y) (G_inf y₀) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hN _ hk_ge _ y) (hδ₁_cont hy_dist)
        _ = ε := add_halves ε
  · -- Continuity at `(y₀, t₀)` with `t₀ > 0` via finite closed slab pasting
    have ht0_pos : 0 < (t₀ : ℝ) := lt_of_le_of_ne t₀.2.1 (Ne.symm ht0)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht0_pos
    let slab : ℕ → Set (Bdy × I) := fun k =>
      {p : Bdy × I | 1 / ((k : ℝ) + 2) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / ((k : ℝ) + 1)}
    have hslab_closed : ∀ k, IsClosed (slab k) := fun k =>
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
    have hslab_cont : ∀ k, ContinuousOn (taperedCollarMap H G_inf) (slab k) := by
      intro k
      have hf_cont : Continuous (fun p : Bdy × I =>
          (H k (slabParam k (p.2 : ℝ)) (partialComp H k p.1), p.2)) := by
        refine Continuous.prodMk ?_ continuous_snd
        exact (hH_cont k).comp
          (((continuous_slabParam k).comp (continuous_subtype_val.comp continuous_snd)).prodMk
            ((partialComp H k).continuous.comp continuous_fst))
      exact hf_cont.continuousOn.congr fun p hp =>
        taperedCollarMap_on_slab H hH0 G_inf hp.1 hp.2
    have hcont_union :
        ContinuousOn (taperedCollarMap H G_inf) (⋃ k ∈ Finset.range (N + 1), slab k) :=
      continuousOn_biUnion_finset_isClosed (Finset.range (N + 1)) slab
        (fun k _ => hslab_closed k) (fun k _ => hslab_cont k)
    let U : Set (Bdy × I) := {p : Bdy × I | 1 / ((N : ℝ) + 1) < (p.2 : ℝ)}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
    have hU_sub : U ⊆ ⋃ k ∈ Finset.range (N + 1), slab k := by
      intro p hp
      have hp' : 1 / ((N : ℝ) + 1) < (p.2 : ℝ) := hp
      have hp_pos : 0 < (p.2 : ℝ) := lt_trans (by positivity) hp'
      have hspec := slabIdx_spec hp_pos p.2.2.2
      have hk_lt : slabIdx (p.2 : ℝ) < N + 1 := by
        have h1 : (slabIdx (p.2 : ℝ) : ℝ) + 1 ≤ 1 / (p.2 : ℝ) := by
          rw [le_div_iff₀ hp_pos]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (slabIdx (p.2 : ℝ) : ℝ) + 1)).mp hspec.2
          linarith
        have h2 : 1 / (p.2 : ℝ) < (N : ℝ) + 1 := by
          rw [div_lt_iff₀ hp_pos]
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mp hp'
          linarith
        have hnat : slabIdx (p.2 : ℝ) + 1 < N + 1 := by exact_mod_cast lt_of_le_of_lt h1 h2
        omega
      exact Set.mem_iUnion₂.mpr ⟨slabIdx (p.2 : ℝ), Finset.mem_range.mpr hk_lt, hspec.1.le, hspec.2⟩
    exact hcont_union.continuousAt (Filter.mem_of_superset (hU_open.mem_nhds hN) hU_sub)

/-- Extended repositioning map `Ψ : X → X` built from `taperedCollarMap` on an interior collar
`c : Bdy × I → X` and the identity outside the open collar. -/
noncomputable def collarRepositionMap {X Bdy : Type*} [MetricSpace X] [MetricSpace Bdy]
    (c : Bdy × I → X) (H : ℕ → I → (Bdy ≃ₜ Bdy)) (G_inf : Bdy → Bdy) (x : X) : X :=
  by
    classical
    exact if hx : x ∈ Set.range c then c (taperedCollarMap H G_inf hx.choose) else x

/-- The repositioned decomposition `D'` on `X` whose elements are the images of elements of `D`
under `collarRepositionMap`. -/
noncomputable def repositionedDecomp {X Bdy : Type*} [MetricSpace X] [MetricSpace Bdy]
    (c : Bdy × I → X) (hc_emb : IsEmbedding c)
    (H : ℕ → I → (Bdy ≃ₜ Bdy)) (G_inf : Bdy → Bdy)
    (D : Decomposition X)
    (hfib : ∀ y₁ y₂ : Bdy, G_inf y₁ = G_inf y₂ ↔ D.rel (c (y₁, 0)) (c (y₂, 0))) :
    Decomposition X where
  elements := (fun Δ => collarRepositionMap c H G_inf '' Δ) '' D.elements
  pairwiseDisjoint := by
    classical
    let Ψ := collarRepositionMap c H G_inf
    have hΨ_on : ∀ p : Bdy × I, Ψ (c p) = c (taperedCollarMap H G_inf p) := by
      intro p
      dsimp only [Ψ, collarRepositionMap]
      rw [dite_eq_left ⟨p, rfl⟩]
      have hch : (⟨p, rfl⟩ : c p ∈ Set.range c).choose = p :=
        hc_emb.injective (⟨p, rfl⟩ : c p ∈ Set.range c).choose_spec
      rw [hch]
    have hΨ_rel : ∀ x₁ x₂ : X, Ψ x₁ = Ψ x₂ → D.rel x₁ x₂ := by
      intro x₁ x₂ hEq
      by_cases h1 : x₁ ∈ Set.range c <;> by_cases h2 : x₂ ∈ Set.range c
      · rcases h1 with ⟨⟨y₁, t₁⟩, rfl⟩
        rcases h2 with ⟨⟨y₂, t₂⟩, rfl⟩
        rw [hΨ_on, hΨ_on] at hEq
        have htap := hc_emb.injective hEq
        have ht : t₁ = t₂ := by
          have := congrArg Prod.snd htap
          simpa [taperedCollarMap_snd] using this
        subst ht
        by_cases ht0 : (t₁ : ℝ) = 0
        · have ht_eq : t₁ = 0 := Subtype.ext ht0
          subst ht_eq
          rw [taperedCollarMap_at_zero, taperedCollarMap_at_zero] at htap
          exact (hfib y₁ y₂).mp (congrArg Prod.fst htap)
        · unfold taperedCollarMap at htap
          rw [ite_eq_right ht0, ite_eq_right ht0] at htap
          have h1' := congrArg Prod.fst htap
          have hy : y₁ = y₂ :=
            (partialComp H (slabIdx (t₁ : ℝ))).injective
              ((H (slabIdx (t₁ : ℝ)) (slabParam (slabIdx (t₁ : ℝ)) (t₁ : ℝ))).injective h1')
          subst hy
          exact D.rel_refl _
      · rcases h1 with ⟨p₁, rfl⟩
        rw [hΨ_on] at hEq
        dsimp only [Ψ, collarRepositionMap] at hEq
        rw [dite_eq_right h2] at hEq
        exact (h2 ⟨taperedCollarMap H G_inf p₁, hEq⟩).elim
      · rcases h2 with ⟨p₂, rfl⟩
        rw [hΨ_on] at hEq
        dsimp only [Ψ, collarRepositionMap] at hEq
        rw [dite_eq_right h1] at hEq
        exact (h1 ⟨taperedCollarMap H G_inf p₂, hEq.symm⟩).elim
      · dsimp only [Ψ, collarRepositionMap] at hEq
        rw [dite_eq_right h1, dite_eq_right h2] at hEq
        exact Or.inl hEq
    rintro _ ⟨Δ₁, hΔ₁, rfl⟩ _ ⟨Δ₂, hΔ₂, rfl⟩ hne
    have hΔne : Δ₁ ≠ Δ₂ := fun h => hne (by rw [h])
    show Disjoint (Ψ '' Δ₁) (Ψ '' Δ₂)
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    rcases hΨ_rel x₁ x₂ hEq.symm with rfl | ⟨Δ, hΔ, hx₁Δ, hx₂Δ⟩
    · exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ₁ hΔ₂ hΔne) hx₁ hx₂
    · have h1 : Δ = Δ₁ := by
        by_contra hneq
        exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ hΔ₁ hneq) hx₁Δ hx₁
      have h2 : Δ = Δ₂ := by
        by_contra hneq
        exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ hΔ₂ hneq) hx₂Δ hx₂
      exact hΔne (h1.symm.trans h2)

/-- **BKKPR Lemma 25.2 (`reposition_boundary_decomp_in_collar`)**:
Given a USC decomposition `D` of a compact metric space `X` with an interior boundary collar
`c : Bdy × [0, 1] ↪ X`, and a sequence of ambient isotopies `H : ℕ → [0, 1] → (Bdy ≃ₜ Bdy)`
whose tapered compositions converge uniformly to `G_inf : Bdy → Bdy` with point-inverses coinciding
with `∂D` (the output of Scholium 8.13):
1. The repositioned decomposition `D' = repositionedDecomp c hc_emb H G_inf D hfib` is USC;
2. Its boundary restriction `∂D'` consists ONLY of singletons (`D'.proj ∘ (fun y => c (y, 0))` is
   injective, equivalently every `Δ' ∈ D'.elements` meets `∂X` in at most one point);
3. `D.QuotSpace ≃ₜ D'.QuotSpace` preserving the boundary;
4. There is a boundary homeomorphism `β : Bdy ≃ₜ ∂(X / D)` and a global homeomorphism (BKKPR (25.1))
   `AttachCollar D.QuotSpace (∂(X / D)) Subtype.val ≃ₜ (extendDecompToCollar D' (fun y => c (y, 0))).QuotSpace`
   sending the outer collar boundary `(β y, 1)` to `[attachCollarInr (y, 1)]`! -/
theorem reposition_boundary_decomp_in_collar
    {X Bdy : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Bdy] [CompactSpace Bdy]
    (c : Bdy × I → X) (hc_emb : IsEmbedding c)
    (hc_open : IsOpen (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1})))
    (H : ℕ → I → (Bdy ≃ₜ Bdy))
    (hH_cont : ∀ k, Continuous (fun p : I × Bdy => H k p.1 p.2))
    (hH0 : ∀ k, H k 0 = Homeomorph.refl Bdy)
    (G_inf : Bdy → Bdy)
    (hconv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : I, ∀ y : Bdy,
      dist (H k s (partialComp H k y)) (G_inf y) < ε)
    (D : Decomposition X) (hD : D.IsUSC)
    (hfib : ∀ y₁ y₂ : Bdy, G_inf y₁ = G_inf y₂ ↔ D.rel (c (y₁, 0)) (c (y₂, 0))) :
    let D' := repositionedDecomp c hc_emb H G_inf D hfib
    let i : Bdy → X := fun y => c (y, 0)
    let bdyQ : Set D.QuotSpace := D.proj '' Set.range i
    D'.IsUSC ∧
    (∀ Δ' ∈ D'.elements, (Δ' ∩ Set.range i).Subsingleton) ∧
    Function.Injective (fun y : Bdy => D'.proj (i y)) ∧
    ∃ (q : D.QuotSpace ≃ₜ D'.QuotSpace)
      (β : Bdy ≃ₜ bdyQ)
      (e : AttachCollar D.QuotSpace bdyQ Subtype.val ≃ₜ (extendDecompToCollar D' i).QuotSpace),
      (∀ x, q (D.proj x) = D'.proj (collarRepositionMap c H G_inf x)) ∧
      (∀ y, q (β y).1 = D'.proj (i y)) ∧
      (∀ y, e (attachCollarInr Subtype.val (β y, 1)) =
        (extendDecompToCollar D' i).proj (attachCollarInr i (y, 1))) := by
  classical
  let D' := repositionedDecomp c hc_emb H G_inf D hfib
  let i : Bdy → X := fun y => c (y, 0)
  let bdyQ : Set D.QuotSpace := D.proj '' Set.range i
  let Ψ := collarRepositionMap c H G_inf
  obtain ⟨-, hG_surj⟩ := continuous_and_surjective_of_tapered_conv H hH0 G_inf hconv
  have hΦ_cont : Continuous (taperedCollarMap H G_inf) :=
    continuous_taperedCollarMap H hH_cont hH0 G_inf hconv
  have hΨ_on : ∀ p : Bdy × I, Ψ (c p) = c (taperedCollarMap H G_inf p) := by
    intro p
    dsimp only [Ψ, collarRepositionMap]
    rw [dite_eq_left ⟨p, rfl⟩]
    have hch : (⟨p, rfl⟩ : c p ∈ Set.range c).choose = p :=
      hc_emb.injective (⟨p, rfl⟩ : c p ∈ Set.range c).choose_spec
    rw [hch]
  have hΨ_out : ∀ x ∉ c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}), Ψ x = x := by
    intro x hx
    by_cases hrc : x ∈ Set.range c
    · rcases hrc with ⟨⟨y, t⟩, rfl⟩
      have ht1 : t = 1 := by
        apply Subtype.ext
        by_contra hne
        have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 hne
        exact hx ⟨(y, t), ⟨Set.mem_univ _, hlt⟩, rfl⟩
      subst ht1
      rw [hΨ_on, taperedCollarMap_at_one H hH0 G_inf y]
    · dsimp only [Ψ, collarRepositionMap]
      rw [dite_eq_right hrc]
  -- Continuity of `Ψ` by closed pasting on `range c` and `(open collar)ᶜ`.
  have hΨ_cont : Continuous Ψ := by
    let e_c : (Bdy × I) ≃ₜ Set.range c := hc_emb.toHomeomorph
    have hclosed₁ : IsClosed (Set.range c) := (isCompact_range hc_emb.continuous).isClosed
    have hclosed₂ : IsClosed (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}))ᶜ :=
      hc_open.isClosed_compl
    have hcov : Set.range c ∪ (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}))ᶜ = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hx : x ∈ c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1})
      · exact Or.inl (Set.image_subset_range _ _ hx)
      · exact Or.inr hx
    have hcont₁ : ContinuousOn Ψ (Set.range c) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (Set.range c).domRestrict Ψ = fun x => c (taperedCollarMap H G_inf (e_c.symm x)) := by
        ext x
        have hx : c (e_c.symm x) = x.1 := congrArg Subtype.val (e_c.apply_symm_apply x)
        change Ψ x.1 = c (taperedCollarMap H G_inf (e_c.symm x))
        calc
          Ψ x.1 = Ψ (c (e_c.symm x)) := by rw [hx]
          _ = c (taperedCollarMap H G_inf (e_c.symm x)) := hΨ_on _
      rw [hEq]
      exact hc_emb.continuous.comp (hΦ_cont.comp e_c.symm.continuous)
    have hcont₂ : ContinuousOn Ψ (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}))ᶜ :=
      continuousOn_id.congr fun x hx => hΨ_out x hx
    exact continuous_of_isClosed_cover hclosed₁ hclosed₂ hcov hcont₁ hcont₂
  -- Surjectivity of `Ψ`.
  have hΨ_surj : Function.Surjective Ψ := by
    intro x
    by_cases hrc : x ∈ Set.range c
    · rcases hrc with ⟨⟨z, t⟩, rfl⟩
      by_cases ht0 : (t : ℝ) = 0
      · have ht_eq : t = 0 := Subtype.ext ht0
        subst ht_eq
        obtain ⟨y, rfl⟩ := hG_surj z
        exact ⟨c (y, 0), by rw [hΨ_on, taperedCollarMap_at_zero]⟩
      · let k := slabIdx (t : ℝ)
        let s := slabParam k (t : ℝ)
        let y : Bdy := (partialComp H k).symm ((H k s).symm z)
        refine ⟨c (y, t), ?_⟩
        rw [hΨ_on]
        unfold taperedCollarMap
        rw [ite_eq_right ht0]
        simp [k, s, y]
    · exact ⟨x, by dsimp only [Ψ, collarRepositionMap]; rw [dite_eq_right hrc]⟩
  -- Fiber kernel of `Ψ` lies inside `D.rel`, and `D'.rel (Ψ x₁) (Ψ x₂) ↔ D.rel x₁ x₂`.
  have hΨ_ker : ∀ x₁ x₂ : X, Ψ x₁ = Ψ x₂ → D.rel x₁ x₂ := by
    intro x₁ x₂ hEq
    by_cases h1 : x₁ ∈ Set.range c <;> by_cases h2 : x₂ ∈ Set.range c
    · rcases h1 with ⟨⟨y₁, t₁⟩, rfl⟩
      rcases h2 with ⟨⟨y₂, t₂⟩, rfl⟩
      rw [hΨ_on, hΨ_on] at hEq
      have htap := hc_emb.injective hEq
      have ht : t₁ = t₂ := by
        have := congrArg Prod.snd htap
        simpa [taperedCollarMap_snd] using this
      subst ht
      by_cases ht0 : (t₁ : ℝ) = 0
      · have ht_eq : t₁ = 0 := Subtype.ext ht0
        subst ht_eq
        rw [taperedCollarMap_at_zero, taperedCollarMap_at_zero] at htap
        exact (hfib y₁ y₂).mp (congrArg Prod.fst htap)
      · unfold taperedCollarMap at htap
        rw [ite_eq_right ht0, ite_eq_right ht0] at htap
        have hy : y₁ = y₂ :=
          (partialComp H (slabIdx (t₁ : ℝ))).injective
            ((H (slabIdx (t₁ : ℝ)) (slabParam (slabIdx (t₁ : ℝ)) (t₁ : ℝ))).injective
              (congrArg Prod.fst htap))
        subst hy
        exact D.rel_refl _
    · rcases h1 with ⟨p₁, rfl⟩
      rw [hΨ_on] at hEq
      dsimp only [Ψ, collarRepositionMap] at hEq
      rw [dite_eq_right h2] at hEq
      exact (h2 ⟨taperedCollarMap H G_inf p₁, hEq⟩).elim
    · rcases h2 with ⟨p₂, rfl⟩
      rw [hΨ_on] at hEq
      dsimp only [Ψ, collarRepositionMap] at hEq
      rw [dite_eq_right h1] at hEq
      exact (h1 ⟨taperedCollarMap H G_inf p₂, hEq.symm⟩).elim
    · dsimp only [Ψ, collarRepositionMap] at hEq
      rw [dite_eq_right h1, dite_eq_right h2] at hEq
      exact Or.inl hEq
  have hrel_iff : ∀ x₁ x₂ : X, D'.rel (Ψ x₁) (Ψ x₂) ↔ D.rel x₁ x₂ := by
    intro x₁ x₂
    constructor
    · rintro (hEq | ⟨_, ⟨Δ, hΔ, rfl⟩, ⟨a₁, ha₁, h1⟩, ⟨a₂, ha₂, h2⟩⟩)
      · exact hΨ_ker x₁ x₂ hEq
      · exact D.rel_trans (D.rel_symm (hΨ_ker a₁ x₁ h1))
          (D.rel_trans (Or.inr ⟨Δ, hΔ, ha₁, ha₂⟩) (hΨ_ker a₂ x₂ h2))
    · rintro (rfl | ⟨Δ, hΔ, hx₁, hx₂⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨Ψ '' Δ, ⟨Δ, hΔ, rfl⟩, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
  -- 1. `D'.IsUSC` via `isUSC_iff_isClosedMap`.
  have hD'_elem : ∀ Δ' ∈ D'.elements, IsClosed Δ' ∧ IsCompact Δ' := by
    rintro _ ⟨Δ, hΔ, rfl⟩
    have hK : IsCompact (Ψ '' Δ) := (hD.1 Δ hΔ).2.image hΨ_cont
    exact ⟨hK.isClosed, hK⟩
  have hD'_USC : D'.IsUSC := by
    rw [D'.isUSC_iff_isClosedMap hD'_elem]
    have hD_closedMap : IsClosedMap D.proj :=
      (D.isUSC_iff_isClosedMap hD.1).mp hD
    intro C hC
    rw [D'.isClosed_iff_preimage]
    have hEq : D'.proj ⁻¹' (D'.proj '' C) = Ψ '' (D.proj ⁻¹' (D.proj '' (Ψ ⁻¹' C))) := by
      ext y
      constructor
      · rintro ⟨w, hwC, hrel⟩
        obtain ⟨a, rfl⟩ := hΨ_surj y
        obtain ⟨b, rfl⟩ := hΨ_surj w
        have hab : D.rel b a := (hrel_iff b a).mp (D'.proj_eq_iff.mp hrel)
        exact ⟨a, ⟨b, hwC, D.proj_eq_iff.mpr hab⟩, rfl⟩
      · rintro ⟨a, ⟨b, hbC, hba⟩, rfl⟩
        exact ⟨Ψ b, hbC, D'.proj_eq_iff.mpr ((hrel_iff b a).mpr (D.proj_eq_iff.mp hba))⟩
    rw [hEq]
    have hpre_closed : IsClosed (D.proj ⁻¹' (D.proj '' (Ψ ⁻¹' C))) :=
      (hD_closedMap (Ψ ⁻¹' C) (hC.preimage hΨ_cont)).preimage D.proj_continuous
    exact (hpre_closed.isCompact.image hΨ_cont).isClosed
  -- 2. `D'.proj ∘ i` is injective, and every `Δ' ∈ D'.elements` meets `range i` in ≤ 1 point.
  have hinj_bdy : Function.Injective (fun y : Bdy => D'.proj (i y)) := by
    intro z₁ z₂ hEq
    dsimp only at hEq
    obtain ⟨y₁, rfl⟩ := hG_surj z₁
    obtain ⟨y₂, rfl⟩ := hG_surj z₂
    have h1 : Ψ (i y₁) = i (G_inf y₁) := by rw [hΨ_on, taperedCollarMap_at_zero]
    have h2 : Ψ (i y₂) = i (G_inf y₂) := by rw [hΨ_on, taperedCollarMap_at_zero]
    rw [← h1, ← h2, D'.proj_eq_iff, hrel_iff] at hEq
    exact (hfib y₁ y₂).mpr hEq
  have hsub_bdy : ∀ Δ' ∈ D'.elements, (Δ' ∩ Set.range i).Subsingleton := by
    intro Δ' hΔ' x₁ hx₁ x₂ hx₂
    rcases hx₁.2 with ⟨z₁, rfl⟩
    rcases hx₂.2 with ⟨z₂, rfl⟩
    have hrel : D'.rel (i z₁) (i z₂) := Or.inr ⟨Δ', hΔ', hx₁.1, hx₂.1⟩
    rw [hinj_bdy (D'.proj_eq_iff.mpr hrel)]
  -- 3. Quotient homeomorphism `q : D.QuotSpace ≃ₜ D'.QuotSpace` via `homeomorphOfQuotientMaps`.
  have hΨ_quot : IsQuotientMap Ψ := hΨ_cont.isClosedMap.isQuotientMap hΨ_cont hΨ_surj
  have hker_q : ∀ x₁ x₂ : X, D.proj x₁ = D.proj x₂ ↔ D'.proj (Ψ x₁) = D'.proj (Ψ x₂) := by
    intro x₁ x₂
    rw [D.proj_eq_iff, D'.proj_eq_iff, hrel_iff]
  obtain ⟨q, hq⟩ := homeomorphOfQuotientMaps D.proj_isQuotientMap
    (D'.proj_isQuotientMap.comp hΨ_quot) hker_q
  -- 4. Boundary homeomorphism `β : Bdy ≃ₜ bdyQ` with `q (β y).1 = D'.proj (i y)`.
  have : T2Space D.QuotSpace := D.t2Space_quotSpace hD
  have : T2Space D'.QuotSpace := D'.t2Space_quotSpace hD'_USC
  have hmem_bdyQ : ∀ z : Bdy, q.symm (D'.proj (i z)) ∈ bdyQ := by
    intro z
    obtain ⟨y, rfl⟩ := hG_surj z
    have h1 : q (D.proj (i y)) = D'.proj (i (G_inf y)) := by
      rw [hq (i y)]
      change D'.proj (Ψ (c (y, 0))) = D'.proj (i (G_inf y))
      rw [hΨ_on, taperedCollarMap_at_zero]
    rw [← h1, q.symm_apply_apply]
    exact ⟨i y, ⟨y, rfl⟩, rfl⟩
  let βFun : Bdy → bdyQ := fun z => ⟨q.symm (D'.proj (i z)), hmem_bdyQ z⟩
  have hβ_cont : Continuous βFun :=
    (q.symm.continuous.comp (D'.proj_continuous.comp
      (hc_emb.continuous.comp (continuous_id.prodMk continuous_const)))).subtype_mk _
  have hβ_inj : Function.Injective βFun := fun z₁ z₂ h =>
    hinj_bdy (q.symm.injective (congrArg Subtype.val h))
  have hβ_surj : Function.Surjective βFun := by
    rintro ⟨p, ⟨_, ⟨y, rfl⟩, rfl⟩⟩
    refine ⟨G_inf y, Subtype.ext ?_⟩
    change q.symm (D'.proj (i (G_inf y))) = D.proj (i y)
    have h1 : q (D.proj (i y)) = D'.proj (i (G_inf y)) := by
      rw [hq (i y)]
      change D'.proj (Ψ (c (y, 0))) = D'.proj (i (G_inf y))
      rw [hΨ_on, taperedCollarMap_at_zero]
    rw [← h1, q.symm_apply_apply]
  let β : Bdy ≃ₜ bdyQ := hβ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective βFun ⟨hβ_inj, hβ_surj⟩)
  have hqβ : ∀ z : Bdy, q (β z).1 = D'.proj (i z) := fun z => by
    change q (q.symm (D'.proj (i z))) = D'.proj (i z)
    exact q.apply_symm_apply _
  -- 5. BKKPR eq. (25.1): Attach collar to `D.QuotSpace` ≃ₜ `(extendDecompToCollar D' i).QuotSpace`.
  obtain ⟨e₁, -, he₁_inr⟩ :=
    attachCollar_map_homeomorph (i₁ := (Subtype.val : bdyQ → D.QuotSpace))
      (i₂ := D'.proj ∘ i) q β.symm (fun b => by
        change q b.1 = D'.proj (i (β.symm b))
        rw [← hqβ (β.symm b), β.apply_symm_apply])
  obtain ⟨e₂, -, he₂_inr⟩ := attachCollar_quotient_homeomorph D' i hinj_bdy
  refine ⟨hD'_USC, hsub_bdy, hinj_bdy, q, β, e₁.trans e₂, hq, hqβ, fun y => ?_⟩
  change e₂ (e₁ (attachCollarInr Subtype.val (β y, 1))) =
    (extendDecompToCollar D' i).proj (attachCollarInr i (y, 1))
  rw [he₁_inr (β y) 1, β.symm_apply_apply, he₂_inr y 1]

end Repositioning

/-! ### Full Collar Adding Lemma (BKKPR Lemma 25.1 / Lemma 26.11) -/

section CollarAddingMain

/-- **BKKPR Lemma 25.1 / Lemma 26.11 (The Collar Adding Lemma)**:
Let `D` be a USC decomposition of `Ball4 = ClosedUnitBall 4` (giving a skyscraper `Ŝ = D.QuotSpace`
with boundary `bdyS = D.proj '' S³`), equipped with:
1. an interior boundary collar `c : UnitSphere 4 × [0, 1] ↪ Ball4` with `c (u, 0) = u`
   (e.g., `standardBall4Collar`),
2. a boundary-shrinking isotopy sequence `H` with uniform limit `G_inf` whose point-inverses
   coincide with `∂D` (BKKPR Scholium 8.13), and
3. a `CollaredDefiningSequence S` realizing the repositioned decomposition `D'` on `Ball4`.

Then attaching an external collar `bdyS × [0, 1]` to `Ŝ = D.QuotSpace` yields a space homeomorphic
to `Ball4 = ClosedUnitBall 4` via a homeomorphism identifying the outer collar boundary
`bdyS × {1} ≃ₜ UnitSphere 4` with `UnitSphere 4 ⊆ Ball4`! -/
theorem collar_adding_lemma
    (D : Decomposition Ball4) (hD : D.IsUSC)
    (c : UnitSphere 4 × I → Ball4)
    (hc_emb : IsEmbedding c)
    (hc_zero : ∀ u : UnitSphere 4, c (u, 0) = sphereToBall4 u)
    (hc_open : IsOpen (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1})))
    (H : ℕ → I → (UnitSphere 4 ≃ₜ UnitSphere 4))
    (hH_cont : ∀ k, Continuous (fun p : I × UnitSphere 4 => H k p.1 p.2))
    (hH0 : ∀ k, H k 0 = Homeomorph.refl (UnitSphere 4))
    (G_inf : UnitSphere 4 → UnitSphere 4)
    (hconv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : I, ∀ u : UnitSphere 4,
      dist (H k s (partialComp H k u)) (G_inf u) < ε)
    (hfib : ∀ u₁ u₂ : UnitSphere 4, G_inf u₁ = G_inf u₂ ↔ D.rel (c (u₁, 0)) (c (u₂, 0)))
    (S : CollaredDefiningSequence)
    (hS : ∀ x y : Ball4,
      S.ball4Decomp.rel x y ↔ (repositionedDecomp c hc_emb H G_inf D hfib).rel x y) :
    let bdyS : Set D.QuotSpace := D.proj '' Set.range sphereToBall4
    ∃ (β : UnitSphere 4 ≃ₜ bdyS)
      (F : AttachCollar D.QuotSpace bdyS Subtype.val ≃ₜ Ball4),
      ∀ u : UnitSphere 4,
        F (attachCollarInr Subtype.val (β u, 1)) = sphereToBall4 u := by
  -- Step 1: Apply Lemma 25.2 to reposition `∂D` to singletons and pass the collar inside the quotient.
  have hi_eq : (fun u : UnitSphere 4 => c (u, 0)) = sphereToBall4 := funext hc_zero
  let D' := repositionedDecomp c hc_emb H G_inf D hfib
  obtain ⟨-, -, -, -, β₀, e_rep₀, -, -, he_rep₀_outer⟩ :=
    reposition_boundary_decomp_in_collar c hc_emb hc_open H hH_cont hH0 G_inf hconv D hD hfib
  have htrans : ∀ (j₁ j₂ : UnitSphere 4 → Ball4), j₁ = j₂ →
      (∃ (β : UnitSphere 4 ≃ₜ (D.proj '' Set.range j₁))
         (e : AttachCollar D.QuotSpace (D.proj '' Set.range j₁) Subtype.val ≃ₜ
                (extendDecompToCollar D' j₁).QuotSpace),
        ∀ u : UnitSphere 4, e (attachCollarInr Subtype.val (β u, 1)) =
          (extendDecompToCollar D' j₁).proj (attachCollarInr j₁ (u, 1))) →
      (∃ (β : UnitSphere 4 ≃ₜ (D.proj '' Set.range j₂))
         (e : AttachCollar D.QuotSpace (D.proj '' Set.range j₂) Subtype.val ≃ₜ
                (extendDecompToCollar D' j₂).QuotSpace),
        ∀ u : UnitSphere 4, e (attachCollarInr Subtype.val (β u, 1)) =
          (extendDecompToCollar D' j₂).proj (attachCollarInr j₂ (u, 1))) := by
    rintro j₁ _ rfl h; exact h
  obtain ⟨β, e_rep, he_rep_outer⟩ :=
    htrans (fun u => c (u, 0)) sphereToBall4 hi_eq ⟨β₀, e_rep₀, he_rep₀_outer⟩
  -- Step 2: Identify `(extendDecompToCollar D' sphereToBall4).QuotSpace` with
  -- `S.collaredDecomp.QuotSpace` via `attachCollar_ball4_homeomorph_collaredBall4`.
  obtain ⟨e_col, he_col_inl, he_col_inr⟩ := attachCollar_ball4_homeomorph_collaredBall4
  have hker_col : ∀ a₁ a₂ : AttachCollar Ball4 (UnitSphere 4) sphereToBall4,
      (extendDecompToCollar D' sphereToBall4).proj a₁ =
        (extendDecompToCollar D' sphereToBall4).proj a₂ ↔
      S.collaredDecomp.proj (e_col a₁) = S.collaredDecomp.proj (e_col a₂) := by
    intro a₁ a₂
    rw [Decomposition.proj_eq_iff, Decomposition.proj_eq_iff]
    have hrel_ball4 : ∀ x₁ x₂ : Ball4,
        S.collaredDecomp.rel (ball4ToCollared x₁) (ball4ToCollared x₂) ↔
        S.ball4Decomp.rel x₁ x₂ := by
      intro x₁ x₂
      constructor
      · rintro (heq | ⟨_, ⟨f, hf, hanti, rfl⟩, hx₁, hx₂⟩)
        · exact Or.inl (isEmbedding_ball4ToCollared.injective heq)
        · exact Or.inr ⟨((↑) : Ball4 → Euc 4) ⁻¹' (⋂ i, f i), ⟨f, hf, hanti, rfl⟩, hx₁, hx₂⟩
      · rintro (rfl | ⟨_, ⟨f, hf, hanti, rfl⟩, hx₁, hx₂⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨((↑) : CollaredBall4 → Euc 4) ⁻¹' (⋂ i, f i),
            ⟨f, hf, hanti, rfl⟩, hx₁, hx₂⟩
    have hnot_mem_col : ∀ y : CollaredBall4, 1 < ‖(y : Euc 4)‖ →
        ∀ E ∈ S.collaredDecomp.elements, y ∉ E := by
      rintro y hy _ ⟨f, hf, -, rfl⟩ hyE
      have hy0 : (y : Euc 4) ∈ f 0 := Set.mem_iInter.mp hyE 0
      have hy1 : ‖(y : Euc 4)‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (S.subset_ball4 0 (f 0) (hf 0) hy0)
      linarith
    have hrel_inl : ∀ x₁ x₂ : Ball4,
        (extendDecompToCollar D' sphereToBall4).rel (attachCollarInl sphereToBall4 x₁)
          (attachCollarInl sphereToBall4 x₂) ↔ D'.rel x₁ x₂ := by
      intro x₁ x₂
      constructor
      · rintro (heq | ⟨_, ⟨Δ, hΔ, rfl⟩, ⟨b₁, hb₁, h1⟩, ⟨b₂, hb₂, h2⟩⟩)
        · exact Or.inl (attachCollarInl_injective _ heq)
        · rw [attachCollarInl_injective _ h1] at hb₁
          rw [attachCollarInl_injective _ h2] at hb₂
          exact Or.inr ⟨Δ, hΔ, hb₁, hb₂⟩
      · rintro (rfl | ⟨Δ, hΔ, hx₁, hx₂⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨attachCollarInl sphereToBall4 '' Δ, ⟨Δ, hΔ, rfl⟩,
            ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
    have hcases : ∀ a : AttachCollar Ball4 (UnitSphere 4) sphereToBall4,
        (∃ x : Ball4, a = attachCollarInl sphereToBall4 x) ∨
        (∃ (u : UnitSphere 4) (t : I), (t : ℝ) > 0 ∧ a = attachCollarInr sphereToBall4 (u, t)) := by
      intro a
      induction a using Quotient.ind with
      | _ s =>
        cases s with
        | inl x => exact Or.inl ⟨x, rfl⟩
        | inr p =>
          rcases p with ⟨u, t⟩
          by_cases ht0 : (t : ℝ) = 0
          · have ht : t = 0 := Subtype.ext ht0
            subst ht
            exact Or.inl ⟨sphereToBall4 u, Quotient.sound ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨u, t, lt_of_le_of_ne t.2.1 (Ne.symm ht0), rfl⟩
    have hnot_ext_pos : ∀ (u : UnitSphere 4) (t : I), (t : ℝ) > 0 →
        ∀ E ∈ (extendDecompToCollar D' sphereToBall4).elements,
          attachCollarInr sphereToBall4 (u, t) ∉ E := by
      rintro u t ht _ ⟨Δ, -, rfl⟩ ⟨x, -, hx⟩
      have hrel : AttachCollarRel sphereToBall4 (Sum.inl x) (Sum.inr (u, t)) := Quotient.exact hx
      have ht0 : (t : ℝ) = 0 := congrArg Subtype.val hrel.1
      linarith
    have hnorm_pos : ∀ (u : UnitSphere 4) (t : I), (t : ℝ) > 0 →
        1 < ‖(e_col (attachCollarInr sphereToBall4 (u, t)) : Euc 4)‖ := by
      intro u t ht
      rw [he_col_inr u t, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.1]),
        norm_unitSphere, mul_one]
      linarith
    rcases hcases a₁ with ⟨x₁, rfl⟩ | ⟨u₁, t₁, ht₁, rfl⟩ <;>
    rcases hcases a₂ with ⟨x₂, rfl⟩ | ⟨u₂, t₂, ht₂, rfl⟩
    · rw [he_col_inl, he_col_inl, hrel_inl, hrel_ball4, hS]
    · constructor
      · rintro (heq | ⟨E, hE, -, h2⟩)
        · exact Or.inl (congrArg e_col heq)
        · exact (hnot_ext_pos u₂ t₂ ht₂ E hE h2).elim
      · rintro (heq | ⟨E, hE, -, h2⟩)
        · exact Or.inl (e_col.injective heq)
        · exact (hnot_mem_col _ (hnorm_pos u₂ t₂ ht₂) E hE h2).elim
    · constructor
      · rintro (heq | ⟨E, hE, h1, -⟩)
        · exact Or.inl (congrArg e_col heq)
        · exact (hnot_ext_pos u₁ t₁ ht₁ E hE h1).elim
      · rintro (heq | ⟨E, hE, h1, -⟩)
        · exact Or.inl (e_col.injective heq)
        · exact (hnot_mem_col _ (hnorm_pos u₁ t₁ ht₁) E hE h1).elim
    · constructor
      · rintro (heq | ⟨E, hE, h1, -⟩)
        · exact Or.inl (congrArg e_col heq)
        · exact (hnot_ext_pos u₁ t₁ ht₁ E hE h1).elim
      · rintro (heq | ⟨E, hE, h1, -⟩)
        · exact Or.inl (e_col.injective heq)
        · exact (hnot_mem_col _ (hnorm_pos u₁ t₁ ht₁) E hE h1).elim
  obtain ⟨e_mid, he_mid⟩ := homeomorphOfQuotientMaps
    (extendDecompToCollar D' sphereToBall4).proj_isQuotientMap
    (S.collaredDecomp.proj_isQuotientMap.comp e_col.isQuotientMap)
    hker_col
  -- Step 3: Apply Lemma 25.3 (`collared_ball_quotient_homeomorph_ball4`) to shrink the collared
  -- quotient to `Ball4` fixing the outer boundary.
  obtain ⟨e_shrink, he_shrink_outer⟩ := S.collared_ball_quotient_homeomorph_ball4
  -- Step 4: Compose the three homeomorphisms and verify the outer boundary identification.
  refine ⟨β, (e_rep.trans e_mid).trans e_shrink, fun u => ?_⟩
  change e_shrink (e_mid (e_rep (attachCollarInr Subtype.val (β u, 1)))) = sphereToBall4 u
  rw [he_rep_outer u, he_mid]
  have houter : e_col (attachCollarInr sphereToBall4 (u, 1)) = outerSphereToCollared u := by
    apply Subtype.ext
    rw [he_col_inr u 1]
    change (1 + (1 : ℝ)) • u.1 = (2 : ℝ) • u.1
    norm_num
  dsimp only [Function.comp_apply]
  rw [houter, he_shrink_outer u]

end CollarAddingMain

end Poincare4DModern.Core
