import WhiteheadSpanningDiskTubeCollar

/-!
# The truncated clasp disk: the original disk minus its open boundary collar (CL-WHITEHEAD-COLLAR-TRUNCATION)

Freedman 1982, p. 407: "`Δ^j_k ∩ (⋃ b)` consists of a collar `c^j_k` on `∂Δ^j_k` and various closed subdisks `ω`. Let
`δ^j_k = Δ^j_k - int c^j_k`." For the ORIGINAL tube `spanClosedTube R` (`0 < R ≤ 2`) the truncation is
`truncDisk R = spanDomain \ (the four OPEN collars)`, the open collars being the four collar inequalities of
`WhiteheadSpanningDiskTube` with `<`. This file proves (`truncDisk_eq`) that it is the region
`{truncLeft R ≤ s ≤ truncRight R, |t| ≤ truncHalf R s}` under the continuous half-height `truncHalf R`
(`1 - R·wtr/‖WI s‖` over the sides, the half-ellipse of radius `ρ₀ = 1/4 - R·wtr` over the caps), that it is a compact
topological disk via an explicit homeomorphism with the closed unit disk of `ℂ` (fiberwise linear in `t`), whose
unit circle goes onto the parameter boundary `{|t| = truncHalf R s}` = the collar's inner circle, mapped by `spanMap`
onto the original tube's normal radius-`R` longitude; the residual preimage of the tube is that boundary plus the two
hatched disks, which are compact, lie in the truncated interior and are disjoint from each other and the boundary.
Nothing here concerns the box levels, a height function or the actual Casson handle.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology Filter

/-! ### The four open collars and the truncation -/

/-- The open side collar along `t = 1`. -/
def openCollarI (R : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ spanDomain ∧ spanA < p.1 ∧ p.1 < spanB ∧ (1 - p.2) * ‖WI p.1‖ < R * wtr}
/-- The open side collar along `t = -1`. -/
def openCollarIII (R : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ spanDomain ∧ spanA < p.1 ∧ p.1 < spanB ∧ (1 + p.2) * ‖WI p.1‖ < R * wtr}
/-- The open collar along the right cap. -/
def openCollarA (R : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ spanDomain ∧ spanB ≤ p.1 ∧ (1 / 4 - R * wtr) ^ 2 < ((p.1 - spanB) / wtε) ^ 2 + (p.2 / 4) ^ 2}
/-- The open collar along the left cap. -/
def openCollarB (R : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ spanDomain ∧ p.1 ≤ spanA ∧ (1 / 4 - R * wtr) ^ 2 < ((spanA - p.1) / wtε) ^ 2 + (p.2 / 4) ^ 2}

/-- **The truncated disk** `δ = Δ - int c`. -/
def truncDisk (R : ℝ) : Set (ℝ × ℝ) :=
  spanDomain \ (openCollarI R ∪ openCollarIII R ∪ openCollarA R ∪ openCollarB R)

/-- The radius `ρ₀ = 1/4 - R·wtr` of the inner cap ellipses. -/
def truncRho (R : ℝ) : ℝ := 1 / 4 - R * wtr

/-- The half-height of the truncated disk over `s`. -/
def truncHalf (R s : ℝ) : ℝ :=
  if s ≤ spanA then 4 * Real.sqrt (truncRho R ^ 2 - ((spanA - s) / wtε) ^ 2)
  else if spanB ≤ s then 4 * Real.sqrt (truncRho R ^ 2 - ((s - spanB) / wtε) ^ 2)
  else 1 - R * wtr / ‖WI s‖

/-- The left end of the truncated disk. -/
def truncLeft (R : ℝ) : ℝ := spanA - wtε * truncRho R
/-- The right end of the truncated disk. -/
def truncRight (R : ℝ) : ℝ := spanB + wtε * truncRho R

theorem truncRho_pos {R : ℝ} (hR : R ≤ 2) : 0 < truncRho R := by unfold truncRho wtr; linarith
theorem truncRho_le {R : ℝ} (hR0 : 0 ≤ R) : truncRho R ≤ 1 / 4 := by
  unfold truncRho; nlinarith [wtr_pos]

theorem spanA_lt_spanB : spanA < spanB := by unfold spanA spanB; linarith [pi_gt']

theorem truncHalf_of_le {R s : ℝ} (h : s ≤ spanA) :
    truncHalf R s = 4 * Real.sqrt (truncRho R ^ 2 - ((spanA - s) / wtε) ^ 2) := by
  simp only [truncHalf, h, ↓reduceIte]

theorem truncHalf_of_ge {R s : ℝ} (h : spanB ≤ s) :
    truncHalf R s = 4 * Real.sqrt (truncRho R ^ 2 - ((s - spanB) / wtε) ^ 2) := by
  have : ¬ s ≤ spanA := not_le.2 (spanA_lt_spanB.trans_le h)
  simp only [truncHalf, this, h, ↓reduceIte]

theorem truncHalf_of_mem {R s : ℝ} (h1 : spanA < s) (h2 : s < spanB) : truncHalf R s = 1 - R * wtr / ‖WI s‖ := by
  simp only [truncHalf, not_le.2 h1, not_le.2 h2, ↓reduceIte]

theorem side_eq_four_rho {R : ℝ} {s : ℝ} (h : ‖WI s‖ = 1 / 4) : 1 - R * wtr / ‖WI s‖ = 4 * truncRho R := by
  rw [h]; unfold truncRho; ring

theorem continuous_truncHalf {R : ℝ} (hR : R ≤ 2) : Continuous (truncHalf R) := by
  have hρ0 : 0 ≤ truncRho R := (truncRho_pos hR).le
  have hside : Continuous fun s : ℝ => 1 - R * wtr / ‖WI s‖ :=
    continuous_const.sub (continuous_const.div continuous_WI.norm fun s => (norm_WI_pos s).ne')
  have hcapL : Continuous fun s : ℝ => 4 * Real.sqrt (truncRho R ^ 2 - ((spanA - s) / wtε) ^ 2) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub
      (((continuous_const.sub continuous_id).div_const _).pow 2)))
  have hcapR : Continuous fun s : ℝ => 4 * Real.sqrt (truncRho R ^ 2 - ((s - spanB) / wtε) ^ 2) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub
      (((continuous_id.sub continuous_const).div_const _).pow 2)))
  have hend : ∀ x : ℝ, 4 * Real.sqrt (truncRho R ^ 2 - ((x - x) / wtε) ^ 2) = 4 * truncRho R := by
    intro x
    rw [sub_self, zero_div, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hρ0]
  have hinner : Continuous fun s : ℝ => if spanB ≤ s then 4 * Real.sqrt (truncRho R ^ 2 - ((s - spanB) / wtε) ^ 2)
      else 1 - R * wtr / ‖WI s‖ := by
    refine Continuous.if_le hcapR hside continuous_const continuous_id ?_
    intro s h
    have h' : spanB = s := h
    subst h'
    rw [hend, side_eq_four_rho norm_WI_spanB]
  show Continuous fun s : ℝ => if s ≤ spanA then 4 * Real.sqrt (truncRho R ^ 2 - ((spanA - s) / wtε) ^ 2)
    else if spanB ≤ s then 4 * Real.sqrt (truncRho R ^ 2 - ((s - spanB) / wtε) ^ 2) else 1 - R * wtr / ‖WI s‖
  refine Continuous.if_le hcapL hinner continuous_id continuous_const ?_
  intro s h
  have h' : s = spanA := h
  subst h'
  have hnot : ¬ spanB ≤ spanA := not_le.2 spanA_lt_spanB
  simp only [hnot, ↓reduceIte]
  rw [hend, side_eq_four_rho norm_WI_spanA]

/-! ### The truncated disk as the region under the half-height -/

/-- The cap computation: inside the inner ellipse of radius `ρ` iff under its half-height. -/
theorem cap_iff {X t ρ : ℝ} (hX : 0 ≤ X) (hρ : 0 ≤ ρ) :
    X ^ 2 + (t / 4) ^ 2 ≤ ρ ^ 2 ↔ X ≤ ρ ∧ |t| ≤ 4 * Real.sqrt (ρ ^ 2 - X ^ 2) := by
  constructor
  · intro h
    refine ⟨by nlinarith [sq_nonneg (t / 4)], ?_⟩
    have h2 : (t / 4) ^ 2 ≤ ρ ^ 2 - X ^ 2 := by linarith
    have h3 := Real.abs_le_sqrt h2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h3
    linarith
  · rintro ⟨h1, h2⟩
    have hn : 0 ≤ ρ ^ 2 - X ^ 2 := by nlinarith
    have h3 : |t| / 4 ≤ Real.sqrt (ρ ^ 2 - X ^ 2) := by linarith
    have h4 : (|t| / 4) ^ 2 ≤ ρ ^ 2 - X ^ 2 := by
      calc (|t| / 4) ^ 2 ≤ (Real.sqrt (ρ ^ 2 - X ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        _ = ρ ^ 2 - X ^ 2 := Real.sq_sqrt hn
    rw [div_pow, sq_abs] at h4
    rw [div_pow]
    linarith

/-- A point inside the outer ellipse of a cap lies in the capsule. -/
theorem mem_spanDomain_of_cap {s t X : ℝ} (hX : 0 ≤ X) (hcap : wtε * X = spanA - s ∨ wtε * X = s - spanB)
    (hs : s ≤ spanA ∨ spanB ≤ s) (h : X ^ 2 + (t / 4) ^ 2 ≤ (1 / 4) ^ 2) : (s, t) ∈ spanDomain := by
  have hπ := pi_gt'
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg X]
  have ht : |t| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact ht2
  have hin : 0 ≤ 1 - t ^ 2 := by linarith
  have h4X : 4 * X ≤ Real.sqrt (1 - t ^ 2) := by
    rw [Real.le_sqrt (by linarith) hin]; nlinarith
  have hcapX : wtε * X ≤ spanCap t := by
    unfold spanCap spanD; unfold wtε at *; nlinarith
  have hc0 := spanCap_nonneg t
  refine mem_spanDomain.2 ⟨ht, ?_, ?_⟩
  · show spanA - spanCap t ≤ s
    rcases hcap with e | e
    · linarith
    · rcases hs with hs | hs
      · have : s - spanB < 0 := by linarith [spanA_lt_spanB]
        unfold wtε at e; linarith
      · linarith [spanA_lt_spanB]
  · show s ≤ spanB + spanCap t
    rcases hcap with e | e
    · rcases hs with hs | hs
      · linarith [spanA_lt_spanB]
      · have : spanA - s < 0 := by linarith [spanA_lt_spanB]
        unfold wtε at e; linarith
    · linarith

/-- **The truncated disk is the region between `±truncHalf R` over `[truncLeft R, truncRight R]`.** -/
theorem mem_truncDisk_iff {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {p : ℝ × ℝ} :
    p ∈ truncDisk R ↔ truncLeft R ≤ p.1 ∧ p.1 ≤ truncRight R ∧ |p.2| ≤ truncHalf R p.1 := by
  have hπ := pi_gt'
  have hρ := truncRho_pos hR
  have hρ4 := truncRho_le hR0
  have hAB := spanA_lt_spanB
  obtain ⟨s, t⟩ := p
  simp only [truncDisk, Set.mem_sdiff, Set.mem_union, not_or]
  rcases le_or_gt s spanA with hs | hs
  · -- the left cap
    rw [truncHalf_of_le hs]
    have hX0 : 0 ≤ (spanA - s) / wtε := div_nonneg (by linarith) wtε_pos.le
    have hiff := cap_iff (t := t) hX0 hρ.le
    constructor
    · rintro ⟨hd, ⟨⟨-, -⟩, -⟩, hB⟩
      have hB' : ((spanA - s) / wtε) ^ 2 + (t / 4) ^ 2 ≤ truncRho R ^ 2 := by
        by_contra hc
        exact hB ⟨hd, hs, by unfold truncRho at hc; simp only at hc ⊢; linarith⟩
      obtain ⟨h1, h2⟩ := hiff.1 hB'
      refine ⟨?_, by unfold truncRight; have := mul_nonneg wtε_pos.le hρ.le; linarith, h2⟩
      rw [div_le_iff₀ wtε_pos] at h1
      unfold truncLeft; linarith
    · rintro ⟨h1, -, h2⟩
      have hXρ : (spanA - s) / wtε ≤ truncRho R := by
        rw [div_le_iff₀ wtε_pos]; unfold truncLeft at h1; linarith
      have hin := hiff.2 ⟨hXρ, h2⟩
      have hd : (s, t) ∈ spanDomain :=
        mem_spanDomain_of_cap hX0 (Or.inl (mul_div_cancel₀ _ wtε_pos.ne')) (Or.inl hs) (by nlinarith)
      refine ⟨hd, ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
      · exact absurd (mem_collarI.1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩).2.1 (by simp only; linarith)
      · exact absurd h.2.1 (by simp only; linarith)
      · exact absurd h.2.1 (by simp only; linarith)
      · have := h.2.2; simp only at this; unfold truncRho at hin; linarith
  · rcases lt_or_ge s spanB with hs' | hs'
    · -- the sides
      rw [truncHalf_of_mem hs hs']
      have hW := norm_WI_pos s
      constructor
      · rintro ⟨hd, ⟨⟨hI, hIII⟩, -⟩, -⟩
        have h1 : R * wtr ≤ (1 - t) * ‖WI s‖ := by
          by_contra hc; exact hI ⟨hd, hs, hs', by simp only; linarith⟩
        have h3 : R * wtr ≤ (1 + t) * ‖WI s‖ := by
          by_contra hc; exact hIII ⟨hd, hs, hs', by simp only; linarith⟩
        refine ⟨by unfold truncLeft; have := mul_nonneg wtε_pos.le hρ.le; linarith,
          by unfold truncRight; have := mul_nonneg wtε_pos.le hρ.le; linarith, ?_⟩
        have e1 : R * wtr / ‖WI s‖ ≤ 1 - t := by rw [div_le_iff₀ hW]; linarith
        have e2 : R * wtr / ‖WI s‖ ≤ 1 + t := by rw [div_le_iff₀ hW]; linarith
        rw [abs_le]
        constructor <;> linarith
      · rintro ⟨-, -, h2⟩
        obtain ⟨h2a, h2b⟩ := abs_le.1 h2
        have hq : 0 ≤ R * wtr / ‖WI s‖ := div_nonneg (mul_nonneg hR0 wtr_pos.le) hW.le
        have hmul : R * wtr / ‖WI s‖ * ‖WI s‖ = R * wtr := div_mul_cancel₀ _ hW.ne'
        have hc0 := spanCap_nonneg t
        have hd : (s, t) ∈ spanDomain :=
          mem_spanDomain.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by simp only; linarith,
            by simp only; linarith⟩
        refine ⟨hd, ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
        · have := h.2.2.2; simp only at this; nlinarith
        · have := h.2.2.2; simp only at this; nlinarith
        · have := h.2.1; simp only at this; linarith
        · have := h.2.1; simp only at this; linarith
    · -- the right cap
      rw [truncHalf_of_ge hs']
      have hX0 : 0 ≤ (s - spanB) / wtε := div_nonneg (by linarith) wtε_pos.le
      have hiff := cap_iff (t := t) hX0 hρ.le
      constructor
      · rintro ⟨hd, ⟨⟨-, -⟩, hA⟩, -⟩
        have hA' : ((s - spanB) / wtε) ^ 2 + (t / 4) ^ 2 ≤ truncRho R ^ 2 := by
          by_contra hc
          exact hA ⟨hd, hs', by unfold truncRho at hc; simp only at hc ⊢; linarith⟩
        obtain ⟨h1, h2⟩ := hiff.1 hA'
        refine ⟨by unfold truncLeft; have := mul_nonneg wtε_pos.le hρ.le; linarith, ?_, h2⟩
        rw [div_le_iff₀ wtε_pos] at h1
        unfold truncRight; linarith
      · rintro ⟨-, h1, h2⟩
        have hXρ : (s - spanB) / wtε ≤ truncRho R := by
          rw [div_le_iff₀ wtε_pos]; unfold truncRight at h1; linarith
        have hin := hiff.2 ⟨hXρ, h2⟩
        have hd : (s, t) ∈ spanDomain :=
          mem_spanDomain_of_cap hX0 (Or.inr (mul_div_cancel₀ _ wtε_pos.ne')) (Or.inr hs') (by nlinarith)
        refine ⟨hd, ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
        · exact absurd h.2.2.1 (by simp only; linarith)
        · exact absurd h.2.2.1 (by simp only; linarith)
        · have := h.2.2; simp only at this; unfold truncRho at hin; linarith
        · exact absurd h.2.1 (by simp only; linarith)

theorem truncDisk_eq {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) :
    truncDisk R = {p | truncLeft R ≤ p.1 ∧ p.1 ≤ truncRight R ∧ |p.2| ≤ truncHalf R p.1} := by
  ext p; exact mem_truncDisk_iff hR0 hR

/-! ### The half-height: zero exactly at the two ends -/

theorem truncLeft_le_spanA {R : ℝ} (hR : R ≤ 2) : truncLeft R ≤ spanA := by
  unfold truncLeft; have := mul_nonneg wtε_pos.le (truncRho_pos hR).le; linarith

theorem spanB_le_truncRight {R : ℝ} (hR : R ≤ 2) : spanB ≤ truncRight R := by
  unfold truncRight; have := mul_nonneg wtε_pos.le (truncRho_pos hR).le; linarith

theorem truncLeft_lt_truncRight {R : ℝ} (hR : R ≤ 2) : truncLeft R < truncRight R :=
  (truncLeft_le_spanA hR).trans_lt (spanA_lt_spanB.trans_le (spanB_le_truncRight hR))

theorem truncHalf_left {R : ℝ} (hR : R ≤ 2) : truncHalf R (truncLeft R) = 0 := by
  rw [truncHalf_of_le (truncLeft_le_spanA hR)]
  unfold truncLeft
  rw [show spanA - (spanA - wtε * truncRho R) = wtε * truncRho R by ring, mul_div_cancel_left₀ _ wtε_pos.ne',
    sub_self, Real.sqrt_zero, mul_zero]

theorem truncHalf_right {R : ℝ} (hR : R ≤ 2) : truncHalf R (truncRight R) = 0 := by
  rw [truncHalf_of_ge (spanB_le_truncRight hR)]
  unfold truncRight
  rw [show spanB + wtε * truncRho R - spanB = wtε * truncRho R by ring, mul_div_cancel_left₀ _ wtε_pos.ne',
    sub_self, Real.sqrt_zero, mul_zero]

theorem truncHalf_nonneg {R : ℝ} (hR : R ≤ 2) (s : ℝ) : 0 ≤ truncHalf R s := by
  unfold truncHalf
  split_ifs
  · positivity
  · positivity
  · have hW8 := norm_WI_ge s
    have hW := norm_WI_pos s
    have : R * wtr / ‖WI s‖ ≤ 1 / 16 := by
      rw [div_le_iff₀ hW]; unfold wtr; nlinarith
    linarith

theorem truncHalf_pos {R : ℝ} (hR : R ≤ 2) {s : ℝ} (h1 : truncLeft R < s) (h2 : s < truncRight R) :
    0 < truncHalf R s := by
  have hρ := truncRho_pos hR
  rcases le_or_gt s spanA with hs | hs
  · rw [truncHalf_of_le hs]
    have hX0 : 0 ≤ (spanA - s) / wtε := div_nonneg (by linarith) wtε_pos.le
    have hX : (spanA - s) / wtε < truncRho R := by
      rw [div_lt_iff₀ wtε_pos]; unfold truncLeft at h1; linarith
    have : 0 < truncRho R ^ 2 - ((spanA - s) / wtε) ^ 2 := by nlinarith
    positivity
  · rcases lt_or_ge s spanB with hs' | hs'
    · rw [truncHalf_of_mem hs hs']
      have hW8 := norm_WI_ge s
      have hW := norm_WI_pos s
      have : R * wtr / ‖WI s‖ ≤ 1 / 16 := by
        rw [div_le_iff₀ hW]; unfold wtr; nlinarith
      linarith
    · rw [truncHalf_of_ge hs']
      have hX0 : 0 ≤ (s - spanB) / wtε := div_nonneg (by linarith) wtε_pos.le
      have hX : (s - spanB) / wtε < truncRho R := by
        rw [div_lt_iff₀ wtε_pos]; unfold truncRight at h2; linarith
      have : 0 < truncRho R ^ 2 - ((s - spanB) / wtε) ^ 2 := by nlinarith
      positivity

/-! ### The parametrization by the closed unit disk -/

/-- Midpoint and half-length of `[truncLeft R, truncRight R]`. -/
def truncMid (R : ℝ) : ℝ := (truncLeft R + truncRight R) / 2
def truncLen (R : ℝ) : ℝ := (truncRight R - truncLeft R) / 2

/-- The affine coordinate `x ∈ [-1, 1] ↦ s ∈ [truncLeft R, truncRight R]`. -/
def truncS (R x : ℝ) : ℝ := truncMid R + x * truncLen R

/-- The fiber scaling `truncHalf R (truncS R x) / √(1 - x²)` (zero at `x = ±1`). -/
def truncRatio (R x : ℝ) : ℝ := truncHalf R (truncS R x) / Real.sqrt (1 - x ^ 2)

/-- **The parametrization** `z ↦ (truncS R (Re z), Im z · truncRatio R (Re z))`. -/
def truncParam (R : ℝ) (z : ℂ) : ℝ × ℝ := (truncS R z.re, z.im * truncRatio R z.re)

theorem truncLen_pos {R : ℝ} (hR : R ≤ 2) : 0 < truncLen R := by
  unfold truncLen; linarith [truncLeft_lt_truncRight hR]

theorem truncS_neg_one (R : ℝ) : truncS R (-1) = truncLeft R := by unfold truncS truncMid truncLen; ring
theorem truncS_one (R : ℝ) : truncS R 1 = truncRight R := by unfold truncS truncMid truncLen; ring

theorem truncS_mem {R : ℝ} (hR : R ≤ 2) {x : ℝ} (hx : |x| ≤ 1) :
    truncLeft R ≤ truncS R x ∧ truncS R x ≤ truncRight R := by
  have hL := truncLen_pos hR
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  constructor
  · rw [← truncS_neg_one]; unfold truncS; nlinarith
  · rw [← truncS_one]; unfold truncS; nlinarith

theorem truncS_mem_strict {R : ℝ} (hR : R ≤ 2) {x : ℝ} (hx : |x| < 1) :
    truncLeft R < truncS R x ∧ truncS R x < truncRight R := by
  have hL := truncLen_pos hR
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  constructor
  · rw [← truncS_neg_one]; unfold truncS; nlinarith
  · rw [← truncS_one]; unfold truncS; nlinarith

theorem truncS_injective {R : ℝ} (hR : R ≤ 2) : Function.Injective (truncS R) := by
  intro x y h
  unfold truncS at h
  have := truncLen_pos hR
  have h' : (x - y) * truncLen R = 0 := by linarith
  rcases mul_eq_zero.1 h' with h'' | h''
  · linarith
  · linarith

theorem abs_re_lt_one_or {z : ℂ} (hz : ‖z‖ ≤ 1) : |z.re| < 1 ∨ (|z.re| = 1 ∧ z.im = 0) := by
  have h2 := normSq_eq_re_im z
  have hn : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  rcases lt_or_eq_of_le (show |z.re| ≤ 1 from (Complex.abs_re_le_norm z).trans hz) with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have : z.re ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
    nlinarith [sq_nonneg z.im]

theorem abs_im_le_sqrt {z : ℂ} (hz : ‖z‖ ≤ 1) : |z.im| ≤ Real.sqrt (1 - z.re ^ 2) := by
  have h2 := normSq_eq_re_im z
  have hn : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  exact Real.abs_le_sqrt (by nlinarith)

/-- The fiber bound: `|Im z · truncRatio R (Re z)| ≤ truncHalf R (truncS R (Re z))` on the closed unit disk. -/
theorem abs_truncParam_snd_le {R : ℝ} (hR : R ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |(truncParam R z).2| ≤ truncHalf R (truncS R z.re) := by
  have hh := truncHalf_nonneg hR (truncS R z.re)
  show |z.im * truncRatio R z.re| ≤ _
  rcases abs_re_lt_one_or hz with h | ⟨-, h⟩
  · have hpos : 0 < Real.sqrt (1 - z.re ^ 2) := Real.sqrt_pos.2 (by nlinarith [abs_lt.1 h])
    unfold truncRatio
    rw [abs_mul, abs_div, abs_of_nonneg hh, abs_of_pos hpos, mul_div_assoc', div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_right (abs_im_le_sqrt hz) hh |>.trans_eq (mul_comm _ _)
  · rw [h, zero_mul, abs_zero]; exact hh

theorem truncParam_mem {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    truncParam R z ∈ truncDisk R := by
  rw [mem_truncDisk_iff hR0 hR]
  obtain ⟨h1, h2⟩ := truncS_mem hR ((Complex.abs_re_le_norm z).trans hz)
  exact ⟨h1, h2, abs_truncParam_snd_le hR hz⟩

theorem truncRatio_pos {R : ℝ} (hR : R ≤ 2) {x : ℝ} (hx : |x| < 1) : 0 < truncRatio R x := by
  obtain ⟨h1, h2⟩ := truncS_mem_strict hR hx
  have hpos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 (by nlinarith [abs_lt.1 hx])
  exact div_pos (truncHalf_pos hR h1 h2) hpos

theorem truncParam_injOn {R : ℝ} (hR : R ≤ 2) : InjOn (truncParam R) (closedBall (0 : ℂ) 1) := by
  intro z hz w hw h
  rw [mem_closedBall_zero_iff] at hz hw
  have hre : z.re = w.re := truncS_injective hR (congrArg Prod.fst h)
  have him : z.im * truncRatio R z.re = w.im * truncRatio R w.re := congrArg Prod.snd h
  rw [← hre] at him
  refine Complex.ext hre ?_
  rcases abs_re_lt_one_or hz with h1 | ⟨h1, h2⟩
  · exact mul_right_cancel₀ (truncRatio_pos hR h1).ne' him
  · rcases abs_re_lt_one_or hw with h3 | ⟨-, h4⟩
    · rw [← hre] at h3; linarith
    · rw [h2, h4]

theorem truncParam_surjOn {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) :
    SurjOn (truncParam R) (closedBall (0 : ℂ) 1) (truncDisk R) := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := (mem_truncDisk_iff hR0 hR).1 hp
  have hL := truncLen_pos hR
  set x := (p.1 - truncMid R) / truncLen R with hxdef
  have hSx : truncS R x = p.1 := by
    rw [hxdef]; unfold truncS; field_simp; ring
  have hx : |x| ≤ 1 := by
    rw [abs_le, hxdef, le_div_iff₀ hL, div_le_iff₀ hL]
    unfold truncMid truncLen; constructor <;> linarith
  rcases lt_or_eq_of_le hx with hx' | hx'
  · have hpos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 (by nlinarith [abs_lt.1 hx'])
    obtain ⟨hs1, hs2⟩ := truncS_mem_strict hR hx'
    have hh := truncHalf_pos hR hs1 hs2
    rw [hSx] at hh
    set y := p.2 * Real.sqrt (1 - x ^ 2) / truncHalf R p.1 with hydef
    refine ⟨⟨x, y⟩, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [Complex.norm_def, Complex.normSq_mk]
      rw [Real.sqrt_le_one]
      have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [abs_lt.1 hx'])
      have hy2 : y ^ 2 ≤ 1 - x ^ 2 := by
        rw [hydef, div_pow, mul_pow, hsq, div_le_iff₀ (by positivity)]
        have : p.2 ^ 2 ≤ truncHalf R p.1 ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
        nlinarith [sq_nonneg x]
      nlinarith
    · show (truncS R x, y * truncRatio R x) = p
      refine Prod.ext hSx ?_
      show y * truncRatio R x = p.2
      rw [hydef, truncRatio, hSx]
      field_simp
  · -- `x = ±1`: an end point, where the half-height vanishes
    have hend : truncHalf R p.1 = 0 := by
      rcases abs_eq (zero_le_one) |>.1 hx' with e | e
      · rw [← hSx, e, truncS_one, truncHalf_right hR]
      · rw [← hSx, e, truncS_neg_one, truncHalf_left hR]
    have ht : p.2 = 0 := by rw [hend] at h3; exact abs_nonpos_iff.1 h3
    refine ⟨⟨x, 0⟩, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [Complex.norm_def, Complex.normSq_mk, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]; exact hx
    · show (truncS R x, 0 * truncRatio R x) = p
      rw [zero_mul, hSx, ← ht]

theorem continuousOn_truncParam {R : ℝ} (hR : R ≤ 2) :
    ContinuousOn (truncParam R) (closedBall (0 : ℂ) 1) := by
  have hh := continuous_truncHalf hR
  have hS : Continuous (truncS R) := continuous_const.add (continuous_id.mul continuous_const)
  have hhS : Continuous fun z : ℂ => truncHalf R (truncS R z.re) := hh.comp (hS.comp Complex.continuous_re)
  refine ContinuousOn.prodMk (hS.comp Complex.continuous_re).continuousOn ?_
  intro z hz
  have hz' := mem_closedBall_zero_iff.1 hz
  rcases abs_re_lt_one_or hz' with h | ⟨h, h0⟩
  · -- inside: the scaling is continuous at `Re z`
    have hpos : Real.sqrt (1 - z.re ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith [abs_lt.1 h])).ne'
    have hsq : Continuous fun w : ℂ => Real.sqrt (1 - w.re ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.sub (Complex.continuous_re.pow 2))
    exact (Complex.continuous_im.continuousAt.mul (hhS.continuousAt.div hsq.continuousAt hpos)).continuousWithinAt
  · -- at `z = ±1`: squeeze by the half-height, which vanishes there
    have hval : truncHalf R (truncS R z.re) = 0 := by
      rcases abs_eq zero_le_one |>.1 h with e | e
      · rw [e, truncS_one, truncHalf_right hR]
      · rw [e, truncS_neg_one, truncHalf_left hR]
    show Tendsto (fun w : ℂ => w.im * truncRatio R w.re) (𝓝[closedBall 0 1] z) (𝓝 (z.im * truncRatio R z.re))
    rw [h0, zero_mul]
    refine squeeze_zero_norm' (a := fun w : ℂ => truncHalf R (truncS R w.re)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [Real.norm_eq_abs]
      exact abs_truncParam_snd_le hR (mem_closedBall_zero_iff.1 hw)
    · have := hhS.continuousAt (x := z)
      rw [ContinuousAt, hval] at this
      exact this.mono_left nhdsWithin_le_nhds

/-- **The truncated disk is a compact topological disk**: `truncParam R` is a homeomorphism from the closed unit
disk of `ℂ` onto it. -/
theorem exists_truncHomeo {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) :
    ∃ e : Metric.closedBall (0 : ℂ) 1 ≃ₜ truncDisk R, ∀ z, (e z : ℝ × ℝ) = truncParam R z := by
  let f : Metric.closedBall (0 : ℂ) 1 → truncDisk R :=
    fun z => ⟨truncParam R z, truncParam_mem hR0 hR (mem_closedBall_zero_iff.1 z.2)⟩
  have hf : Continuous f :=
    ((continuousOn_truncParam hR).comp_continuous continuous_subtype_val (fun z => z.2)).subtype_mk _
  have hinj : Function.Injective f := fun z w h =>
    Subtype.ext (truncParam_injOn hR z.2 w.2 (congrArg Subtype.val h))
  have hsurj : Function.Surjective f := by
    rintro ⟨p, hp⟩
    obtain ⟨z, hz, rfl⟩ := truncParam_surjOn hR0 hR hp
    exact ⟨⟨z, hz⟩, rfl⟩
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), fun z => rfl⟩

theorem isCompact_truncDisk {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) : IsCompact (truncDisk R) := by
  rw [← truncParam_surjOn hR0 hR |>.image_eq_of_mapsTo (fun z hz => truncParam_mem hR0 hR (mem_closedBall_zero_iff.1 hz))]
  exact (isCompact_closedBall 0 1).image_of_continuousOn (continuousOn_truncParam hR)

/-! ### The parameter boundary and the truncated interior -/

/-- The parameter boundary `{|t| = truncHalf R s}` of the truncated disk. -/
def truncEdge (R : ℝ) : Set (ℝ × ℝ) := {p | truncLeft R ≤ p.1 ∧ p.1 ≤ truncRight R ∧ |p.2| = truncHalf R p.1}

/-- The truncated interior `{|t| < truncHalf R s}`. -/
def truncInner (R : ℝ) : Set (ℝ × ℝ) := {p | truncLeft R < p.1 ∧ p.1 < truncRight R ∧ |p.2| < truncHalf R p.1}

theorem sqrt_one_sub_pos {x : ℝ} (h : |x| < 1) : 0 < Real.sqrt (1 - x ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [abs_lt.1 h])

theorem truncParam_snd_abs {R : ℝ} (hR : R ≤ 2) {z : ℂ} (h : |z.re| < 1) :
    |(truncParam R z).2| = |z.im| * truncHalf R (truncS R z.re) / Real.sqrt (1 - z.re ^ 2) := by
  show |z.im * truncRatio R z.re| = _
  rw [abs_mul, truncRatio, abs_div, abs_of_pos (sqrt_one_sub_pos h), abs_of_nonneg (truncHalf_nonneg hR _),
    mul_div_assoc]

theorem truncHalf_truncS_of_abs_eq_one {R : ℝ} (hR : R ≤ 2) {x : ℝ} (h : |x| = 1) :
    truncHalf R (truncS R x) = 0 := by
  rcases abs_eq zero_le_one |>.1 h with e | e
  · rw [e, truncS_one, truncHalf_right hR]
  · rw [e, truncS_neg_one, truncHalf_left hR]

theorem norm_eq_one_of_sq {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  have := normSq_eq_re_im z
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]

/-- **The unit circle goes onto the parameter boundary.** -/
theorem truncParam_image_sphere {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) :
    truncParam R '' sphere (0 : ℂ) 1 = truncEdge R := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨h1, h2⟩ := truncS_mem hR ((Complex.abs_re_le_norm z).trans hz.le)
    refine ⟨h1, h2, ?_⟩
    show |(truncParam R z).2| = truncHalf R (truncS R z.re)
    rcases abs_re_lt_one_or hz.le with h | ⟨h, h0⟩
    · rw [truncParam_snd_abs hR h]
      have hn := normSq_eq_re_im z
      rw [hz, one_pow] at hn
      have him : |z.im| = Real.sqrt (1 - z.re ^ 2) := by
        rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      rw [him, mul_div_assoc, mul_div_cancel₀ _ (sqrt_one_sub_pos h).ne']
    · show |z.im * truncRatio R z.re| = truncHalf R (truncS R z.re)
      rw [h0, zero_mul, abs_zero, truncHalf_truncS_of_abs_eq_one hR h]
  · rintro ⟨h1, h2, h3⟩
    have hpd : p ∈ truncDisk R := (mem_truncDisk_iff hR0 hR).2 ⟨h1, h2, h3.le⟩
    obtain ⟨z, hz, rfl⟩ := truncParam_surjOn hR0 hR hpd
    refine ⟨z, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
    have hz' := mem_closedBall_zero_iff.1 hz
    rcases abs_re_lt_one_or hz' with h | ⟨h, h0⟩
    · have hs := truncS_mem_strict hR h
      have hhpos := truncHalf_pos hR hs.1 hs.2
      have hpos := sqrt_one_sub_pos h
      have e := h3
      rw [truncParam_snd_abs hR h] at e
      have e' : |z.im| = Real.sqrt (1 - z.re ^ 2) := by
        have e2 : |z.im| * truncHalf R (truncS R z.re) = Real.sqrt (1 - z.re ^ 2) * truncHalf R (truncS R z.re) := by
          rw [div_eq_iff hpos.ne'] at e
          have : truncHalf R (truncParam R z).1 = truncHalf R (truncS R z.re) := rfl
          rw [this] at e
          linarith
        exact mul_right_cancel₀ hhpos.ne' e2
      have hsq : Real.sqrt (1 - z.re ^ 2) ^ 2 = 1 - z.re ^ 2 := Real.sq_sqrt (by nlinarith [abs_lt.1 h])
      apply norm_eq_one_of_sq
      rw [← sq_abs z.im, e', hsq]
      ring
    · apply norm_eq_one_of_sq
      rw [h0, ← sq_abs, h]
      ring

/-- **The open unit disk goes onto the truncated interior.** -/
theorem truncParam_image_ball {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) :
    truncParam R '' ball (0 : ℂ) 1 = truncInner R := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    have hre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt hz
    obtain ⟨h1, h2⟩ := truncS_mem_strict hR hre
    refine ⟨h1, h2, ?_⟩
    show |(truncParam R z).2| < truncHalf R (truncS R z.re)
    rw [truncParam_snd_abs hR hre]
    have hpos := sqrt_one_sub_pos hre
    have hh := truncHalf_pos hR h1 h2
    have hn := normSq_eq_re_im z
    have hlt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have him : |z.im| < Real.sqrt (1 - z.re ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    rw [div_lt_iff₀ hpos]
    nlinarith
  · rintro ⟨h1, h2, h3⟩
    have hpd : p ∈ truncDisk R := (mem_truncDisk_iff hR0 hR).2 ⟨h1.le, h2.le, h3.le⟩
    obtain ⟨z, hz, rfl⟩ := truncParam_surjOn hR0 hR hpd
    refine ⟨z, mem_ball_zero_iff.2 ?_, rfl⟩
    have hz' := mem_closedBall_zero_iff.1 hz
    rcases abs_re_lt_one_or hz' with h | ⟨h, h0⟩
    · have hs := truncS_mem_strict hR h
      have hhpos := truncHalf_pos hR hs.1 hs.2
      have hpos := sqrt_one_sub_pos h
      have e := h3
      rw [truncParam_snd_abs hR h] at e
      have e' : |z.im| < Real.sqrt (1 - z.re ^ 2) := by
        rw [div_lt_iff₀ hpos] at e
        have : truncHalf R (truncParam R z).1 = truncHalf R (truncS R z.re) := rfl
        rw [this] at e
        nlinarith
      have hsq : Real.sqrt (1 - z.re ^ 2) ^ 2 = 1 - z.re ^ 2 := Real.sq_sqrt (by nlinarith [abs_lt.1 h])
      have him2 : z.im ^ 2 < 1 - z.re ^ 2 := by
        rw [← sq_abs z.im, ← hsq]
        exact pow_lt_pow_left₀ e' (abs_nonneg _) two_ne_zero
      have hn := normSq_eq_re_im z
      nlinarith [norm_nonneg z]
    · exfalso
      rcases abs_eq zero_le_one |>.1 h with e | e
      · have : (truncParam R z).1 = truncRight R := by show truncS R z.re = _; rw [e, truncS_one]
        linarith
      · have : (truncParam R z).1 = truncLeft R := by show truncS R z.re = _; rw [e, truncS_neg_one]
        linarith

theorem isOpen_truncInner {R : ℝ} (hR : R ≤ 2) : IsOpen (truncInner R) := by
  have hh := continuous_truncHalf hR
  exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) (hh.comp continuous_fst)))

theorem truncInner_subset_truncDisk {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) : truncInner R ⊆ truncDisk R :=
  fun _ hp => (mem_truncDisk_iff hR0 hR).2 ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

theorem truncInner_subset_interior {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) : truncInner R ⊆ interior (truncDisk R) :=
  interior_maximal (truncInner_subset_truncDisk hR0 hR) (isOpen_truncInner hR)

theorem truncEdge_subset_truncDisk {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) : truncEdge R ⊆ truncDisk R :=
  fun _ hp => (mem_truncDisk_iff hR0 hR).2 ⟨hp.1, hp.2.1, hp.2.2.le⟩

theorem disjoint_truncInner_truncEdge (R : ℝ) : Disjoint (truncInner R) (truncEdge R) :=
  Set.disjoint_left.2 fun _ h1 h2 => absurd h2.2.2 (ne_of_lt h1.2.2)

/-! ### Explicit values of the collar map on the four pieces -/

theorem collarMap_arcI_eq {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {σ v : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    collarMap R ((σ : Real.Angle), ⟨v, hv0, hv1⟩) = (ΘI σ, 1 - wtr * R * v / ‖WI (ΘI σ)‖) := by
  obtain ⟨hm, he⟩ := collar_arcI hR0 hR h1 h2 hv0 hv1
  refine injOn_spanMap_collarSet hR (collarMap_mem hR0 hR _) (Or.inl (Or.inl (Or.inl hm))) ?_
  rw [spanMap_collarMap hR0 hR, he]
  show tubeChart ((σ : Real.Angle), ((v * R : ℝ) : ℂ) * collarNormal (σ : Real.Angle)) = _
  rw [collarNormal_coe h1 (h2.le.trans sW1_lt_sW4_add.le), normalG_of_arcI h2]

theorem collarMap_arcIII_eq {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {σ v : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    collarMap R ((σ : Real.Angle), ⟨v, hv0, hv1⟩) = (ΘIII σ, -1 + wtr * R * v / ‖WI (ΘIII σ)‖) := by
  have hπ := pi_gt'
  obtain ⟨hm, he⟩ := collar_arcIII hR0 hR h1 h2 hv0 hv1
  refine injOn_spanMap_collarSet hR (collarMap_mem hR0 hR _) (Or.inl (Or.inl (Or.inr hm))) ?_
  rw [spanMap_collarMap hR0 hR, he]
  show tubeChart ((σ : Real.Angle), ((v * R : ℝ) : ℂ) * collarNormal (σ : Real.Angle)) = _
  have h0 : sW4 < σ := by unfold sW2 at h1; unfold sW4; linarith
  have h3 : σ ≤ sW4 + 2 * π := by unfold sW3 at h2; unfold sW4; linarith
  rw [collarNormal_coe h0 h3, normalG_of_arcIII h1]

theorem collarMap_hookA_eq {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {σ v : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    collarMap R ((σ : Real.Angle), ⟨v, hv0, hv1⟩) =
      (spanB + wtε * (1 / 4 - wtr * R * v) * Real.cos (φA σ), 4 * (1 / 4 - wtr * R * v) * Real.sin (φA σ)) := by
  have hπ := pi_gt'
  obtain ⟨hm, he⟩ := collar_hookA hR0 hR h1 h2 hv0 hv1
  refine injOn_spanMap_collarSet hR (collarMap_mem hR0 hR _) (Or.inl (Or.inr hm)) ?_
  rw [spanMap_collarMap hR0 hR, he]
  show tubeChart ((σ : Real.Angle), ((v * R : ℝ) : ℂ) * collarNormal (σ : Real.Angle)) = _
  have h0 : sW4 < σ := by unfold sW1 at h1; unfold sW4; linarith
  have h3 : σ ≤ sW4 + 2 * π := by unfold sW2 at h2; unfold sW4; linarith
  rw [collarNormal_coe h0 h3, normalG_of_hookA h1 h2]

theorem collarMap_hookB_eq {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {σ v : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    collarMap R ((σ : Real.Angle), ⟨v, hv0, hv1⟩) =
      (spanA - wtε * (1 / 4 - wtr * R * v) * Real.cos (φB σ), 4 * (1 / 4 - wtr * R * v) * Real.sin (φB σ)) := by
  have hπ := pi_gt'
  obtain ⟨hm, he⟩ := collar_hookB hR0 hR h1 h2 hv0 hv1
  refine injOn_spanMap_collarSet hR (collarMap_mem hR0 hR _) (Or.inr hm) ?_
  rw [spanMap_collarMap hR0 hR, he]
  show tubeChart ((σ : Real.Angle), ((v * R : ℝ) : ℂ) * collarNormal (σ : Real.Angle)) = _
  have h0 : sW4 < σ := by unfold sW3 at h1; unfold sW4; linarith
  rw [collarNormal_coe h0 h2, normalG_of_hookB h1]

/-! ### The parameter boundary is the inner circle of the collar -/

theorem truncHalf_side_pos {R : ℝ} (hR : R ≤ 2) (s : ℝ) : 15 / 16 ≤ 1 - R * wtr / ‖WI s‖ := by
  have hW8 := norm_WI_ge s
  have hW := norm_WI_pos s
  have : R * wtr / ‖WI s‖ ≤ 1 / 16 := by rw [div_le_iff₀ hW]; unfold wtr; nlinarith
  linarith

theorem cap_point_half {R φ : ℝ} (hR : R ≤ 2) :
    4 * Real.sqrt (truncRho R ^ 2 - (truncRho R * Real.cos φ) ^ 2) = |4 * truncRho R * Real.sin φ| := by
  have hρ := truncRho_pos hR
  have hsc := Real.cos_sq_add_sin_sq φ
  rw [show truncRho R ^ 2 - (truncRho R * Real.cos φ) ^ 2 = (truncRho R * Real.sin φ) ^ 2 by
    linear_combination (-(truncRho R ^ 2)) * hsc, Real.sqrt_sq_eq_abs, mul_assoc, abs_mul 4,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]

theorem collarMap_one_mem_truncEdge {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) (u : Real.Angle) :
    collarMap R (u, ⟨1, zero_le_one, le_rfl⟩) ∈ truncEdge R := by
  have hπ := pi_gt'
  have hρ := truncRho_pos hR
  have hL := truncLeft_le_spanA hR
  have hRt := spanB_le_truncRight hR
  have hAB := spanA_lt_spanB
  have e1 : 1 / 4 - wtr * R * 1 = truncRho R := by unfold truncRho; ring
  obtain ⟨σ, hs1, hs2, rfl⟩ : ∃ σ : ℝ, sW4 < σ ∧ σ ≤ sW4 + 2 * π ∧ (σ : Real.Angle) = u :=
    ⟨sOf u, (sOf_mem u).1, (sOf_mem u).2, coe_sOf u⟩
  rcases lt_or_ge σ sW1 with h1 | h1
  · rw [collarMap_arcI_eq hR0 hR hs1 h1 zero_le_one le_rfl]
    have hΘ1 : spanA < ΘI σ := by unfold ΘI spanA; unfold sW4 at hs1; linarith
    have hΘ2 : ΘI σ < spanB := by unfold ΘI spanB; unfold sW1 at h1; linarith
    refine ⟨by show truncLeft R ≤ ΘI σ; linarith, by show ΘI σ ≤ truncRight R; linarith, ?_⟩
    show |1 - wtr * R * 1 / ‖WI (ΘI σ)‖| = truncHalf R (ΘI σ)
    rw [truncHalf_of_mem hΘ1 hΘ2, show wtr * R * 1 = R * wtr by ring,
      abs_of_nonneg (by linarith [truncHalf_side_pos hR (ΘI σ)])]
  · rcases le_or_gt σ sW2 with h2 | h2
    · rw [collarMap_hookA_eq hR0 hR h1 h2 zero_le_one le_rfl, e1]
      obtain ⟨hφ1, hφ2⟩ := φA_mem h1 h2
      have hcos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
      have hcos1 := Real.cos_le_one (φA σ)
      have hX : 0 ≤ wtε * truncRho R * Real.cos (φA σ) := mul_nonneg (mul_nonneg wtε_pos.le hρ.le) hcos
      have hX1 : wtε * truncRho R * Real.cos (φA σ) ≤ wtε * truncRho R :=
        mul_le_of_le_one_right (mul_nonneg wtε_pos.le hρ.le) hcos1
      refine ⟨by show truncLeft R ≤ _; linarith, by show _ ≤ truncRight R; unfold truncRight; linarith, ?_⟩
      show |4 * truncRho R * Real.sin (φA σ)| = truncHalf R (spanB + wtε * truncRho R * Real.cos (φA σ))
      rw [truncHalf_of_ge (by linarith), show (spanB + wtε * truncRho R * Real.cos (φA σ) - spanB) / wtε =
        truncRho R * Real.cos (φA σ) by field_simp [wtε_pos.ne']; ring, cap_point_half hR]
    · rcases lt_or_ge σ sW3 with h3 | h3
      · rw [collarMap_arcIII_eq hR0 hR h2 h3 zero_le_one le_rfl]
        have hΘ1 : spanA < ΘIII σ := by unfold ΘIII spanA; unfold sW3 at h3; linarith
        have hΘ2 : ΘIII σ < spanB := by unfold ΘIII spanB; unfold sW2 at h2; linarith
        refine ⟨by show truncLeft R ≤ ΘIII σ; linarith, by show ΘIII σ ≤ truncRight R; linarith, ?_⟩
        show |-1 + wtr * R * 1 / ‖WI (ΘIII σ)‖| = truncHalf R (ΘIII σ)
        rw [truncHalf_of_mem hΘ1 hΘ2, show wtr * R * 1 = R * wtr by ring,
          abs_of_nonpos (by linarith [truncHalf_side_pos hR (ΘIII σ)])]
        ring
      · rw [collarMap_hookB_eq hR0 hR h3 hs2 zero_le_one le_rfl, e1]
        obtain ⟨hφ1, hφ2⟩ := φB_mem h3 hs2
        have hcos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
        have hcos1 := Real.cos_le_one (φB σ)
        have hX : 0 ≤ wtε * truncRho R * Real.cos (φB σ) := mul_nonneg (mul_nonneg wtε_pos.le hρ.le) hcos
        have hX1 : wtε * truncRho R * Real.cos (φB σ) ≤ wtε * truncRho R :=
          mul_le_of_le_one_right (mul_nonneg wtε_pos.le hρ.le) hcos1
        refine ⟨by show truncLeft R ≤ _; unfold truncLeft; linarith, by show _ ≤ truncRight R; linarith, ?_⟩
        show |4 * truncRho R * Real.sin (φB σ)| = truncHalf R (spanA - wtε * truncRho R * Real.cos (φB σ))
        rw [truncHalf_of_le (by linarith), show (spanA - (spanA - wtε * truncRho R * Real.cos (φB σ))) / wtε =
          truncRho R * Real.cos (φB σ) by field_simp [wtε_pos.ne']; ring, cap_point_half hR]

/-- Every point of the parameter boundary is a collar point of depth one. -/
theorem exists_collarMap_one_eq {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ truncEdge R) :
    ∃ u : Real.Angle, collarMap R (u, ⟨1, zero_le_one, le_rfl⟩) = p := by
  have hπ := pi_gt'
  have hρ := truncRho_pos hR2
  have hAB := spanA_lt_spanB
  have e1 : 1 / 4 - wtr * R * 1 = truncRho R := by unfold truncRho; ring
  obtain ⟨s, t⟩ := p
  obtain ⟨h1, h2, h3⟩ := hp
  simp only at h1 h2 h3
  -- the cap case, shared by both caps
  have cap : ∀ X : ℝ, 0 ≤ X → X ≤ truncRho R → |t| = 4 * Real.sqrt (truncRho R ^ 2 - X ^ 2) →
      ∃ ρ φ : ℝ, ρ = truncRho R ∧ -(π / 2) ≤ φ ∧ φ ≤ π / 2 ∧ ρ * Real.cos φ = X ∧ ρ * Real.sin φ = t / 4 := by
    intro X hX0 hXρ h
    have hin : 0 ≤ truncRho R ^ 2 - X ^ 2 := by nlinarith
    have hsq : X ^ 2 + (t / 4) ^ 2 = truncRho R ^ 2 := by
      have : (t / 4) ^ 2 = truncRho R ^ 2 - X ^ 2 := by
        rw [div_pow, ← sq_abs, h, mul_pow, Real.sq_sqrt hin]; ring
      linarith
    obtain ⟨ρ, φ, hρ1, hρsq, hφ1, hφ2, hX, hY⟩ := exists_hook_polar hX0 hρ (le_of_eq hsq.symm)
    have hρeq : ρ = truncRho R := by nlinarith
    exact ⟨ρ, φ, hρeq, hφ1, hφ2, hX, hY⟩
  rcases le_or_gt s spanA with hs | hs
  · rw [truncHalf_of_le hs] at h3
    have hX0 : 0 ≤ (spanA - s) / wtε := div_nonneg (by linarith) wtε_pos.le
    have hXρ : (spanA - s) / wtε ≤ truncRho R := by
      rw [div_le_iff₀ wtε_pos]; unfold truncLeft at h1; linarith
    obtain ⟨ρ, φ, hρeq, hφ1, hφ2, hX, hY⟩ := cap _ hX0 hXρ h3
    obtain ⟨hb1, hb2, hφB⟩ := hookB_param hφ1 hφ2
    refine ⟨((cB + φ / κH : ℝ) : Real.Angle), ?_⟩
    rw [collarMap_hookB_eq hR.le hR2 hb1 hb2 zero_le_one le_rfl, hφB, e1, ← hρeq]
    refine Prod.ext ?_ ?_
    · show spanA - wtε * ρ * Real.cos φ = s
      rw [mul_assoc, hX, mul_div_cancel₀ _ wtε_pos.ne']; ring
    · show 4 * ρ * Real.sin φ = t
      rw [mul_assoc, hY]; ring
  · rcases lt_or_ge s spanB with hs' | hs'
    · rw [truncHalf_of_mem hs hs'] at h3
      have hpos := truncHalf_side_pos hR2 s
      rcases (abs_eq (by linarith)).1 h3 with e | e
      · have hσ1 : sW4 < (s + 3 * π - 3 / 4) / 4 := by unfold sW4; unfold spanA at hs; linarith
        have hσ2 : (s + 3 * π - 3 / 4) / 4 < sW1 := by unfold sW1; unfold spanB at hs'; linarith
        have hΘ : ΘI ((s + 3 * π - 3 / 4) / 4) = s := by unfold ΘI; ring
        refine ⟨(((s + 3 * π - 3 / 4) / 4 : ℝ) : Real.Angle), ?_⟩
        rw [collarMap_arcI_eq hR.le hR2 hσ1 hσ2 zero_le_one le_rfl, hΘ, e]
        congr 1; ring
      · have hσ1 : sW2 < (9 * π - 3 / 4 - s) / 4 := by unfold sW2; unfold spanB at hs'; linarith
        have hσ2 : (9 * π - 3 / 4 - s) / 4 < sW3 := by unfold sW3; unfold spanA at hs; linarith
        have hΘ : ΘIII ((9 * π - 3 / 4 - s) / 4) = s := by unfold ΘIII; ring
        refine ⟨(((9 * π - 3 / 4 - s) / 4 : ℝ) : Real.Angle), ?_⟩
        rw [collarMap_arcIII_eq hR.le hR2 hσ1 hσ2 zero_le_one le_rfl, hΘ, e]
        congr 1; ring
    · rw [truncHalf_of_ge hs'] at h3
      have hX0 : 0 ≤ (s - spanB) / wtε := div_nonneg (by linarith) wtε_pos.le
      have hXρ : (s - spanB) / wtε ≤ truncRho R := by
        rw [div_le_iff₀ wtε_pos]; unfold truncRight at h2; linarith
      obtain ⟨ρ, φ, hρeq, hφ1, hφ2, hX, hY⟩ := cap _ hX0 hXρ h3
      obtain ⟨ha1, ha2, hφA⟩ := hookA_param hφ1 hφ2
      refine ⟨((cA - φ / κH : ℝ) : Real.Angle), ?_⟩
      rw [collarMap_hookA_eq hR.le hR2 ha1 ha2 zero_le_one le_rfl, hφA, e1, ← hρeq]
      refine Prod.ext ?_ ?_
      · show spanB + wtε * ρ * Real.cos φ = s
        rw [mul_assoc, hX, mul_div_cancel₀ _ wtε_pos.ne']; ring
      · show 4 * ρ * Real.sin φ = t
        rw [mul_assoc, hY]; ring

/-- **The parameter boundary of the truncated disk is the inner circle of the collar.** -/
theorem truncEdge_eq {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    truncEdge R = collarMap R '' {p | (p.2 : ℝ) = 1} := by
  ext p
  constructor
  · intro hp
    obtain ⟨u, hu⟩ := exists_collarMap_one_eq hR hR2 hp
    exact ⟨(u, ⟨1, zero_le_one, le_rfl⟩), rfl, hu⟩
  · rintro ⟨⟨u, ⟨v, hv0, hv1⟩⟩, hv, rfl⟩
    have hv' : v = 1 := hv
    subst hv'
    exact collarMap_one_mem_truncEdge hR.le hR2 u

/-- **The parameter boundary maps onto the original tube's normal radius-`R` longitude.** -/
theorem spanMap_image_truncEdge {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    spanMap '' truncEdge R = tubeChart '' (collarTau R '' {p | (p.2 : ℝ) = 1}) := by
  rw [truncEdge_eq hR hR2, Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => spanMap_collarMap hR.le hR2 x

/-! ### The residual preimage of the tube -/

theorem mem_truncEdge_of_collar {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ truncDisk R)
    (hc : p ∈ collarSet R) : p ∈ truncEdge R := by
  obtain ⟨h1, h2, h3⟩ := (mem_truncDisk_iff hR0 hR).1 hp
  have hρ := truncRho_pos hR
  refine ⟨h1, h2, le_antisymm h3 ?_⟩
  obtain ⟨s, t⟩ := p
  simp only at h1 h2 h3 ⊢
  rcases hc with ((h | h) | h) | h
  · obtain ⟨-, ha, hb, hc⟩ := mem_collarI.1 h
    simp only at ha hb hc
    rw [truncHalf_of_mem ha hb]
    have hW := norm_WI_pos s
    have : 1 - R * wtr / ‖WI s‖ ≤ t := by
      have : R * wtr / ‖WI s‖ ≥ 1 - t := by rw [ge_iff_le, le_div_iff₀ hW]; linarith
      linarith
    exact this.trans (le_abs_self t)
  · obtain ⟨-, ha, hb, hc⟩ := mem_collarIII.1 h
    simp only at ha hb hc
    rw [truncHalf_of_mem ha hb]
    have hW := norm_WI_pos s
    have : 1 - R * wtr / ‖WI s‖ ≤ -t := by
      have : R * wtr / ‖WI s‖ ≥ 1 + t := by rw [ge_iff_le, le_div_iff₀ hW]; linarith
      linarith
    exact this.trans (neg_le_abs t)
  · obtain ⟨-, hb, hc⟩ := mem_collarA.1 h
    simp only at hb hc
    rw [truncHalf_of_ge hb]
    have hle : truncRho R ^ 2 - ((s - spanB) / wtε) ^ 2 ≤ (t / 4) ^ 2 := by unfold truncRho; linarith
    have := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
    linarith
  · obtain ⟨-, ha, hc⟩ := mem_collarB.1 h
    simp only at ha hc
    rw [truncHalf_of_le ha]
    have hle : truncRho R ^ 2 - ((spanA - s) / wtε) ^ 2 ≤ (t / 4) ^ 2 := by unfold truncRho; linarith
    have := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
    linarith

theorem truncEdge_subset_collarSet {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) : truncEdge R ⊆ collarSet R := by
  rw [truncEdge_eq hR hR2]
  rintro _ ⟨x, -, rfl⟩
  exact collarMap_mem hR.le hR2 x

theorem spanMap_mem_spanClosedTube_of_collarSet {R : ℝ} (hR : R ≤ 2) {p : ℝ × ℝ}
    (hp : p ∈ collarSet R) : spanMap p ∈ spanClosedTube R := by
  rcases hp with ((h | h) | h) | h
  · exact spanMap_mem_tubeSet_of_collarI h
  · exact spanMap_mem_tubeSet_of_collarIII h
  · exact spanMap_mem_tubeSet_of_collarA hR h
  · exact spanMap_mem_tubeSet_of_collarB hR h

theorem spanHatchLow_subset_truncDisk {R : ℝ} (hR : R ≤ 2) : spanHatchLow R ⊆ truncDisk R := by
  intro p hp
  obtain ⟨n1, n2, n3, n4⟩ := spanHatchLow_not_mem_collars hR hp
  refine ⟨spanInner_subset (spanHatchLow_subset_spanInner hR hp), ?_⟩
  rintro (((h | h) | h) | h)
  · exact n1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩
  · exact n2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩
  · exact n3 ⟨h.1, h.2.1, h.2.2.le⟩
  · exact n4 ⟨h.1, h.2.1, h.2.2.le⟩

theorem spanHatchHigh_subset_truncDisk {R : ℝ} (hR : R ≤ 2) : spanHatchHigh R ⊆ truncDisk R := by
  intro p hp
  obtain ⟨n1, n2, n3, n4⟩ := spanHatchHigh_not_mem_collars hR hp
  refine ⟨spanInner_subset (spanHatchHigh_subset_spanInner hR hp), ?_⟩
  rintro (((h | h) | h) | h)
  · exact n1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩
  · exact n2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩
  · exact n3 ⟨h.1, h.2.1, h.2.2.le⟩
  · exact n4 ⟨h.1, h.2.1, h.2.2.le⟩

/-- **The residual preimage**: in the truncated disk the original tube is met exactly in the parameter boundary
and the two hatched disks. -/
theorem truncDisk_inter_preimage {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    truncDisk R ∩ spanMap ⁻¹' spanClosedTube R = truncEdge R ∪ spanHatchLow R ∪ spanHatchHigh R := by
  ext p
  constructor
  · rintro ⟨hp, hx⟩
    have hmem : p ∈ spanDomain ∩ spanMap ⁻¹' spanClosedTube R := ⟨hp.1, hx⟩
    rw [spanDomain_inter_preimage_spanClosedTube hR.le hR2] at hmem
    rcases hmem with (⟨-, hc⟩ | h) | h
    · exact Or.inl (Or.inl (mem_truncEdge_of_collar hR.le hR2 hp hc))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro ((h | h) | h)
    · exact ⟨truncEdge_subset_truncDisk hR.le hR2 h,
        spanMap_mem_spanClosedTube_of_collarSet hR2 (truncEdge_subset_collarSet hR hR2 h)⟩
    · refine ⟨spanHatchLow_subset_truncDisk hR2 h, ?_⟩
      exact spanMap_mem_tubeSet_of_hatchA hR.le hR2 (by rw [← spanHatchLow_eq hR.le]; exact h)
    · refine ⟨spanHatchHigh_subset_truncDisk hR2 h, ?_⟩
      exact spanMap_mem_tubeSet_of_hatchB hR.le hR2 (by rw [← spanHatchHigh_eq hR.le]; exact h)

/-! ### The hatched disks lie in the truncated interior -/

theorem spanHatchLow_subset_truncInner {R : ℝ} (hR : R ≤ 2) : spanHatchLow R ⊆ truncInner R := by
  intro p hp
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := spanHatchLow_bounds hR hp
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have hs1 : spanA < p.1 := by unfold spanA; linarith
  have hs2 : p.1 < spanB := by unfold spanB; linarith
  refine ⟨by linarith [truncLeft_le_spanA hR], by linarith [spanB_le_truncRight hR], ?_⟩
  rw [truncHalf_of_mem hs1 hs2]
  linarith [truncHalf_side_pos hR p.1]

theorem spanHatchHigh_subset_truncInner {R : ℝ} (hR : R ≤ 2) : spanHatchHigh R ⊆ truncInner R := by
  intro p hp
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := spanHatchHigh_bounds hR hp
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have hs1 : spanA < p.1 := by unfold spanA; linarith
  have hs2 : p.1 < spanB := by unfold spanB; linarith
  refine ⟨by linarith [truncLeft_le_spanA hR], by linarith [spanB_le_truncRight hR], ?_⟩
  rw [truncHalf_of_mem hs1 hs2]
  linarith [truncHalf_side_pos hR p.1]

/-- **The truncated interior meets the original tube only in the two hatched disks.** -/
theorem truncInner_inter_preimage {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    truncInner R ∩ spanMap ⁻¹' spanClosedTube R = spanHatchLow R ∪ spanHatchHigh R := by
  ext p
  constructor
  · rintro ⟨hp, hx⟩
    have hmem : p ∈ truncDisk R ∩ spanMap ⁻¹' spanClosedTube R := ⟨truncInner_subset_truncDisk hR.le hR2 hp, hx⟩
    rw [truncDisk_inter_preimage hR hR2] at hmem
    rcases hmem with (h | h) | h
    · exact absurd h (Set.disjoint_left.1 (disjoint_truncInner_truncEdge R) hp)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨spanHatchLow_subset_truncInner hR2 h,
        ((truncDisk_inter_preimage hR hR2).symm ▸ Or.inl (Or.inr h) : p ∈ truncDisk R ∩ spanMap ⁻¹' _).2⟩
    · exact ⟨spanHatchHigh_subset_truncInner hR2 h,
        ((truncDisk_inter_preimage hR hR2).symm ▸ Or.inr h : p ∈ truncDisk R ∩ spanMap ⁻¹' _).2⟩

/-- **CL-WHITEHEAD-COLLAR-TRUNCATION**, for every `0 < R ≤ 2`: the original clasp disk with its open boundary
collar removed is a compact topological disk (`truncParam R`, from the closed unit disk of `ℂ`); its parameter
boundary is the collar's inner circle and maps onto the original tube's normal radius-`R` longitude; in it the tube
is met exactly in that boundary and the two hatched disks, which are compact, lie in the truncated interior (inside
the topological interior), and are disjoint from each other and from the boundary. -/
theorem exists_truncated_original_disk (R : ℝ) (hR : 0 < R) (hR2 : R ≤ 2) :
    ∃ e : Metric.closedBall (0 : ℂ) 1 ≃ₜ truncDisk R,
      (∀ z, (e z : ℝ × ℝ) = truncParam R z) ∧
      truncParam R '' Metric.sphere (0 : ℂ) 1 = truncEdge R ∧
      truncParam R '' Metric.ball (0 : ℂ) 1 = truncInner R ∧
      truncEdge R = collarMap R '' {p | (p.2 : ℝ) = 1} ∧
      spanMap '' truncEdge R = tubeChart '' (collarTau R '' {p | (p.2 : ℝ) = 1}) ∧
      (∀ p : Real.Angle × Set.Icc (0 : ℝ) 1, (p.2 : ℝ) = 1 → ‖(collarTau R p).2‖ = R) ∧
      truncDisk R ∩ spanMap ⁻¹' spanClosedTube R = truncEdge R ∪ spanHatchLow R ∪ spanHatchHigh R ∧
      truncInner R ∩ spanMap ⁻¹' spanClosedTube R = spanHatchLow R ∪ spanHatchHigh R ∧
      IsCompact (spanHatchLow R) ∧ IsCompact (spanHatchHigh R) ∧
      spanHatchLow R ⊆ truncInner R ∧ spanHatchHigh R ⊆ truncInner R ∧
      truncInner R ⊆ interior (truncDisk R) ∧
      Disjoint (spanHatchLow R) (spanHatchHigh R) ∧
      Disjoint (spanHatchLow R) (truncEdge R) ∧ Disjoint (spanHatchHigh R) (truncEdge R) := by
  obtain ⟨e, he⟩ := exists_truncHomeo hR.le hR2
  refine ⟨e, he, truncParam_image_sphere hR.le hR2, truncParam_image_ball hR.le hR2, truncEdge_eq hR hR2,
    spanMap_image_truncEdge hR hR2, fun p hp => norm_collarTau_of_one hR.le hp, truncDisk_inter_preimage hR hR2,
    truncInner_inter_preimage hR hR2, isCompact_spanHatchLow R, isCompact_spanHatchHigh R,
    spanHatchLow_subset_truncInner hR2, spanHatchHigh_subset_truncInner hR2,
    truncInner_subset_interior hR.le hR2, disjoint_spanHatchLow_spanHatchHigh hR2, ?_, ?_⟩
  · exact (disjoint_truncInner_truncEdge R).mono_left (spanHatchLow_subset_truncInner hR2)
  · exact (disjoint_truncInner_truncEdge R).mono_left (spanHatchHigh_subset_truncInner hR2)

end Poincare4D.BingShrinking.Whitehead
