import WhiteheadSpanningDisk

/-!
# Radial height lifts of the original clasp disk: the exact injectivity criterion

Freedman 1982, p. 407: `d^j_k = δ^j_k + θ^j_k(δ^j_k)`, "with addition interpreted as translation in the radial `[0,1]`
coordinate", where "(a) On oriented arcs `γ, γ'`, paired under the immersion, `θ` is increasing on one and decreasing
on the other". In the product model `Ambient = Real.Angle × ℝ × ℂ` the radial coordinate is the level `y`; for a
height function `H` on the capsule `Ω` of `WhiteheadSpanningDisk` put `heightLift H p = ((p.1 : Angle), H p, p.2 · WI p.1)`.

* `injOn_heightLift_iff`: by the exact collision law `spanMap_eq_iff`, the lift is injective on `Ω` iff `H` separates
  the paired clasp preimages, `H (r, 0) ≠ H (r + 2π, 0)` for every `r ∈ [-1/8, 1/8]`;
* `not_injOn_heightLift_of_gt`, `not_injOn_heightLift_of_lt` (the one-sided obstruction recorded by root): a continuous
  `H` equal to `y₀` on the edge and strictly on one side of `y₀` on `spanInner` never gives an injective lift — the
  difference `H (r, 0) - H (r + 2π, 0)` changes sign between the two ends of the clasp arc;
* root's two-sided height `spanHeight ε p = ε x (1 - x²)(1 - t²)` with `x = (s - m) / w(t)`, `m = (a + b)/2`,
  `w(t) = (b - a)/2 + d √(1 - t²)`: continuous, zero on the edge, `|·| ≤ ε` on `Ω`, negative on the lower clasp branch
  and positive on the upper one except at their edge ends, and `spanHeight ε (r, 0) < spanHeight ε (r + 2π, 0)`;
  hence `injOn_heightLift_spanHeight`: the lift at level `y₀ + spanHeight ε` is injective on `Ω`, its edge is carried
  onto the original core at level `y₀` (`heightLift_spanHeight_image_spanEdge`), and it lies in `solidTorus 2`
  when `|y₀| + ε ≤ 2`.

Not claimed: a homeomorphism onto the image (needs `IsCompact Ω`, DS047), the boundary-collar removal, the
Cantor-level values on the hatched disks, local flatness, or properties (1)–(4) of p. 407. Nothing here concerns the
actual Casson handle.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real

/-! ### Height lifts and the injectivity criterion -/

/-- The lift of the spanning map by a level function `H`. -/
def heightLift (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Ambient := ((p.1 : Real.Angle), H p, (p.2 : ℂ) * WI p.1)

theorem heightLift_eq_iff {H : ℝ × ℝ → ℝ} {p q : ℝ × ℝ} :
    heightLift H p = heightLift H q ↔ spanMap p = spanMap q ∧ H p = H q := by
  constructor
  · intro h
    have h1 : (p.1 : Real.Angle) = q.1 := congrArg Prod.fst h
    have h2 : H p = H q := congrArg (fun z : Ambient => z.2.1) h
    have h3 : (p.2 : ℂ) * WI p.1 = (q.2 : ℂ) * WI q.1 := congrArg (fun z : Ambient => z.2.2) h
    exact ⟨Prod.ext h1 h3, h2⟩
  · rintro ⟨h, hH⟩
    have h1 : (p.1 : Real.Angle) = q.1 := congrArg Prod.fst h
    have h3 : (p.2 : ℂ) * WI p.1 = (q.2 : ℂ) * WI q.1 := congrArg Prod.snd h
    show ((p.1 : Real.Angle), H p, (p.2 : ℂ) * WI p.1) = ((q.1 : Real.Angle), H q, (q.2 : ℂ) * WI q.1)
    rw [h1, hH, h3]

theorem continuous_heightLift {H : ℝ × ℝ → ℝ} (hH : Continuous H) : Continuous (heightLift H) :=
  (Real.Angle.continuous_coe.comp continuous_fst).prodMk
    (hH.prodMk ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_WI.comp continuous_fst)))

theorem heightLift_mem_solidTorus {H : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ spanDomain) (hH : |H p| ≤ 2) :
    heightLift H p ∈ solidTorus 2 :=
  spanMap_lift_mem_solidTorus hp hH

/-- **The injectivity criterion**: a height lift of the clasp disk is injective on `Ω` iff it separates the two
preimages of every point of the clasp arc. -/
theorem injOn_heightLift_iff (H : ℝ × ℝ → ℝ) :
    InjOn (heightLift H) spanDomain ↔ ∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), H (r, 0) ≠ H (r + 2 * π, 0) := by
  constructor
  · intro hinj r hr hH
    have hm := clasp_mem_spanDomain hr
    exact clasp_ne r (hinj hm.1 hm.2 (heightLift_eq_iff.2
      ⟨(spanMap_clasp_eq r).trans (spanMap_clasp_shift_eq r).symm, hH⟩))
  · intro hsep p hp q hq hpq
    obtain ⟨h, hH⟩ := heightLift_eq_iff.1 hpq
    rcases (spanMap_eq_iff hp hq).1 h with e | ⟨r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact e
    · exact absurd hH (hsep r hr)
    · exact absurd hH.symm (hsep r hr)

/-- A height which is constant `y₀` on the edge carries the edge onto the original core at level `y₀`. -/
theorem heightLift_image_spanEdge {H : ℝ × ℝ → ℝ} {y₀ : ℝ} (hH : ∀ p ∈ spanEdge, H p = y₀) :
    heightLift H '' spanEdge =
      Set.range fun u : Real.Angle => (((tubeChart (u, 0)).1, y₀, (tubeChart (u, 0)).2) : Ambient) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨u, hu⟩ := exists_tubeChart_zero_eq hp
    refine ⟨u, ?_⟩
    show (((tubeChart (u, 0)).1, y₀, (tubeChart (u, 0)).2) : Ambient) =
      ((p.1 : Real.Angle), H p, (p.2 : ℂ) * WI p.1)
    rw [hu, hH p hp]
    rfl
  · rintro ⟨u, rfl⟩
    obtain ⟨p, hp, hpu⟩ := tubeChart_zero_mem_image u
    refine ⟨p, hp, ?_⟩
    show ((p.1 : Real.Angle), H p, (p.2 : ℂ) * WI p.1) =
      (((tubeChart (u, 0)).1, y₀, (tubeChart (u, 0)).2) : Ambient)
    rw [← hpu, hH p hp]
    rfl

/-! ### The one-sided obstruction -/

theorem continuous_claspDiff {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
    Continuous fun r : ℝ => H (r, 0) - H (r + 2 * π, 0) :=
  (hH.comp (continuous_id.prodMk continuous_const)).sub
    (hH.comp ((continuous_id.add continuous_const).prodMk continuous_const))

/-- **One-sided heights fail**: a continuous height equal to `y₀` on the edge and `> y₀` on `spanInner` never gives an
injective lift. -/
theorem not_injOn_heightLift_of_gt {H : ℝ × ℝ → ℝ} (hH : Continuous H) {y₀ : ℝ}
    (hedge : ∀ p ∈ spanEdge, H p = y₀) (hin : ∀ p ∈ spanInner, y₀ < H p) :
    ¬ InjOn (heightLift H) spanDomain := by
  rw [injOn_heightLift_iff]
  intro hsep
  have hlo : H (-(1 / 8), 0) - H (-(1 / 8) + 2 * π, 0) ≤ 0 := by
    rw [hedge _ clasp_lower_end.1]; linarith [hin _ clasp_lower_end.2]
  have hhi : 0 ≤ H (1 / 8, 0) - H (1 / 8 + 2 * π, 0) := by
    rw [hedge _ clasp_upper_end.2]; linarith [hin _ clasp_upper_end.1]
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (show (-(1 / 8) : ℝ) ≤ 1 / 8 by norm_num)
    (continuous_claspDiff hH).continuousOn ⟨hlo, hhi⟩
  exact hsep r hr (sub_eq_zero.1 hr0)

/-- The same with `< y₀` on `spanInner`. -/
theorem not_injOn_heightLift_of_lt {H : ℝ × ℝ → ℝ} (hH : Continuous H) {y₀ : ℝ}
    (hedge : ∀ p ∈ spanEdge, H p = y₀) (hin : ∀ p ∈ spanInner, H p < y₀) :
    ¬ InjOn (heightLift H) spanDomain := by
  rw [injOn_heightLift_iff]
  intro hsep
  have hlo : 0 ≤ H (-(1 / 8), 0) - H (-(1 / 8) + 2 * π, 0) := by
    rw [hedge _ clasp_lower_end.1]; linarith [hin _ clasp_lower_end.2]
  have hhi : H (1 / 8, 0) - H (1 / 8 + 2 * π, 0) ≤ 0 := by
    rw [hedge _ clasp_upper_end.2]; linarith [hin _ clasp_upper_end.1]
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (show (-(1 / 8) : ℝ) ≤ 1 / 8 by norm_num)
    (continuous_claspDiff hH).continuousOn ⟨hhi, hlo⟩
  exact hsep r hr (sub_eq_zero.1 hr0)

/-! ### Root's two-sided height -/

/-- The centre `m = (a + b)/2` of the capsule. -/
def spanMid : ℝ := (spanA + spanB) / 2

/-- The half-width `w(t) = (b - a)/2 + d √(1 - t²)` of the capsule at height `t`. -/
def spanHalf (t : ℝ) : ℝ := (spanB - spanA) / 2 + spanCap t

/-- The normalized coordinate `x = (s - m) / w(t)`. -/
def spanX (p : ℝ × ℝ) : ℝ := (p.1 - spanMid) / spanHalf p.2

/-- **Root's two-sided height** `h = ε x (1 - x²)(1 - t²)`. -/
def spanHeight (ε : ℝ) (p : ℝ × ℝ) : ℝ := ε * spanX p * (1 - spanX p ^ 2) * (1 - p.2 ^ 2)

theorem spanMid_eq : spanMid = π := by unfold spanMid spanA spanB; ring

theorem spanHalf_eq (t : ℝ) : spanHalf t = π + 15 / 128 + spanCap t := by unfold spanHalf spanA spanB; ring

theorem spanHalf_pos (t : ℝ) : 0 < spanHalf t := by
  rw [spanHalf_eq]
  have := spanCap_nonneg t
  have := pi_gt'
  linarith

theorem continuous_spanCap : Continuous spanCap :=
  continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))

theorem continuous_spanHalf : Continuous spanHalf := continuous_const.add continuous_spanCap

theorem continuous_spanX : Continuous spanX :=
  (continuous_fst.sub continuous_const).div (continuous_spanHalf.comp continuous_snd)
    (fun p => (spanHalf_pos p.2).ne')

theorem continuous_spanHeight (ε : ℝ) : Continuous (spanHeight ε) :=
  ((continuous_const.mul continuous_spanX).mul (continuous_const.sub (continuous_spanX.pow 2))).mul
    (continuous_const.sub (continuous_snd.pow 2))

theorem spanX_of_left {p : ℝ × ℝ} (h : p.1 = spanA - spanCap p.2) : spanX p = -1 := by
  unfold spanX
  rw [div_eq_iff (spanHalf_pos p.2).ne', h]
  unfold spanMid spanHalf
  ring

theorem spanX_of_right {p : ℝ × ℝ} (h : p.1 = spanB + spanCap p.2) : spanX p = 1 := by
  unfold spanX
  rw [div_eq_iff (spanHalf_pos p.2).ne', h]
  unfold spanMid spanHalf
  ring

/-- The height vanishes on the whole edge (sides and caps). -/
theorem spanHeight_of_mem_spanEdge (ε : ℝ) {p : ℝ × ℝ} (hp : p ∈ spanEdge) : spanHeight ε p = 0 := by
  obtain ⟨hd, hni⟩ := mem_spanEdge.1 hp
  obtain ⟨ht, hl, hu⟩ := mem_spanDomain.1 hd
  unfold spanHeight
  by_cases hA : p.1 = spanA - spanCap p.2
  · rw [spanX_of_left hA]; ring
  · by_cases hB : p.1 = spanB + spanCap p.2
    · rw [spanX_of_right hB]; ring
    · have habs : |p.2| = 1 := le_antisymm ht (not_lt.1 fun h => hni (mem_spanInner.2
          ⟨h, lt_of_le_of_ne hl (fun e => hA e.symm), lt_of_le_of_ne hu hB⟩))
      have h2 : p.2 ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
      rw [h2]; ring

theorem abs_spanX_le {p : ℝ × ℝ} (hp : p ∈ spanDomain) : |spanX p| ≤ 1 := by
  obtain ⟨_, hl, hu⟩ := mem_spanDomain.1 hp
  have hw := spanHalf_pos p.2
  unfold spanX
  rw [abs_div, abs_of_pos hw, div_le_one hw, abs_le]
  unfold spanMid spanHalf
  constructor <;> linarith

/-- `|h| ≤ ε` on the capsule. -/
theorem abs_spanHeight_le {ε : ℝ} (hε : 0 ≤ ε) {p : ℝ × ℝ} (hp : p ∈ spanDomain) : |spanHeight ε p| ≤ ε := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 (abs_spanX_le hp)
  obtain ⟨ht1, ht2⟩ := abs_le.1 (mem_spanDomain.1 hp).1
  have hx3 : 0 ≤ 1 - spanX p ^ 2 := by nlinarith
  have hx4 : 1 - spanX p ^ 2 ≤ 1 := by nlinarith [sq_nonneg (spanX p)]
  have ht3 : 0 ≤ 1 - p.2 ^ 2 := by nlinarith
  have ht4 : 1 - p.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2]
  have hA : |spanX p| * (1 - spanX p ^ 2) ≤ 1 := by
    have := abs_nonneg (spanX p)
    have := abs_le.2 ⟨hx1, hx2⟩
    nlinarith
  have hB : |spanX p| * (1 - spanX p ^ 2) * (1 - p.2 ^ 2) ≤ 1 := by
    have h0 : 0 ≤ |spanX p| * (1 - spanX p ^ 2) := mul_nonneg (abs_nonneg _) hx3
    nlinarith
  unfold spanHeight
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg hx3, abs_of_nonneg ht3]
  calc ε * |spanX p| * (1 - spanX p ^ 2) * (1 - p.2 ^ 2)
      = ε * (|spanX p| * (1 - spanX p ^ 2) * (1 - p.2 ^ 2)) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hB hε
    _ = ε := mul_one ε

theorem spanHalf_zero : spanHalf 0 = π + 1 / 8 := by
  rw [spanHalf_eq, spanCap_zero]; unfold spanD; ring

theorem spanX_clasp (r : ℝ) : spanX (r, 0) = (r - π) / (π + 1 / 8) := by
  show (r - spanMid) / spanHalf 0 = _
  rw [spanMid_eq, spanHalf_zero]

theorem spanX_clasp_shift (r : ℝ) : spanX (r + 2 * π, 0) = (r + π) / (π + 1 / 8) := by
  show (r + 2 * π - spanMid) / spanHalf 0 = _
  rw [spanMid_eq, spanHalf_zero]
  ring

theorem spanHeight_clasp_eq (ε r : ℝ) :
    spanHeight ε (r, 0) = ε * ((r - π) / (π + 1 / 8) * (1 - ((r - π) / (π + 1 / 8)) ^ 2)) := by
  show ε * spanX (r, 0) * (1 - spanX (r, 0) ^ 2) * (1 - (0 : ℝ) ^ 2) = _
  rw [spanX_clasp]
  ring

theorem spanHeight_clasp_shift_eq (ε r : ℝ) :
    spanHeight ε (r + 2 * π, 0) = ε * ((r + π) / (π + 1 / 8) * (1 - ((r + π) / (π + 1 / 8)) ^ 2)) := by
  show ε * spanX (r + 2 * π, 0) * (1 - spanX (r + 2 * π, 0) ^ 2) * (1 - (0 : ℝ) ^ 2) = _
  rw [spanX_clasp_shift]
  ring

/-- The cubic `x (1 - x²)` strictly increases from the lower to the upper clasp preimage. -/
theorem claspCubic_lt {r : ℝ} (h1 : -(1 / 8) ≤ r) (h2 : r ≤ 1 / 8) :
    (r - π) / (π + 1 / 8) * (1 - ((r - π) / (π + 1 / 8)) ^ 2) <
      (r + π) / (π + 1 / 8) * (1 - ((r + π) / (π + 1 / 8)) ^ 2) := by
  have hπ := pi_gt'
  have hW : 0 < π + 1 / 8 := by linarith
  have hW' : π + 1 / 8 ≠ 0 := hW.ne'
  rw [← sub_pos]
  have e : (r + π) / (π + 1 / 8) * (1 - ((r + π) / (π + 1 / 8)) ^ 2) -
      (r - π) / (π + 1 / 8) * (1 - ((r - π) / (π + 1 / 8)) ^ 2) =
      2 * π * ((π + 1 / 8) ^ 2 - 3 * r ^ 2 - π ^ 2) / (π + 1 / 8) ^ 3 := by
    field_simp
    ring
  rw [e]
  apply div_pos _ (pow_pos hW 3)
  apply mul_pos (by linarith)
  nlinarith

/-- **Separation**: on every pair of clasp preimages the upper point is strictly higher. -/
theorem spanHeight_clasp_lt {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8)) :
    spanHeight ε (r, 0) < spanHeight ε (r + 2 * π, 0) := by
  rw [spanHeight_clasp_eq, spanHeight_clasp_shift_eq]
  exact mul_lt_mul_of_pos_left (claspCubic_lt hr.1 hr.2) hε

/-- The lower clasp branch goes down, except at its edge end `r = -1/8`. -/
theorem spanHeight_clasp_neg {ε : ℝ} (hε : 0 < ε) {r : ℝ} (h1 : -(1 / 8) < r) (h2 : r ≤ 1 / 8) :
    spanHeight ε (r, 0) < 0 := by
  have hπ := pi_gt'
  have hW : 0 < π + 1 / 8 := by linarith
  rw [spanHeight_clasp_eq]
  have ha : -1 < (r - π) / (π + 1 / 8) := by rw [lt_div_iff₀ hW]; linarith
  have hb : (r - π) / (π + 1 / 8) < 0 := div_neg_of_neg_of_pos (by linarith) hW
  exact mul_neg_of_pos_of_neg hε (mul_neg_of_neg_of_pos hb (by nlinarith))

/-- The upper clasp branch goes up, except at its edge end `r = 1/8`. -/
theorem spanHeight_clasp_shift_pos {ε : ℝ} (hε : 0 < ε) {r : ℝ} (h1 : -(1 / 8) ≤ r) (h2 : r < 1 / 8) :
    0 < spanHeight ε (r + 2 * π, 0) := by
  have hπ := pi_gt'
  have hW : 0 < π + 1 / 8 := by linarith
  rw [spanHeight_clasp_shift_eq]
  have ha : (r + π) / (π + 1 / 8) < 1 := by rw [div_lt_one hW]; linarith
  have hb : 0 < (r + π) / (π + 1 / 8) := div_pos (by linarith) hW
  exact mul_pos hε (mul_pos hb (by nlinarith))

/-- **The explicit lift is injective**: at level `y₀ + spanHeight ε` (`ε > 0`) the clasp disk becomes an injective
continuous map of `Ω` into the 4-dimensional model. -/
theorem injOn_heightLift_spanHeight {ε : ℝ} (hε : 0 < ε) (y₀ : ℝ) :
    InjOn (heightLift fun p => y₀ + spanHeight ε p) spanDomain :=
  (injOn_heightLift_iff _).2 fun r hr h => by
    have h' : y₀ + spanHeight ε (r, 0) = y₀ + spanHeight ε (r + 2 * π, 0) := h
    have := spanHeight_clasp_lt hε hr
    linarith

theorem continuous_heightLift_spanHeight (ε y₀ : ℝ) :
    Continuous (heightLift fun p => y₀ + spanHeight ε p) :=
  continuous_heightLift (continuous_const.add (continuous_spanHeight ε))

/-- Its edge is the original core longitude at level `y₀`. -/
theorem heightLift_spanHeight_image_spanEdge (ε y₀ : ℝ) :
    heightLift (fun p => y₀ + spanHeight ε p) '' spanEdge =
      Set.range fun u : Real.Angle => (((tubeChart (u, 0)).1, y₀, (tubeChart (u, 0)).2) : Ambient) :=
  heightLift_image_spanEdge fun p hp => by
    show y₀ + spanHeight ε p = y₀
    rw [spanHeight_of_mem_spanEdge ε hp, add_zero]

/-- It lies in the level band `|y - y₀| ≤ ε`, hence in `solidTorus 2` when `|y₀| + ε ≤ 2`. -/
theorem heightLift_spanHeight_mem_solidTorus {ε y₀ : ℝ} (hε : 0 ≤ ε) (hy : |y₀| + ε ≤ 2) {p : ℝ × ℝ}
    (hp : p ∈ spanDomain) : heightLift (fun p => y₀ + spanHeight ε p) p ∈ solidTorus 2 := by
  apply heightLift_mem_solidTorus hp
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_spanHeight_le hε hp)
  show |y₀ + spanHeight ε p| ≤ 2
  rw [abs_le]
  constructor <;> linarith [neg_abs_le y₀, le_abs_self y₀]

end Poincare4D.BingShrinking.Whitehead
