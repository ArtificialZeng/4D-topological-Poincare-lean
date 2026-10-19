import ChartPlaneFlat
import WhiteheadSpanningDiskBoxHeight

/-!
# The lifted truncated longitude disk is a flat 2-cell (CL-WHITEHEAD-LONGITUDE-FLATNESS)

Freedman 1982, p. 409: "The disks limiting `{d_{k+1}}` are graph over flat disks and thus flat"; Theorem 8.1, Step 2
(p. 431, `theorem81_assembly`, input `hflat₂`) consumes flat 2-cells in the sense of `IsFlatTwoCell`
(`FlatCellStar.lean`): the image of `plane ∩ closedBall 0 1` under an open embedding of the WHOLE `ℝ⁴`.

This file proves that for every continuous height `H : ℝ × ℝ → ℝ` that separates the clasp pairs
(`H (r, 0) ≠ H (r + 2π, 0)` for `r ∈ [-1/8, 1/8]`, exactly the criterion `injOn_heightLift_iff`), the lifted truncated
original clasp disk `heightLift H '' truncDisk R` is a flat 2-cell of `Ambient` (`0 < R ≤ 2`); in particular so is
`boxLift W L '' truncDisk R` for `W > 0`. The witness is `P ∘ Σ ∘ G ∘ coordHomeo ∘ compress M`:

* `truncScale R`: a continuous POSITIVE scale on all of `ℝ` with `truncScale R (truncS R x) · √(1 - x²) =
  truncHalf R (truncS R x)` on `[-1, 1]` (possible because the caps of `δ` are exact ellipses), so that
  `(x, y) ↦ (truncS R x, y · truncScale R (truncS R x))` is a homeomorphism of the plane carrying the closed unit
  disk ONTO `truncDisk R` (`mem_truncDisk_iff_scale`);
* `G`, its thickening by `η` in the two normal directions; `Σ (s, y, ζ) = (s, y + H (s, Re ζ), ζ · WI s)`, a
  homeomorphism of `ℝ × ℝ × ℂ`; `P`, the angle covering `ℝ × ℝ × ℂ → Ambient` (an open map);
* `P` is injective on the image of the ball of radius `√(1 + 1/M²)`: two points of the image over the same angle
  are over `s` and `s + 2π` with `s` near the clasp interval, where the clasp-height margin (compactness,
  `exists_clasp_margin`) beats the `η`-thickening.

Nothing about the Cantor sub-induction, descendants, properties (1)–(4) or the actual Casson handle is claimed.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology Filter Function

/-- `ℝ⁴` (`Whitehead.E4` is a tube-chart piece, so the model space is named explicitly). -/
local notation "ℝ⁴" => Poincare4D.BingShrinking.E4

/-! ### A global fiber scale for the truncated disk -/

/-- The left-cap scale, evaluated at `min s spanA`. -/
def scaleL (R s : ℝ) : ℝ :=
  4 * truncLen R * Real.sqrt ((wtε * truncRho R + spanA - min s spanA) / (wtε ^ 2 * (truncRight R - min s spanA)))

/-- The right-cap scale, evaluated at `max s spanB`. -/
def scaleR (R s : ℝ) : ℝ :=
  4 * truncLen R * Real.sqrt ((wtε * truncRho R + max s spanB - spanB) / (wtε ^ 2 * (max s spanB - truncLeft R)))

/-- The clamp of `s` to `[spanA, spanB]`. -/
def sideClamp (s : ℝ) : ℝ := max (min s spanB) spanA

/-- The side scale, evaluated at `s` clamped to `[spanA, spanB]`. -/
def scaleM (R s : ℝ) : ℝ :=
  (1 - R * wtr / ‖WI (sideClamp s)‖) * truncLen R /
    Real.sqrt ((sideClamp s - truncLeft R) * (truncRight R - sideClamp s))

/-- **The global fiber scale** of the truncated disk. -/
def truncScale (R s : ℝ) : ℝ :=
  if s ≤ spanA then scaleL R s else if spanB ≤ s then scaleR R s else scaleM R s

theorem truncLeft_eq (R : ℝ) : truncLeft R = truncMid R - truncLen R := by unfold truncMid truncLen; ring
theorem truncRight_eq (R : ℝ) : truncRight R = truncMid R + truncLen R := by unfold truncMid truncLen; ring

theorem wtε_mul_truncRho_pos {R : ℝ} (hR : R ≤ 2) : 0 < wtε * truncRho R := mul_pos wtε_pos (truncRho_pos hR)

theorem spanA_lt_truncRight {R : ℝ} (hR : R ≤ 2) : spanA < truncRight R :=
  spanA_lt_spanB.trans_le (spanB_le_truncRight hR)

theorem truncLeft_lt_spanB {R : ℝ} (hR : R ≤ 2) : truncLeft R < spanB :=
  (truncLeft_le_spanA hR).trans_lt spanA_lt_spanB

theorem sideClamp_mem (s : ℝ) : spanA ≤ sideClamp s ∧ sideClamp s ≤ spanB :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) spanA_lt_spanB.le⟩

theorem sideClamp_of_mem {s : ℝ} (h1 : spanA ≤ s) (h2 : s ≤ spanB) : sideClamp s = s := by
  rw [sideClamp, min_eq_left h2, max_eq_left h1]

theorem side_prod_pos {R : ℝ} (hR : R ≤ 2) (s : ℝ) :
    0 < (sideClamp s - truncLeft R) * (truncRight R - sideClamp s) := by
  obtain ⟨h1, h2⟩ := sideClamp_mem s
  have := wtε_mul_truncRho_pos hR
  have hl : truncLeft R < sideClamp s := by unfold truncLeft; linarith
  have hr : sideClamp s < truncRight R := by unfold truncRight; linarith
  exact mul_pos (by linarith) (by linarith)

theorem continuous_sideClamp : Continuous sideClamp :=
  (continuous_id.min continuous_const).max continuous_const

theorem continuous_scaleL {R : ℝ} (hR : R ≤ 2) : Continuous (scaleL R) := by
  have hm : Continuous fun s : ℝ => min s spanA := continuous_id.min continuous_const
  refine continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub hm).div
    (continuous_const.mul (continuous_const.sub hm)) fun s => ?_))
  have := spanA_lt_truncRight hR
  have : min s spanA ≤ spanA := min_le_right _ _
  have : 0 < wtε ^ 2 := by have := wtε_pos; positivity
  exact (mul_pos this (by linarith)).ne'

theorem continuous_scaleR {R : ℝ} (hR : R ≤ 2) : Continuous (scaleR R) := by
  have hm : Continuous fun s : ℝ => max s spanB := continuous_id.max continuous_const
  refine continuous_const.mul (Real.continuous_sqrt.comp (((continuous_const.add hm).sub continuous_const).div
    (continuous_const.mul (hm.sub continuous_const)) fun s => ?_))
  have := truncLeft_lt_spanB hR
  have : spanB ≤ max s spanB := le_max_right _ _
  have : 0 < wtε ^ 2 := by have := wtε_pos; positivity
  exact (mul_pos this (by linarith)).ne'

theorem continuous_scaleM {R : ℝ} (hR : R ≤ 2) : Continuous (scaleM R) := by
  refine ((continuous_const.sub (continuous_const.div (continuous_WI.comp continuous_sideClamp).norm
    fun s => (norm_WI_pos _).ne')).mul continuous_const).div (Real.continuous_sqrt.comp
    ((continuous_sideClamp.sub continuous_const).mul (continuous_const.sub continuous_sideClamp))) fun s => ?_
  exact (Real.sqrt_pos.2 (side_prod_pos hR s)).ne'

theorem scaleL_pos {R : ℝ} (hR : R ≤ 2) (s : ℝ) : 0 < scaleL R s := by
  have h1 := spanA_lt_truncRight hR
  have h2 : min s spanA ≤ spanA := min_le_right _ _
  have h3 := wtε_mul_truncRho_pos hR
  have h4 : 0 < wtε ^ 2 := by have := wtε_pos; positivity
  have hL := truncLen_pos hR
  unfold scaleL
  exact mul_pos (by positivity) (Real.sqrt_pos.2 (div_pos (by linarith) (mul_pos h4 (by linarith))))

theorem scaleR_pos {R : ℝ} (hR : R ≤ 2) (s : ℝ) : 0 < scaleR R s := by
  have h1 := truncLeft_lt_spanB hR
  have h2 : spanB ≤ max s spanB := le_max_right _ _
  have h3 := wtε_mul_truncRho_pos hR
  have h4 : 0 < wtε ^ 2 := by have := wtε_pos; positivity
  have hL := truncLen_pos hR
  unfold scaleR
  exact mul_pos (by positivity) (Real.sqrt_pos.2 (div_pos (by linarith) (mul_pos h4 (by linarith))))

theorem scaleM_pos {R : ℝ} (hR : R ≤ 2) (s : ℝ) : 0 < scaleM R s := by
  have h1 := truncHalf_side_pos hR (sideClamp s)
  have hL := truncLen_pos hR
  unfold scaleM
  exact div_pos (mul_pos (by linarith) hL) (Real.sqrt_pos.2 (side_prod_pos hR s))

theorem truncScale_pos {R : ℝ} (hR : R ≤ 2) (s : ℝ) : 0 < truncScale R s := by
  unfold truncScale
  split_ifs
  · exact scaleL_pos hR s
  · exact scaleR_pos hR s
  · exact scaleM_pos hR s

/-- The left-cap identity. -/
theorem scaleL_mul {R s : ℝ} (hR : R ≤ 2) (h2 : s ≤ spanA) :
    scaleL R s * Real.sqrt ((s - truncLeft R) * (truncRight R - s)) = truncLen R * truncHalf R s := by
  have hρ := wtε_mul_truncRho_pos hR
  have hr := spanA_lt_truncRight hR
  have he : wtε ≠ 0 := wtε_pos.ne'
  have hrs : truncRight R - s ≠ 0 := by linarith
  rw [truncHalf_of_le h2, scaleL, min_eq_left h2, mul_assoc,
    ← Real.sqrt_mul (div_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (by linarith)))]
  have key : (wtε * truncRho R + spanA - s) / (wtε ^ 2 * (truncRight R - s)) *
      ((s - truncLeft R) * (truncRight R - s)) = truncRho R ^ 2 - ((spanA - s) / wtε) ^ 2 := by
    unfold truncLeft
    field_simp
    ring
  rw [key]
  ring

/-- The right-cap identity. -/
theorem scaleR_mul {R s : ℝ} (hR : R ≤ 2) (h1 : spanB ≤ s) :
    scaleR R s * Real.sqrt ((s - truncLeft R) * (truncRight R - s)) = truncLen R * truncHalf R s := by
  have hρ := wtε_mul_truncRho_pos hR
  have hl := truncLeft_lt_spanB hR
  have he : wtε ≠ 0 := wtε_pos.ne'
  have hls : s - truncLeft R ≠ 0 := by linarith
  rw [truncHalf_of_ge h1, scaleR, max_eq_left h1, mul_assoc,
    ← Real.sqrt_mul (div_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (by linarith)))]
  have key : (wtε * truncRho R + s - spanB) / (wtε ^ 2 * (s - truncLeft R)) *
      ((s - truncLeft R) * (truncRight R - s)) = truncRho R ^ 2 - ((s - spanB) / wtε) ^ 2 := by
    unfold truncRight
    field_simp
    ring
  rw [key]
  ring

/-- The side identity. -/
theorem scaleM_mul {R s : ℝ} (hR : R ≤ 2) (h1 : spanA ≤ s) (h2 : s ≤ spanB) :
    scaleM R s * Real.sqrt ((s - truncLeft R) * (truncRight R - s)) =
      truncLen R * (1 - R * wtr / ‖WI s‖) := by
  have hp := side_prod_pos hR s
  rw [sideClamp_of_mem h1 h2] at hp
  rw [scaleM, sideClamp_of_mem h1 h2, div_mul_cancel₀ _ (Real.sqrt_pos.2 hp).ne', mul_comm]

theorem truncScale_mul {R s : ℝ} (hR : R ≤ 2) :
    truncScale R s * Real.sqrt ((s - truncLeft R) * (truncRight R - s)) = truncLen R * truncHalf R s := by
  unfold truncScale
  split_ifs with hA hB
  · exact scaleL_mul hR hA
  · exact scaleR_mul hR hB
  · rw [scaleM_mul hR (not_le.1 hA).le (not_le.1 hB).le, truncHalf_of_mem (not_le.1 hA) (not_le.1 hB)]

theorem continuous_truncScale {R : ℝ} (hR : R ≤ 2) : Continuous (truncScale R) := by
  have hρ := wtε_mul_truncRho_pos hR
  -- the junction values agree, by cancelling the positive square root
  have hjB : scaleR R spanB = scaleM R spanB := by
    have hp : 0 < (spanB - truncLeft R) * (truncRight R - spanB) := by
      have := truncLeft_lt_spanB hR; unfold truncRight; nlinarith
    refine mul_right_cancel₀ (Real.sqrt_pos.2 hp).ne' ?_
    rw [scaleR_mul hR le_rfl, scaleM_mul hR spanA_lt_spanB.le le_rfl,
      truncHalf_of_ge le_rfl, side_eq_four_rho norm_WI_spanB, sub_self, zero_div, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_sq (truncRho_pos hR).le]
  have hjA : scaleL R spanA = scaleM R spanA := by
    have hp : 0 < (spanA - truncLeft R) * (truncRight R - spanA) := by
      have := spanA_lt_truncRight hR; unfold truncLeft; nlinarith
    refine mul_right_cancel₀ (Real.sqrt_pos.2 hp).ne' ?_
    rw [scaleL_mul hR le_rfl, scaleM_mul hR le_rfl spanA_lt_spanB.le,
      truncHalf_of_le le_rfl, side_eq_four_rho norm_WI_spanA, sub_self, zero_div, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_sq (truncRho_pos hR).le]
  have hinner : Continuous fun s : ℝ => if spanB ≤ s then scaleR R s else scaleM R s := by
    refine Continuous.if_le (continuous_scaleR hR) (continuous_scaleM hR) continuous_const continuous_id ?_
    intro s h
    have h' : spanB = s := h
    subst h'
    exact hjB
  show Continuous fun s : ℝ => if s ≤ spanA then scaleL R s else if spanB ≤ s then scaleR R s else scaleM R s
  refine Continuous.if_le (continuous_scaleL hR) hinner continuous_id continuous_const ?_
  intro s h
  have h' : s = spanA := h
  subst h'
  have hnot : ¬ spanB ≤ spanA := not_le.2 spanA_lt_spanB
  simp only [hnot, ↓reduceIte]
  exact hjA

/-- **The key identity** `truncScale · √(1 - x²) = truncHalf` along `truncS`. -/
theorem truncScale_mul_sqrt {R : ℝ} (hR : R ≤ 2) {x : ℝ} (hx : |x| ≤ 1) :
    truncScale R (truncS R x) * Real.sqrt (1 - x ^ 2) = truncHalf R (truncS R x) := by
  have hL := truncLen_pos hR
  obtain ⟨h1, h2⟩ := truncS_mem hR hx
  have hprod : (truncS R x - truncLeft R) * (truncRight R - truncS R x) = truncLen R ^ 2 * (1 - x ^ 2) := by
    rw [truncLeft_eq, truncRight_eq]; unfold truncS; ring
  have hm := truncScale_mul hR (s := truncS R x)
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL.le] at hm
  have : truncLen R * (truncScale R (truncS R x) * Real.sqrt (1 - x ^ 2)) = truncLen R * truncHalf R (truncS R x) := by
    rw [← hm]; ring
  exact mul_left_cancel₀ hL.ne' this

theorem truncS_inv {R : ℝ} (hR : R ≤ 2) (s : ℝ) : truncS R ((s - truncMid R) / truncLen R) = s := by
  unfold truncS; rw [div_mul_cancel₀ _ (truncLen_pos hR).ne']; ring

/-- **The truncated disk is the image of the closed unit disk** under `(a, b) ↦ (truncS a, b · truncScale (truncS a))`. -/
theorem mem_truncDisk_iff_scale {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {p : ℝ × ℝ} :
    p ∈ truncDisk R ↔ ∃ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 ∧ truncS R a = p.1 ∧ b * truncScale R (truncS R a) = p.2 := by
  rw [mem_truncDisk_iff hR0 hR]
  have hL := truncLen_pos hR
  constructor
  · rintro ⟨h1, h2, h3⟩
    set a := (p.1 - truncMid R) / truncLen R with ha
    have hsa : truncS R a = p.1 := truncS_inv hR p.1
    have hκ := truncScale_pos hR (truncS R a)
    have ha1 : |a| ≤ 1 := by
      rw [abs_le, ha, le_div_iff₀ hL, div_le_iff₀ hL]
      rw [truncLeft_eq] at h1; rw [truncRight_eq] at h2
      constructor <;> linarith
    have hid := truncScale_mul_sqrt hR ha1
    refine ⟨a, p.2 / truncScale R (truncS R a), ?_, hsa, div_mul_cancel₀ _ hκ.ne'⟩
    have ha2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
    have hsq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
    rw [hsa] at hid
    have hb : |p.2 / truncScale R (truncS R a)| ≤ Real.sqrt (1 - a ^ 2) := by
      rw [abs_div, abs_of_pos hκ, div_le_iff₀ hκ, hsa, mul_comm]
      rw [hsa] at hκ
      linarith
    have := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs, hsq] at this
    linarith
  · rintro ⟨a, b, hab, hsa, hb⟩
    have ha1 : |a| ≤ 1 := by
      rw [← Real.sqrt_one, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
    obtain ⟨h1, h2⟩ := truncS_mem hR ha1
    have hκ := truncScale_pos hR (truncS R a)
    have hid := truncScale_mul_sqrt hR ha1
    refine ⟨hsa ▸ h1, hsa ▸ h2, ?_⟩
    rw [← hb, ← hsa, ← hid, abs_mul, abs_of_pos hκ, mul_comm (truncScale R _)]
    exact mul_le_mul_of_nonneg_right (Real.abs_le_sqrt (by linarith)) hκ.le

/-! ### A uniform clasp-height margin -/

/-- **Compactness.** A continuous height separating the clasp pairs separates them with a uniform margin `g`, on a
slightly larger interval of `r` and under perturbations of both sheet coordinates by at most `ε`. -/
theorem exists_clasp_margin {H : ℝ × ℝ → ℝ} (hH : Continuous H)
    (hsep : ∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), H (r, 0) ≠ H (r + 2 * π, 0)) :
    ∃ ε g : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ 0 < g ∧ ∀ s ∈ Icc (-(1 / 8) - ε) (1 / 8 + ε), ∀ τ τ' : ℝ, |τ| ≤ ε →
      |τ'| ≤ ε → g ≤ |H (s, τ) - H (s + 2 * π, τ')| := by
  set F : ℝ × ℝ × ℝ → ℝ := fun x => |H (x.1, x.2.1) - H (x.1 + 2 * π, x.2.2)| with hF
  have hFc : Continuous F :=
    ((hH.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
      (hH.comp ((continuous_fst.add continuous_const).prodMk (continuous_snd.comp continuous_snd)))).abs
  have hK₀c : IsCompact (Icc (-(1 / 8) : ℝ) (1 / 8) ×ˢ ({(0 : ℝ)} ×ˢ {(0 : ℝ)})) :=
    isCompact_Icc.prod (isCompact_singleton.prod isCompact_singleton)
  have hU : IsOpen {x : ℝ × ℝ × ℝ | 0 < F x} := isOpen_lt continuous_const hFc
  have hK₀U : Icc (-(1 / 8) : ℝ) (1 / 8) ×ˢ ({(0 : ℝ)} ×ˢ {(0 : ℝ)}) ⊆ {x | 0 < F x} := by
    rintro ⟨r, a, b⟩ ⟨hr, ha, hb⟩
    rw [mem_singleton_iff] at ha hb
    subst ha hb
    exact abs_pos.2 (sub_ne_zero.2 (hsep r hr))
  obtain ⟨δ, hδ, hthick⟩ := hK₀c.exists_thickening_subset_open hU hK₀U
  set ε := min (δ / 2) (1 / 8) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεδ : ε ≤ δ / 2 := min_le_left _ _
  have hK₁c : IsCompact (Icc (-(1 / 8) - ε) (1 / 8 + ε) ×ˢ (Icc (-ε) ε ×ˢ Icc (-ε) ε)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK₁ne : (Icc (-(1 / 8) - ε) (1 / 8 + ε) ×ˢ (Icc (-ε) ε ×ˢ Icc (-ε) ε)).Nonempty :=
    ⟨(0, 0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hK₁U : Icc (-(1 / 8) - ε) (1 / 8 + ε) ×ˢ (Icc (-ε) ε ×ˢ Icc (-ε) ε) ⊆ {x | 0 < F x} := by
    rintro ⟨s, a, b⟩ ⟨hs, ha, hb⟩
    apply hthick
    rw [Metric.mem_thickening_iff]
    have hab : dist ((a, b) : ℝ × ℝ) (0, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2])
        (by rw [abs_lt]; constructor <;> linarith [hb.1, hb.2])
    obtain ⟨c, hc, hsc⟩ : ∃ c ∈ Icc (-(1 / 8) : ℝ) (1 / 8), |s - c| ≤ ε := by
      rcases le_total s (-(1 / 8)) with h | h
      · exact ⟨-(1 / 8), ⟨le_rfl, by norm_num⟩, by rw [abs_le]; constructor <;> linarith [hs.1]⟩
      rcases le_total s (1 / 8) with h' | h'
      · exact ⟨s, ⟨h, h'⟩, by rw [sub_self, abs_zero]; exact hε0.le⟩
      · exact ⟨1 / 8, ⟨by norm_num, le_rfl⟩, by rw [abs_le]; constructor <;> linarith [hs.2]⟩
    refine ⟨(c, 0, 0), ⟨hc, rfl, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq]
    exact max_lt (by linarith) hab
  obtain ⟨x₀, hx₀, hmin⟩ := hK₁c.exists_isMinOn hK₁ne hFc.continuousOn
  refine ⟨ε, F x₀, hε0, min_le_right _ _, hK₁U hx₀, fun s hs τ τ' hτ hτ' => ?_⟩
  exact isMinOn_iff.1 hmin (s, τ, τ') ⟨hs, abs_le.1 hτ, abs_le.1 hτ'⟩

/-! ### The angle covering -/

theorem isOpenMap_angleCoe : IsOpenMap (fun r : ℝ => (r : Real.Angle)) := QuotientAddGroup.isOpenMap_coe

/-- The angle covering `ℝ × ℝ × ℂ → Ambient`. -/
def angleCover (q : ℝ × (ℝ × ℂ)) : Ambient := ((q.1 : Real.Angle), q.2)

theorem continuous_angleCover : Continuous angleCover :=
  (Real.Angle.continuous_coe.comp continuous_fst).prodMk continuous_snd

theorem isOpenMap_angleCover : IsOpenMap angleCover :=
  show IsOpenMap (Prod.map (fun r : ℝ => (r : Real.Angle)) id) from isOpenMap_angleCoe.prodMap IsOpenMap.id

/-! ### The shear `(s, y, ζ) ↦ (s, y + H (s, Re ζ), ζ · WI s)` -/

def flatShear (H : ℝ × ℝ → ℝ) (q : ℝ × (ℝ × ℂ)) : ℝ × (ℝ × ℂ) :=
  (q.1, (q.2.1 + H (q.1, q.2.2.re), q.2.2 * WI q.1))

def flatShearInv (H : ℝ × ℝ → ℝ) (q : ℝ × (ℝ × ℂ)) : ℝ × (ℝ × ℂ) :=
  (q.1, (q.2.1 - H (q.1, (q.2.2 / WI q.1).re), q.2.2 / WI q.1))

/-- The shear is a homeomorphism of `ℝ × ℝ × ℂ`. -/
def flatShearHomeo {H : ℝ × ℝ → ℝ} (hH : Continuous H) : ℝ × (ℝ × ℂ) ≃ₜ ℝ × (ℝ × ℂ) where
  toFun := flatShear H
  invFun := flatShearInv H
  left_inv q := by
    obtain ⟨s, y, z⟩ := q
    simp only [flatShear, flatShearInv, mul_div_cancel_right₀ _ (WI_ne_zero s), add_sub_cancel_right]
  right_inv q := by
    obtain ⟨s, y, z⟩ := q
    simp only [flatShear, flatShearInv, div_mul_cancel₀ _ (WI_ne_zero s), sub_add_cancel]
  continuous_toFun := continuous_fst.prodMk (((continuous_fst.comp continuous_snd).add
      (hH.comp (continuous_fst.prodMk (Complex.continuous_re.comp (continuous_snd.comp continuous_snd))))).prodMk
      ((continuous_snd.comp continuous_snd).mul (continuous_WI.comp continuous_fst)))
  continuous_invFun := by
    have hdiv : Continuous fun q : ℝ × (ℝ × ℂ) => q.2.2 / WI q.1 :=
      (continuous_snd.comp continuous_snd).div (continuous_WI.comp continuous_fst) fun q => WI_ne_zero _
    exact continuous_fst.prodMk (((continuous_fst.comp continuous_snd).sub
      (hH.comp (continuous_fst.prodMk (Complex.continuous_re.comp hdiv)))).prodMk hdiv)

/-! ### The thickened planar parametrization -/

/-- In the coordinates `(x₃, (x₂, x₀ + x₁ i))` of `ℝ⁴`: `(truncS x₀, η x₂, x₁ · truncScale (truncS x₀) + i η x₃)`. -/
def flatG (R η : ℝ) (q : ℝ × (ℝ × ℂ)) : ℝ × (ℝ × ℂ) :=
  (truncS R q.2.2.re, (η * q.2.1,
    ((q.2.2.im * truncScale R (truncS R q.2.2.re) : ℝ) : ℂ) + ((η * q.1 : ℝ) : ℂ) * Complex.I))

def flatGInv (R η : ℝ) (q : ℝ × (ℝ × ℂ)) : ℝ × (ℝ × ℂ) :=
  (q.2.2.im / η, (q.2.1 / η,
    (((q.1 - truncMid R) / truncLen R : ℝ) : ℂ) + ((q.2.2.re / truncScale R q.1 : ℝ) : ℂ) * Complex.I))

theorem continuous_truncS (R : ℝ) : Continuous (truncS R) :=
  continuous_const.add (continuous_id.mul continuous_const)

/-- The thickened parametrization is a homeomorphism of `ℝ × ℝ × ℂ`. -/
def flatGHomeo {R η : ℝ} (hR : R ≤ 2) (hη : η ≠ 0) : ℝ × (ℝ × ℂ) ≃ₜ ℝ × (ℝ × ℂ) where
  toFun := flatG R η
  invFun := flatGInv R η
  left_inv q := by
    obtain ⟨a, y, z⟩ := q
    have hκ := (truncScale_pos hR (truncS R z.re)).ne'
    have hL := (truncLen_pos hR).ne'
    have hS : (truncS R z.re - truncMid R) / truncLen R = z.re := by
      unfold truncS; field_simp; ring
    refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_))
    · simp [flatG, flatGInv, hη]
    · simp [flatG, flatGInv, hη]
    · simp only [flatG, flatGInv]
      simp [hS]
    · simp [flatG, flatGInv, hκ]
  right_inv q := by
    obtain ⟨s, y, z⟩ := q
    have hκ := (truncScale_pos hR s).ne'
    refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_))
    · simp [flatG, flatGInv, truncS_inv hR s]
    · simp only [flatG, flatGInv]
      field_simp
    · simp [flatG, flatGInv, truncS_inv hR s, hκ]
    · simp [flatG, flatGInv]
      field_simp
  continuous_toFun := by
    have hre : Continuous fun q : ℝ × (ℝ × ℂ) => q.2.2.re := Complex.continuous_re.comp (continuous_snd.comp continuous_snd)
    have him : Continuous fun q : ℝ × (ℝ × ℂ) => q.2.2.im := Complex.continuous_im.comp (continuous_snd.comp continuous_snd)
    have hS : Continuous fun q : ℝ × (ℝ × ℂ) => truncS R q.2.2.re := (continuous_truncS R).comp hre
    exact hS.prodMk ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk
      ((Complex.continuous_ofReal.comp (him.mul ((continuous_truncScale hR).comp hS))).add
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)).mul continuous_const)))
  continuous_invFun := by
    have hre : Continuous fun q : ℝ × (ℝ × ℂ) => q.2.2.re := Complex.continuous_re.comp (continuous_snd.comp continuous_snd)
    have him : Continuous fun q : ℝ × (ℝ × ℂ) => q.2.2.im := Complex.continuous_im.comp (continuous_snd.comp continuous_snd)
    exact (him.div_const _).prodMk (((continuous_fst.comp continuous_snd).div_const _).prodMk
      ((Complex.continuous_ofReal.comp ((continuous_fst.sub continuous_const).div_const _)).add
        ((Complex.continuous_ofReal.comp (hre.div ((continuous_truncScale hR).comp continuous_fst)
          fun q => (truncScale_pos hR _).ne')).mul continuous_const)))

/-! ### The flat chart -/

/-- **The flat chart** `P ∘ Σ ∘ G ∘ coordHomeo ∘ compress M`. -/
def flatChart (R η M : ℝ) (H : ℝ × ℝ → ℝ) (x : ℝ⁴) : Ambient :=
  angleCover (flatShear H (flatG R η (coordHomeo (compress M x))))

theorem flatShear_flatG_coord (R η : ℝ) (H : ℝ × ℝ → ℝ) (c : ℝ⁴) :
    flatShear H (flatG R η (coordHomeo c)) =
      (truncS R (c 0), (η * c 2 + H (truncS R (c 0), c 1 * truncScale R (truncS R (c 0))),
        (((c 1 * truncScale R (truncS R (c 0)) : ℝ) : ℂ) + ((η * c 3 : ℝ) : ℂ) * Complex.I) *
          WI (truncS R (c 0)))) := by
  simp [flatShear, flatG, coordHomeo_apply]

theorem flatChart_of_plane {R η : ℝ} {H : ℝ × ℝ → ℝ} {y : ℝ⁴} (hy : y ∈ plane) :
    angleCover (flatShear H (flatG R η (coordHomeo y))) =
      heightLift H (truncS R (y 0), y 1 * truncScale R (truncS R (y 0))) := by
  rw [flatShear_flatG_coord, hy.1, hy.2]
  simp [angleCover, heightLift]

theorem compress_image_planeDisk {M : ℝ} (hM : 0 < M) :
    compress M '' (plane ∩ closedBall (0 : ℝ⁴) 1) = plane ∩ closedBall (0 : ℝ⁴) 1 := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxp, hxb⟩, rfl⟩
    exact ⟨(compress_mem_plane_iff hM x).2 hxp,
      mem_closedBall_zero_iff.2 ((norm_compress_le_one_iff hM x).2 (mem_closedBall_zero_iff.1 hxb))⟩
  · rintro ⟨hyp, hyb⟩
    obtain ⟨x, rfl⟩ := exists_compress_eq hM (mem_closedBall_zero_iff.1 hyb)
    exact ⟨x, ⟨(compress_mem_plane_iff hM x).1 hyp,
      mem_closedBall_zero_iff.2 ((norm_compress_le_one_iff hM x).1 (mem_closedBall_zero_iff.1 hyb))⟩, rfl⟩

theorem norm_sq_le_one_of_plane {y : ℝ⁴} (hy : y ∈ plane) : ‖y‖ ≤ 1 ↔ y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
  rw [norm_eq_of_mem_plane hy, Complex.norm_add_mul_I, Real.sqrt_le_left zero_le_one, one_pow]

/-- **The flat chart carries the standard disk onto the lifted truncated disk.** -/
theorem flatChart_image_planeDisk {R η M : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) (hM : 0 < M) (H : ℝ × ℝ → ℝ) :
    flatChart R η M H '' (plane ∩ closedBall (0 : ℝ⁴) 1) = heightLift H '' truncDisk R := by
  have hcomp : flatChart R η M H = (fun y => angleCover (flatShear H (flatG R η (coordHomeo y)))) ∘ compress M :=
    rfl
  rw [hcomp, image_comp, compress_image_planeDisk hM]
  ext p
  constructor
  · rintro ⟨y, ⟨hyp, hyb⟩, rfl⟩
    refine ⟨_, (mem_truncDisk_iff_scale hR0 hR).2 ⟨y 0, y 1, ?_, rfl, rfl⟩, (flatChart_of_plane hyp).symm⟩
    exact (norm_sq_le_one_of_plane hyp).1 (mem_closedBall_zero_iff.1 hyb)
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨a, b, hab, hsa, hb⟩ := (mem_truncDisk_iff_scale hR0 hR).1 hq
    have hcy : coordHomeo (coordHomeo.symm (0, (0, (a : ℂ) + (b : ℂ) * Complex.I))) =
        (0, (0, (a : ℂ) + (b : ℂ) * Complex.I)) := coordHomeo.apply_symm_apply _
    set y : ℝ⁴ := coordHomeo.symm (0, (0, (a : ℂ) + (b : ℂ) * Complex.I)) with hydef
    rw [coordHomeo_apply] at hcy
    have h3 : y 3 = 0 := congrArg Prod.fst hcy
    have h2 : y 2 = 0 := congrArg (fun p => p.2.1) hcy
    have hz : (y 0 : ℂ) + (y 1 : ℂ) * Complex.I = (a : ℂ) + (b : ℂ) * Complex.I := congrArg (fun p => p.2.2) hcy
    have h0 : y 0 = a := by simpa using congrArg Complex.re hz
    have h1 : y 1 = b := by simpa using congrArg Complex.im hz
    have hyp : y ∈ plane := ⟨h2, h3⟩
    refine ⟨y, ⟨hyp, mem_closedBall_zero_iff.2 ((norm_sq_le_one_of_plane hyp).2 (by rw [h0, h1]; exact hab))⟩, ?_⟩
    show angleCover (flatShear H (flatG R η (coordHomeo y))) = heightLift H q
    rw [flatChart_of_plane hyp, h0, h1, hb, hsa]

/-! ### Injectivity of the flat chart -/

theorem truncMid_eq (R : ℝ) : truncMid R = π := by
  unfold truncMid truncLeft truncRight spanA spanB; ring

theorem truncLen_le {R : ℝ} (hR0 : 0 ≤ R) : truncLen R ≤ π + 1 / 8 := by
  have := truncRho_le hR0
  unfold truncLen truncLeft truncRight spanA spanB wtε
  nlinarith

/-- No two points of the thickened disk over angles differing by `2π` have the same image. -/
theorem flat_no_shift {R η ε g K : ℝ} {H : ℝ × ℝ → ℝ} (hR : R ≤ 2) (hη : 0 < η) (hε8 : ε ≤ 1 / 8)
    (hmargin : ∀ s ∈ Icc (-(1 / 8) - ε) (1 / 8 + ε), ∀ τ τ' : ℝ, |τ| ≤ ε → |τ'| ≤ ε →
      g ≤ |H (s, τ) - H (s + 2 * π, τ')|)
    (hKn : K * truncLen R ≤ π + 1 / 8 + ε) (hηK : η * K ≤ ε) (hgK : 2 * (η * K) ≤ g)
    {c c' : ℝ⁴} (hc : ‖c‖ < K) (hc' : ‖c'‖ < K) (hs : truncS R (c' 0) = truncS R (c 0) + 2 * π)
    (h2 : (flatShear H (flatG R η (coordHomeo c))).2 = (flatShear H (flatG R η (coordHomeo c'))).2) : False := by
  have hπ := pi_gt'
  have hL := truncLen_pos hR
  rw [flatShear_flatG_coord, flatShear_flatG_coord, hs] at h2
  set s := truncS R (c 0) with hsdef
  have hc0 := abs_le.1 ((abs_coord_le c 0).trans hc.le)
  have hc0' := abs_le.1 ((abs_coord_le c' 0).trans hc'.le)
  have hs1 : s = π + c 0 * truncLen R := by rw [hsdef]; unfold truncS; rw [truncMid_eq]
  have hs2 : s + 2 * π = π + c' 0 * truncLen R := by rw [← hs]; unfold truncS; rw [truncMid_eq]
  have hlo : -(1 / 8) - ε ≤ s := by nlinarith
  have hhi : s ≤ 1 / 8 + ε := by nlinarith
  have hWs : WI s = liq := WI_of_le (by linarith)
  have hWs' : WI (s + 2 * π) = lq := WI_of_ge (by linarith)
  have hA := congrArg Prod.fst h2
  have hB := congrArg Prod.snd h2
  simp only at hA hB
  rw [hWs, hWs'] at hB
  have hre := congrArg Complex.re hB
  have him := congrArg Complex.im hB
  simp only [liq, lq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
  set τ := c 1 * truncScale R s with hτ
  set τ' := c' 1 * truncScale R (s + 2 * π) with hτ'
  have hc3 := (abs_coord_le c 3).trans_lt hc
  have hc3' := (abs_coord_le c' 3).trans_lt hc'
  have hc2 := (abs_coord_le c 2).trans_lt hc
  have hc2' := (abs_coord_le c' 2).trans_lt hc'
  have hτe : τ = η * c' 3 := by linarith
  have hτe' : τ' = -(η * c 3) := by linarith
  have hτb : |τ| ≤ ε := by
    rw [hτe, abs_mul, abs_of_pos hη]; nlinarith [abs_nonneg (c' 3)]
  have hτb' : |τ'| ≤ ε := by
    rw [hτe', abs_neg, abs_mul, abs_of_pos hη]; nlinarith [abs_nonneg (c 3)]
  have hm := hmargin s ⟨hlo, hhi⟩ τ τ' hτb hτb'
  have hdiff : H (s, τ) - H (s + 2 * π, τ') = η * c' 2 - η * c 2 := by linarith
  rw [hdiff] at hm
  have : |η * c' 2 - η * c 2| < 2 * (η * K) := by
    rw [← mul_sub, abs_mul, abs_of_pos hη]
    have : |c' 2 - c 2| < 2 * K := by
      calc |c' 2 - c 2| ≤ |c' 2| + |c 2| := abs_sub _ _
        _ < 2 * K := by linarith
    nlinarith
  linarith

/-- **The lifted truncated disk is a flat 2-cell**, for every continuous height separating the clasp pairs. -/
theorem isFlatTwoCell_heightLift_truncDisk {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {H : ℝ × ℝ → ℝ}
    (hH : Continuous H) (hsep : ∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), H (r, 0) ≠ H (r + 2 * π, 0)) :
    IsFlatTwoCell (heightLift H '' truncDisk R) := by
  have hπ := pi_gt'
  obtain ⟨ε, g, hε, hε8, hg, hmargin⟩ := exists_clasp_margin hH hsep
  set M : ℝ := 4 / ε with hMdef
  have hM : 0 < M := by positivity
  set η : ℝ := min (ε / 2) (g / 4) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hηg : η ≤ g / 4 := min_le_right _ _
  set K : ℝ := √(1 + 1 / M ^ 2) with hKdef
  have hM2 : 1 / M ^ 2 = ε ^ 2 / 16 := by rw [hMdef]; field_simp; ring
  have hK1 : K ≤ 1 + ε ^ 2 / 16 := by
    rw [hKdef, hM2, Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ε]
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hL := truncLen_pos hR
  have hLle := truncLen_le hR0
  have hsq : ε ^ 2 ≤ ε / 8 := by nlinarith
  have hKn : K * truncLen R ≤ π + 1 / 8 + ε := by
    have h1 : K * truncLen R ≤ (1 + ε ^ 2 / 16) * truncLen R := mul_le_mul_of_nonneg_right hK1 hL.le
    have h2 : ε ^ 2 / 16 * truncLen R ≤ ε ^ 2 / 16 * (π + 1 / 8) :=
      mul_le_mul_of_nonneg_left hLle (by positivity)
    have hp : ε ^ 2 * π ≤ ε ^ 2 * 4 := mul_le_mul_of_nonneg_left pi_lt' (sq_nonneg ε)
    nlinarith
  have hK2 : K ≤ 2 := by nlinarith
  have hηK : η * K ≤ ε := by
    calc η * K ≤ ε / 2 * 2 := mul_le_mul hηε hK2 hK0 (by linarith)
      _ = ε := by ring
  have hgK : 2 * (η * K) ≤ g := by
    have : η * K ≤ g / 4 * 2 := mul_le_mul hηg hK2 hK0 (by linarith)
    linarith
  have hcont : Continuous (flatChart R η M H) :=
    continuous_angleCover.comp ((flatShearHomeo hH).continuous.comp ((flatGHomeo hR hη.ne').continuous.comp
      (coordHomeo.continuous.comp (continuous_compress M))))
  have hopen : IsOpenMap (flatChart R η M H) :=
    isOpenMap_angleCover.comp ((flatShearHomeo hH).isOpenMap.comp ((flatGHomeo hR hη.ne').isOpenMap.comp
      (coordHomeo.isOpenMap.comp (isOpenMap_compress hM))))
  have hinj : Injective (flatChart R η M H) := by
    intro x x' hxx
    have hc : ‖compress M x‖ < K := norm_compress_lt hM x
    have hc' : ‖compress M x'‖ < K := norm_compress_lt hM x'
    have h1 := congrArg Prod.fst hxx
    have h2 := congrArg Prod.snd hxx
    simp only [flatChart, angleCover] at h1 h2
    rw [flatShear_flatG_coord, flatShear_flatG_coord] at h1
    simp only at h1
    have hc0 := abs_le.1 ((abs_coord_le (compress M x) 0).trans hc.le)
    have hc0' := abs_le.1 ((abs_coord_le (compress M x') 0).trans hc'.le)
    have hd1 : truncS R (compress M x 0) - truncS R (compress M x' 0) < 4 * π := by
      unfold truncS; nlinarith
    have hd2 : -(4 * π) < truncS R (compress M x 0) - truncS R (compress M x' 0) := by
      unfold truncS; nlinarith
    rcases coe_eq_cases h1 hd1 hd2 with h | h | h
    · exact (flat_no_shift hR hη hε8 hmargin hKn hηK hgK hc hc' (by linarith) h2).elim
    · have hq : flatShear H (flatG R η (coordHomeo (compress M x))) =
          flatShear H (flatG R η (coordHomeo (compress M x'))) := by
        refine Prod.ext ?_ h2
        rw [flatShear_flatG_coord, flatShear_flatG_coord]
        exact h
      exact injective_compress hM (coordHomeo.injective ((flatGHomeo hR hη.ne').injective
        ((flatShearHomeo hH).injective hq)))
    · exact (flat_no_shift hR hη hε8 hmargin hKn hηK hgK hc' hc (by linarith) h2.symm).elim
  exact ⟨flatChart R η M H, IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen,
    flatChart_image_planeDisk hR0 hR hM H⟩

/-- **The box-height lift of the truncated disk is a flat 2-cell** (`W > 0`). -/
theorem isFlatTwoCell_boxLift {R W : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) (hW : 0 < W) (L : ℝ) :
    IsFlatTwoCell (boxLift W L '' truncDisk R) :=
  isFlatTwoCell_heightLift_truncDisk hR0 hR (continuous_const.add (continuous_boxHeight W))
    fun r hr h => by
      have h' : L + boxHeight W (r, 0) = L + boxHeight W (r + 2 * π, 0) := h
      have := boxHeight_clasp_lt hW hr
      linarith

end Poincare4D.BingShrinking.Whitehead
