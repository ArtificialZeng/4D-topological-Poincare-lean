import WhiteheadSpanningDiskTubeHatch

/-!
# The boundary collar of the original clasp disk as an embedded annulus (CL-WHITEHEAD-TUBE-PREIMAGE)

Freedman 1982, p. 407: `Δ^j_k ∩ (⋃ b)` consists of "a collar `c^j_k` on `∂Δ^j_k`" and closed subdisks; `δ = Δ - int c`.
For the ORIGINAL tube `spanClosedTube R` (`0 < R ≤ 2`, covering root's `0 < R ≤ 1`) this file parametrizes the collar
by the circle of source angles times `[0, 1]`: `collarTau R (u, v) = (u, v·R·collarNormal u)` moves the original core
point `tubeChart (u, 0)` by `v·R` along the inward unit normal `collarNormal u` of the clasp disk (in source
coordinates: `frameInv` of `∓ WI/‖WI‖` on the arcs, `-1` on the hooks), and `collarMap R` is the unique point of the
collar set lying over `tubeChart (collarTau R (u, v))`. Root's typed contract `CollarPatternContract R`
(`whitehead-spanning-disk-build/CollarContract.lean`) is proved as `exists_original_tube_collar_pattern`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology Filter

/-! ### The inward unit normal along the original core -/

theorem WI_ne_zero (θ : ℝ) : WI θ ≠ 0 := by
  intro h
  have := WI_re_add_im θ
  rw [h, Complex.zero_re, Complex.zero_im] at this
  norm_num at this

theorem norm_WI_pos (θ : ℝ) : 0 < ‖WI θ‖ := norm_pos_iff.2 (WI_ne_zero θ)

/-- The unit direction of the core of arc I. -/
def unitWI (θ : ℝ) : ℂ := WI θ / ((‖WI θ‖ : ℝ) : ℂ)

theorem norm_unitWI (θ : ℝ) : ‖unitWI θ‖ = 1 := by
  unfold unitWI
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_WI_pos θ), div_self (norm_WI_pos θ).ne']

theorem continuous_unitWI : Continuous unitWI :=
  continuous_WI.div (Complex.continuous_ofReal.comp continuous_WI.norm)
    fun θ => Complex.ofReal_ne_zero.2 (norm_WI_pos θ).ne'

theorem unitWI_mul (θ : ℝ) : (((‖WI θ‖ : ℝ)) : ℂ) * unitWI θ = WI θ := by
  unfold unitWI
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_WI_pos θ).ne')

theorem unitWI_of_le {θ : ℝ} (h : θ ≤ 3 / 8 - 1 / 128) : unitWI θ = Complex.I := by
  unfold unitWI
  rw [WI_of_le h, liq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  exact mul_div_cancel_left₀ _ (by norm_num)

theorem unitWI_of_ge {θ : ℝ} (h : 3 / 8 + 1 / 128 ≤ θ) : unitWI θ = 1 := by
  unfold unitWI
  rw [WI_of_ge h, lq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  exact div_self (by norm_num)

/-- The inward unit normal of the clasp disk along arc I, in source coordinates. -/
def arcINormal (θ : ℝ) : ℂ := frameInv (AI θ) false (-unitWI θ)

/-- The inward unit normal of the clasp disk along arc III, in source coordinates. -/
def arcIIINormal (θ : ℝ) : ℂ := frameInv (AIII θ) true (unitWI θ)

theorem norm_arcINormal (θ : ℝ) : ‖arcINormal θ‖ = 1 := by
  rw [arcINormal, norm_frameInv, norm_neg, norm_unitWI]

theorem norm_arcIIINormal (θ : ℝ) : ‖arcIIINormal θ‖ = 1 := by
  rw [arcIIINormal, norm_frameInv, norm_unitWI]

theorem continuous_arcINormal : Continuous arcINormal :=
  (continuous_frameInv false).comp (continuous_AI.prodMk continuous_unitWI.neg)

theorem continuous_arcIIINormal : Continuous arcIIINormal :=
  (continuous_frameInv true).comp ((continuous_const.add continuous_AI).prodMk continuous_unitWI)

theorem arcINormal_of_le {θ : ℝ} (h : θ ≤ 3 / 8 - 1 / 128) : arcINormal θ = -1 := by
  rw [arcINormal, AI_of_le (by linarith), unitWI_of_le h]
  have := frameInv_frameMap (π / 2) false (-1)
  rwa [frameMap_pi_div_two_false, mul_neg_one] at this

theorem arcINormal_of_ge {θ : ℝ} (h : 1 ≤ θ) : arcINormal θ = -1 := by
  rw [arcINormal, AI_of_ge h, unitWI_of_ge (by linarith)]
  have := frameInv_frameMap 0 false (-1)
  rwa [frameMap_zero_false] at this

theorem arcIIINormal_of_le {θ : ℝ} (h : θ ≤ 3 / 8 - 1 / 128) : arcIIINormal θ = -1 := by
  rw [arcIIINormal, AIII, AI_of_le (by linarith), unitWI_of_le h]
  have := frameInv_frameMap (π + π / 2) true (-1)
  rwa [frameMap_three_pi_div_two_true, map_neg, map_one, mul_neg_one, neg_neg] at this

theorem arcIIINormal_of_ge {θ : ℝ} (h : 1 ≤ θ) : arcIIINormal θ = -1 := by
  rw [arcIIINormal, AIII, AI_of_ge h, add_zero, unitWI_of_ge (by linarith)]
  have := frameInv_frameMap π true (-1)
  rwa [frameMap_pi_true, map_neg, map_one, neg_neg] at this

/-- Where the two arc formulas are glued: the middle of hook A. -/
def normalMid : ℝ := (sW1 + sW2) / 2

/-- The inward normal as a function of the global source parameter. -/
def normalG (σ : ℝ) : ℂ := if σ ≤ normalMid then arcINormal (ΘI σ) else arcIIINormal (ΘIII σ)

theorem ΘI_normalMid : ΘI normalMid = 3 * π := by unfold ΘI normalMid sW1 sW2; ring
theorem ΘIII_normalMid : ΘIII normalMid = 3 * π := by unfold ΘIII normalMid sW1 sW2; ring

theorem continuous_ΘI : Continuous ΘI := by unfold ΘI; fun_prop
theorem continuous_ΘIII : Continuous ΘIII := by unfold ΘIII; fun_prop

theorem continuous_normalG : Continuous normalG := by
  have hπ := pi_gt'
  refine Continuous.if_le (continuous_arcINormal.comp continuous_ΘI)
    (continuous_arcIIINormal.comp continuous_ΘIII) continuous_id continuous_const ?_
  intro σ h
  have h' : σ = normalMid := h
  show arcINormal (ΘI σ) = arcIIINormal (ΘIII σ)
  rw [h', ΘI_normalMid, ΘIII_normalMid, arcINormal_of_ge (by linarith), arcIIINormal_of_ge (by linarith)]

theorem norm_normalG (σ : ℝ) : ‖normalG σ‖ = 1 := by
  unfold normalG
  split_ifs
  · exact norm_arcINormal _
  · exact norm_arcIIINormal _

theorem normalG_of_arcI {σ : ℝ} (h : σ < sW1) : normalG σ = arcINormal (ΘI σ) := by
  have : σ ≤ normalMid := by unfold normalMid; have := LH_pos; rw [show sW2 = sW1 + LH by unfold sW2 sW1 LH; ring]; linarith
  simp only [normalG, this, ↓reduceIte]

theorem normalG_of_arcIII {σ : ℝ} (h : sW2 < σ) : normalG σ = arcIIINormal (ΘIII σ) := by
  have hs : sW2 = sW1 + LH := by unfold sW2 sW1 LH; ring
  have hL := LH_pos
  have : ¬ σ ≤ normalMid := not_le.2 (by unfold normalMid; rw [hs] at h ⊢; linarith)
  simp only [normalG, this, ↓reduceIte]

theorem normalG_of_hookA {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) : normalG σ = -1 := by
  have hπ := pi_gt'
  unfold normalG
  split_ifs
  · exact arcINormal_of_ge (by unfold ΘI; unfold sW1 at h1; linarith)
  · exact arcIIINormal_of_ge (by unfold ΘIII; unfold sW2 at h2; linarith)

theorem normalG_of_hookB {σ : ℝ} (h1 : sW3 ≤ σ) : normalG σ = -1 := by
  have hπ := pi_gt'
  rw [normalG_of_arcIII (by unfold sW3 at h1; unfold sW2; linarith)]
  exact arcIIINormal_of_le (by unfold ΘIII; unfold sW3 at h1; linarith)

theorem normalG_sW4 : normalG sW4 = -1 := by
  have hπ := pi_gt'
  rw [normalG_of_arcI (by unfold sW4 sW1; linarith)]
  exact arcINormal_of_le (by unfold ΘI sW4; linarith)

theorem normalG_sW4_add : normalG (sW4 + 2 * π) = -1 := by
  have hπ := pi_gt'
  exact normalG_of_hookB (by unfold sW3 sW4; linarith)

/-- **The inward unit normal on the circle of source angles.** -/
def collarNormal : Real.Angle → ℂ := AddCircle.liftIco (2 * π) sW4 normalG

theorem continuous_collarNormal : Continuous collarNormal :=
  AddCircle.liftIco_continuous (by rw [normalG_sW4, normalG_sW4_add]) continuous_normalG.continuousOn

theorem collarNormal_coe {σ : ℝ} (h1 : sW4 < σ) (h2 : σ ≤ sW4 + 2 * π) :
    collarNormal (σ : Real.Angle) = normalG σ := by
  rcases lt_or_eq_of_le h2 with h2 | h2
  · exact AddCircle.liftIco_coe_apply ⟨h1.le, h2⟩
  · subst h2
    have e : ((sW4 + 2 * π : ℝ) : Real.Angle) = (sW4 : Real.Angle) := by
      rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    rw [e, normalG_sW4_add]
    have := AddCircle.liftIco_coe_apply (p := 2 * π) (a := sW4) (f := normalG) (x := sW4)
      ⟨le_rfl, by linarith [Real.two_pi_pos]⟩
    exact this.trans normalG_sW4

theorem collarNormal_eq (u : Real.Angle) : collarNormal u = normalG (sOf u) := by
  conv_lhs => rw [← coe_sOf u]
  exact collarNormal_coe (sOf_mem u).1 (sOf_mem u).2

theorem norm_collarNormal (u : Real.Angle) : ‖collarNormal u‖ = 1 := by
  rw [collarNormal_eq, norm_normalG]

/-! ### The collar parameter `τ` -/

/-- `τ (u, v) = (u, v·R·ν(u))`: depth `v·R` along the inward normal at the source angle `u`. -/
def collarTau (R : ℝ) (p : Real.Angle × Set.Icc (0 : ℝ) 1) : Real.Angle × ℂ :=
  (p.1, (((p.2 : ℝ) * R : ℝ) : ℂ) * collarNormal p.1)

theorem continuous_collarTau (R : ℝ) : Continuous (collarTau R) :=
  continuous_fst.prodMk ((Complex.continuous_ofReal.comp
    ((continuous_subtype_val.comp continuous_snd).mul continuous_const)).mul
    (continuous_collarNormal.comp continuous_fst))

theorem collarTau_fst (R : ℝ) (p : Real.Angle × Set.Icc (0 : ℝ) 1) : (collarTau R p).1 = p.1 := rfl

theorem norm_collarTau {R : ℝ} (hR : 0 ≤ R) (p : Real.Angle × Set.Icc (0 : ℝ) 1) :
    ‖(collarTau R p).2‖ = (p.2 : ℝ) * R := by
  show ‖(((p.2 : ℝ) * R : ℝ) : ℂ) * collarNormal p.1‖ = _
  rw [norm_mul, Complex.norm_real, norm_collarNormal, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg p.2.2.1 hR)]

theorem norm_collarTau_le {R : ℝ} (hR : 0 ≤ R) (p : Real.Angle × Set.Icc (0 : ℝ) 1) :
    ‖(collarTau R p).2‖ ≤ R := by
  rw [norm_collarTau hR]
  calc (p.2 : ℝ) * R ≤ 1 * R := mul_le_mul_of_nonneg_right p.2.2.2 hR
    _ = R := one_mul R

theorem collarTau_of_zero (R : ℝ) {p : Real.Angle × Set.Icc (0 : ℝ) 1} (h : (p.2 : ℝ) = 0) :
    collarTau R p = (p.1, 0) := by
  show (p.1, (((p.2 : ℝ) * R : ℝ) : ℂ) * collarNormal p.1) = (p.1, 0)
  rw [h, zero_mul, Complex.ofReal_zero, zero_mul]

theorem norm_collarTau_of_one {R : ℝ} (hR : 0 ≤ R) {p : Real.Angle × Set.Icc (0 : ℝ) 1} (h : (p.2 : ℝ) = 1) :
    ‖(collarTau R p).2‖ = R := by
  rw [norm_collarTau hR, h, one_mul]

/-! ### Over every collar parameter lies a collar point -/

theorem frameMap_ofReal_mul (α : ℝ) (cj : Bool) (r : ℝ) (z : ℂ) :
    frameMap α cj ((r : ℂ) * z) = (r : ℂ) * frameMap α cj z := by
  unfold frameMap
  cases cj <;> simp [map_mul, Complex.conj_ofReal] <;> ring

theorem frameMap_ofReal_mul_frameInv (α : ℝ) (cj : Bool) (r : ℝ) (w : ℂ) :
    frameMap α cj ((r : ℂ) * frameInv α cj w) = (r : ℂ) * w := by
  rw [frameMap_ofReal_mul, frameMap_frameInv]

theorem norm_WI_ge (θ : ℝ) : 1 / 8 ≤ ‖WI θ‖ := by
  have h := WI_re_add_im θ
  have h2 : 1 / 32 ≤ ‖WI θ‖ ^ 2 := by rw [normSq_eq_re_im]; nlinarith [sq_nonneg ((WI θ).re - (WI θ).im)]
  nlinarith [norm_nonneg (WI θ)]

theorem collar_arcI {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {σ v : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    (ΘI σ, 1 - wtr * R * v / ‖WI (ΘI σ)‖) ∈ collarI R ∧
      spanMap (ΘI σ, 1 - wtr * R * v / ‖WI (ΘI σ)‖) =
        tubeChart ((σ : Real.Angle), ((v * R : ℝ) : ℂ) * arcINormal (ΘI σ)) := by
  have hπ := pi_gt'
  set θ := ΘI σ with hθ
  have hW := norm_WI_pos θ
  have hW8 := norm_WI_ge θ
  have hΘ1 : spanA < θ := by rw [hθ]; unfold ΘI spanA; unfold sW4 at h1; linarith
  have hΘ2 : θ < spanB := by rw [hθ]; unfold ΘI spanB; unfold sW1 at h2; linarith
  have hq0 : 0 ≤ wtr * R * v / ‖WI θ‖ := div_nonneg (mul_nonneg (mul_nonneg wtr_pos.le hR0) hv0) hW.le
  have hq1 : wtr * R * v / ‖WI θ‖ ≤ 1 / 16 := by
    rw [div_le_iff₀ hW]
    have : wtr * R * v ≤ wtr * 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hR wtr_pos.le) hv1 hv0
      (by unfold wtr; norm_num)
    unfold wtr at this ⊢; nlinarith
  have hcap := spanCap_nonneg (1 - wtr * R * v / ‖WI θ‖)
  refine ⟨mem_collarI.2 ⟨mem_spanDomain.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    hΘ1, hΘ2, ?_⟩, ?_⟩
  · show (1 - (1 - wtr * R * v / ‖WI θ‖)) * ‖WI θ‖ ≤ R * wtr
    rw [sub_sub_cancel, div_mul_cancel₀ _ hW.ne']
    nlinarith [mul_le_mul_of_nonneg_left hv1 (mul_nonneg wtr_pos.le hR0)]
  · rw [tubeChart_arcI h1 h2, ← hθ, spanMap_apply]
    show ((θ : Real.Angle), (((1 - wtr * R * v / ‖WI θ‖ : ℝ)) : ℂ) * WI θ) =
      ((θ : Real.Angle), WI θ + (wtr : ℂ) * frameMap (AI θ) false (((v * R : ℝ) : ℂ) * arcINormal θ))
    rw [arcINormal, frameMap_ofReal_mul_frameInv]
    congr 1
    have hWc : (((‖WI θ‖ : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW.ne'
    simp only [unitWI]
    push_cast
    field_simp
    ring

theorem collar_arcIII {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {σ v : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    (ΘIII σ, -1 + wtr * R * v / ‖WI (ΘIII σ)‖) ∈ collarIII R ∧
      spanMap (ΘIII σ, -1 + wtr * R * v / ‖WI (ΘIII σ)‖) =
        tubeChart ((σ : Real.Angle), ((v * R : ℝ) : ℂ) * arcIIINormal (ΘIII σ)) := by
  have hπ := pi_gt'
  set θ := ΘIII σ with hθ
  have hW := norm_WI_pos θ
  have hW8 := norm_WI_ge θ
  have hΘ1 : spanA < θ := by rw [hθ]; unfold ΘIII spanA; unfold sW3 at h2; linarith
  have hΘ2 : θ < spanB := by rw [hθ]; unfold ΘIII spanB; unfold sW2 at h1; linarith
  have hq0 : 0 ≤ wtr * R * v / ‖WI θ‖ := div_nonneg (mul_nonneg (mul_nonneg wtr_pos.le hR0) hv0) hW.le
  have hq1 : wtr * R * v / ‖WI θ‖ ≤ 1 / 16 := by
    rw [div_le_iff₀ hW]
    have : wtr * R * v ≤ wtr * 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hR wtr_pos.le) hv1 hv0
      (by unfold wtr; norm_num)
    unfold wtr at this ⊢; nlinarith
  have hcap := spanCap_nonneg (-1 + wtr * R * v / ‖WI θ‖)
  refine ⟨mem_collarIII.2 ⟨mem_spanDomain.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    hΘ1, hΘ2, ?_⟩, ?_⟩
  · show (1 + (-1 + wtr * R * v / ‖WI θ‖)) * ‖WI θ‖ ≤ R * wtr
    rw [add_neg_cancel_left, div_mul_cancel₀ _ hW.ne']
    nlinarith [mul_le_mul_of_nonneg_left hv1 (mul_nonneg wtr_pos.le hR0)]
  · rw [tubeChart_arcIII h1 h2, ← hθ, spanMap_apply]
    show ((θ : Real.Angle), (((-1 + wtr * R * v / ‖WI θ‖ : ℝ)) : ℂ) * WI θ) =
      ((θ : Real.Angle), WIII θ + (wtr : ℂ) * frameMap (AIII θ) true (((v * R : ℝ) : ℂ) * arcIIINormal θ))
    rw [arcIIINormal, frameMap_ofReal_mul_frameInv, WIII]
    congr 1
    have hWc : (((‖WI θ‖ : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW.ne'
    simp only [unitWI]
    push_cast
    field_simp

theorem collar_hookA {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {σ v : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    (spanB + wtε * (1 / 4 - wtr * R * v) * Real.cos (φA σ), 4 * (1 / 4 - wtr * R * v) * Real.sin (φA σ)) ∈
        collarA R ∧
      spanMap (spanB + wtε * (1 / 4 - wtr * R * v) * Real.cos (φA σ),
          4 * (1 / 4 - wtr * R * v) * Real.sin (φA σ)) =
        tubeChart ((σ : Real.Angle), ((v * R : ℝ) : ℂ) * (-1)) := by
  have hπ := pi_gt'
  obtain ⟨hφ1, hφ2⟩ := φA_mem h1 h2
  set φ := φA σ with hφ
  set ρ := 1 / 4 - wtr * R * v with hρ
  have hρ1 : 1 / 4 - R * wtr ≤ ρ := by
    rw [hρ]; nlinarith [mul_le_mul_of_nonneg_left hv1 (mul_nonneg wtr_pos.le hR0)]
  have hρ2 : ρ ≤ 1 / 4 := by rw [hρ]; nlinarith [mul_nonneg (mul_nonneg wtr_pos.le hR0) hv0]
  have hρ0 : 0 ≤ ρ := by unfold wtr at hρ1; linarith
  have hcos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
  have hsc := Real.cos_sq_add_sin_sq φ
  have hs1 := Real.abs_sin_le_one φ
  have hX : 0 ≤ wtε * ρ * Real.cos φ := mul_nonneg (mul_nonneg wtε_pos.le hρ0) hcos
  have ht : |4 * ρ * Real.sin φ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * ρ)]
    nlinarith [abs_nonneg (Real.sin φ)]
  have hcapE : wtε * ρ * Real.cos φ ≤ spanCap (4 * ρ * Real.sin φ) := by
    unfold spanCap spanD
    have hin : 0 ≤ 1 - (4 * ρ * Real.sin φ) ^ 2 := by nlinarith [abs_le.1 ht]
    have hsq : 4 * ρ * Real.cos φ ≤ Real.sqrt (1 - (4 * ρ * Real.sin φ) ^ 2) := by
      rw [Real.le_sqrt (by positivity) hin]
      have e : (4 * ρ * Real.cos φ) ^ 2 + (4 * ρ * Real.sin φ) ^ 2 = 16 * ρ ^ 2 := by
        linear_combination 16 * ρ ^ 2 * hsc
      nlinarith [mul_le_mul hρ2 hρ2 hρ0 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    unfold wtε; nlinarith
  refine ⟨mem_collarA.2 ⟨mem_spanDomain.2 ⟨ht, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · have := spanCap_nonneg (4 * ρ * Real.sin φ); show spanA - _ ≤ spanB + _; unfold spanA spanB; linarith
  · show spanB + wtε * ρ * Real.cos φ ≤ spanB + spanCap (4 * ρ * Real.sin φ); linarith
  · show spanB ≤ spanB + wtε * ρ * Real.cos φ; linarith
  · show (1 / 4 - R * wtr) ^ 2 ≤ ((spanB + wtε * ρ * Real.cos φ - spanB) / wtε) ^ 2 + (4 * ρ * Real.sin φ / 4) ^ 2
    rw [show ((spanB + wtε * ρ * Real.cos φ - spanB) / wtε) ^ 2 + (4 * ρ * Real.sin φ / 4) ^ 2 = ρ ^ 2 by
      rw [show spanB + wtε * ρ * Real.cos φ - spanB = wtε * (ρ * Real.cos φ) by ring,
        mul_div_cancel_left₀ _ wtε_pos.ne', show 4 * ρ * Real.sin φ / 4 = ρ * Real.sin φ by ring]
      linear_combination ρ ^ 2 * hsc]
    exact pow_le_pow_left₀ (by unfold wtr; linarith) hρ1 2
  · have hWs : WI (spanB + wtε * ρ * Real.cos φ) = lq := WI_of_ge (by unfold spanB; linarith)
    rw [tubeChart_hookA h1 h2, ← hφ, spanMap_apply, hWs]
    refine Prod.ext ?_ ?_
    · show (((spanB + wtε * ρ * Real.cos φ : ℝ)) : Real.Angle) = (θA : Real.Angle) +
        ((wtε * ((1 / 4 + wtr * (((v * R : ℝ) : ℂ) * (-1)).re) * Real.cos φ) : ℝ) : Real.Angle)
      rw [← Real.Angle.coe_add, show spanB + wtε * ρ * Real.cos φ =
          (θA + wtε * ((1 / 4 + wtr * (((v * R : ℝ) : ℂ) * (-1)).re) * Real.cos φ)) + 2 * π by
        rw [hρ]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.one_re,
          Complex.neg_im, Complex.one_im]; unfold spanB θA; ring,
        Real.Angle.coe_add _ (2 * π), Real.Angle.coe_two_pi, add_zero]
    · show (((4 * ρ * Real.sin φ : ℝ)) : ℂ) * lq =
        (((1 / 4 + wtr * (((v * R : ℝ) : ℂ) * (-1)).re) * Real.sin φ : ℝ) : ℂ) +
          ((wtr * (((v * R : ℝ) : ℂ) * (-1)).im : ℝ) : ℂ) * Complex.I
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.one_re, Complex.neg_im, Complex.one_im]
      rw [hρ, lq]
      push_cast
      ring

theorem collar_hookB {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {σ v : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (spanA - wtε * (1 / 4 - wtr * R * v) * Real.cos (φB σ), 4 * (1 / 4 - wtr * R * v) * Real.sin (φB σ)) ∈
        collarB R ∧
      spanMap (spanA - wtε * (1 / 4 - wtr * R * v) * Real.cos (φB σ),
          4 * (1 / 4 - wtr * R * v) * Real.sin (φB σ)) =
        tubeChart ((σ : Real.Angle), ((v * R : ℝ) : ℂ) * (-1)) := by
  have hπ := pi_gt'
  obtain ⟨hφ1, hφ2⟩ := φB_mem h1 h2
  set φ := φB σ with hφ
  set ρ := 1 / 4 - wtr * R * v with hρ
  have hρ1 : 1 / 4 - R * wtr ≤ ρ := by
    rw [hρ]; nlinarith [mul_le_mul_of_nonneg_left hv1 (mul_nonneg wtr_pos.le hR0)]
  have hρ2 : ρ ≤ 1 / 4 := by rw [hρ]; nlinarith [mul_nonneg (mul_nonneg wtr_pos.le hR0) hv0]
  have hρ0 : 0 ≤ ρ := by unfold wtr at hρ1; linarith
  have hcos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
  have hsc := Real.cos_sq_add_sin_sq φ
  have hs1 := Real.abs_sin_le_one φ
  have hX : 0 ≤ wtε * ρ * Real.cos φ := mul_nonneg (mul_nonneg wtε_pos.le hρ0) hcos
  have ht : |4 * ρ * Real.sin φ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * ρ)]
    nlinarith [abs_nonneg (Real.sin φ)]
  have hcapE : wtε * ρ * Real.cos φ ≤ spanCap (4 * ρ * Real.sin φ) := by
    unfold spanCap spanD
    have hin : 0 ≤ 1 - (4 * ρ * Real.sin φ) ^ 2 := by nlinarith [abs_le.1 ht]
    have hsq : 4 * ρ * Real.cos φ ≤ Real.sqrt (1 - (4 * ρ * Real.sin φ) ^ 2) := by
      rw [Real.le_sqrt (by positivity) hin]
      have e : (4 * ρ * Real.cos φ) ^ 2 + (4 * ρ * Real.sin φ) ^ 2 = 16 * ρ ^ 2 := by
        linear_combination 16 * ρ ^ 2 * hsc
      nlinarith [mul_le_mul hρ2 hρ2 hρ0 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    unfold wtε; nlinarith
  refine ⟨mem_collarB.2 ⟨mem_spanDomain.2 ⟨ht, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · show spanA - spanCap (4 * ρ * Real.sin φ) ≤ spanA - wtε * ρ * Real.cos φ; linarith
  · have := spanCap_nonneg (4 * ρ * Real.sin φ); show spanA - _ ≤ spanB + _; unfold spanA spanB; linarith
  · show spanA - wtε * ρ * Real.cos φ ≤ spanA; linarith
  · show (1 / 4 - R * wtr) ^ 2 ≤ ((spanA - (spanA - wtε * ρ * Real.cos φ)) / wtε) ^ 2 + (4 * ρ * Real.sin φ / 4) ^ 2
    rw [show ((spanA - (spanA - wtε * ρ * Real.cos φ)) / wtε) ^ 2 + (4 * ρ * Real.sin φ / 4) ^ 2 = ρ ^ 2 by
      rw [show spanA - (spanA - wtε * ρ * Real.cos φ) = wtε * (ρ * Real.cos φ) by ring,
        mul_div_cancel_left₀ _ wtε_pos.ne', show 4 * ρ * Real.sin φ / 4 = ρ * Real.sin φ by ring]
      linear_combination ρ ^ 2 * hsc]
    exact pow_le_pow_left₀ (by unfold wtr; linarith) hρ1 2
  · have hWs : WI (spanA - wtε * ρ * Real.cos φ) = liq := WI_of_le (by unfold spanA; linarith)
    rw [tubeChart_hookB h1 h2, ← hφ, spanMap_apply, hWs]
    refine Prod.ext ?_ ?_
    · show (((spanA - wtε * ρ * Real.cos φ : ℝ)) : Real.Angle) = (θB : Real.Angle) +
        ((-wtε * ((1 / 4 + wtr * (((v * R : ℝ) : ℂ) * (-1)).re) * Real.cos φ) : ℝ) : Real.Angle)
      rw [← Real.Angle.coe_add]
      congr 1
      rw [hρ]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.one_re,
        Complex.neg_im, Complex.one_im]; unfold spanA θB; ring
    · show (((4 * ρ * Real.sin φ : ℝ)) : ℂ) * liq =
        (((1 / 4 + wtr * (((v * R : ℝ) : ℂ) * (-1)).re) * Real.sin φ : ℝ) : ℂ) * Complex.I -
          ((wtr * (((v * R : ℝ) : ℂ) * (-1)).im : ℝ) : ℂ)
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.one_re, Complex.neg_im, Complex.one_im]
      rw [hρ, liq]
      push_cast
      ring

/-! ### The collar set: closed, compact, injectively mapped -/

/-- The union of the four collars. -/
def collarSet (R : ℝ) : Set (ℝ × ℝ) := collarI R ∪ collarIII R ∪ collarA R ∪ collarB R

theorem collarSet_subset_spanDomain (R : ℝ) : collarSet R ⊆ spanDomain := by
  rintro p (((h | h) | h) | h)
  · exact (mem_collarI.1 h).1
  · exact (mem_collarIII.1 h).1
  · exact (mem_collarA.1 h).1
  · exact (mem_collarB.1 h).1

/-- Over every collar parameter lies a point of the collar set. -/
theorem exists_collar_point {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) (x : Real.Angle × Set.Icc (0 : ℝ) 1) :
    ∃ p ∈ collarSet R, spanMap p = tubeChart (collarTau R x) := by
  obtain ⟨u, v, hv0, hv1⟩ := x
  obtain ⟨σ, hs1, hs2, rfl⟩ : ∃ σ : ℝ, sW4 < σ ∧ σ ≤ sW4 + 2 * π ∧ (σ : Real.Angle) = u :=
    ⟨sOf u, (sOf_mem u).1, (sOf_mem u).2, coe_sOf u⟩
  show ∃ p ∈ collarSet R, spanMap p =
    tubeChart ((σ : Real.Angle), ((v * R : ℝ) : ℂ) * collarNormal (σ : Real.Angle))
  rw [collarNormal_coe hs1 hs2]
  rcases lt_or_ge σ sW1 with h1 | h1
  · rw [normalG_of_arcI h1]
    obtain ⟨hm, he⟩ := collar_arcI hR0 hR hs1 h1 hv0 hv1
    exact ⟨_, Or.inl (Or.inl (Or.inl hm)), he⟩
  · rcases le_or_gt σ sW2 with h2 | h2
    · rw [normalG_of_hookA h1 h2]
      obtain ⟨hm, he⟩ := collar_hookA hR0 hR h1 h2 hv0 hv1
      exact ⟨_, Or.inl (Or.inr hm), he⟩
    · rcases lt_or_ge σ sW3 with h3 | h3
      · rw [normalG_of_arcIII h2]
        obtain ⟨hm, he⟩ := collar_arcIII hR0 hR h2 h3 hv0 hv1
        exact ⟨_, Or.inl (Or.inl (Or.inr hm)), he⟩
      · rw [normalG_of_hookB h3]
        obtain ⟨hm, he⟩ := collar_hookB hR0 hR h3 hs2 hv0 hv1
        exact ⟨_, Or.inr hm, he⟩

theorem norm_WI_spanA : ‖WI spanA‖ = 1 / 4 := by
  rw [WI_of_le (by unfold spanA; norm_num), liq, norm_mul, Complex.norm_real, Complex.norm_I]; norm_num

theorem norm_WI_spanB : ‖WI spanB‖ = 1 / 4 := by
  have hπ := pi_gt'
  rw [WI_of_ge (by unfold spanB; linarith), lq, Complex.norm_real]; norm_num

/-- A clasp point `(r, 0)` in the collar set is at the very tip of the left cap. -/
theorem clasp_mem_collarSet {R : ℝ} (hR : R ≤ 2) {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8))
    (h : (r, (0 : ℝ)) ∈ collarSet R) : r ≤ -(1 / 8) + R / 8192 := by
  have hπ := pi_gt'
  obtain ⟨hr1, hr2⟩ := hr
  have hRw : R * wtr ≤ 1 / 128 := by unfold wtr; linarith
  rcases h with ((h | h) | h) | h
  · exfalso; have := (mem_collarI.1 h).2.2.2; have := norm_WI_ge r; simp only at *; nlinarith
  · exfalso; have := (mem_collarIII.1 h).2.2.2; have := norm_WI_ge r; simp only at *; nlinarith
  · exfalso; have := (mem_collarA.1 h).2.1; simp only at this; unfold spanB at this; linarith
  · obtain ⟨-, ha, hc⟩ := mem_collarB.1 h
    simp only at ha hc
    have hX : 0 ≤ (spanA - r) / wtε := div_nonneg (by linarith) wtε_pos.le
    have h0 : 0 ≤ 1 / 4 - R * wtr := by linarith
    have hle : 1 / 4 - R * wtr ≤ (spanA - r) / wtε := by nlinarith
    rw [le_div_iff₀ wtε_pos] at hle
    unfold spanA wtε wtr at hle
    linarith

/-- A shifted clasp point `(r + 2π, 0)` in the collar set is at the very tip of the right cap. -/
theorem clasp_shift_mem_collarSet {R : ℝ} (hR : R ≤ 2) {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8))
    (h : (r + 2 * π, (0 : ℝ)) ∈ collarSet R) : 1 / 8 - R / 8192 ≤ r := by
  have hπ := pi_gt'
  obtain ⟨hr1, hr2⟩ := hr
  have hRw : R * wtr ≤ 1 / 128 := by unfold wtr; linarith
  rcases h with ((h | h) | h) | h
  · exfalso; have := (mem_collarI.1 h).2.2.2; have := norm_WI_ge (r + 2 * π); simp only at *; nlinarith
  · exfalso; have := (mem_collarIII.1 h).2.2.2; have := norm_WI_ge (r + 2 * π); simp only at *; nlinarith
  · obtain ⟨-, hb, hc⟩ := mem_collarA.1 h
    simp only at hb hc
    have hX : 0 ≤ (r + 2 * π - spanB) / wtε := div_nonneg (by linarith) wtε_pos.le
    have h0 : 0 ≤ 1 / 4 - R * wtr := by linarith
    have hle : 1 / 4 - R * wtr ≤ (r + 2 * π - spanB) / wtε := by nlinarith
    rw [le_div_iff₀ wtε_pos] at hle
    unfold spanB wtε wtr at hle
    linarith
  · exfalso; have := (mem_collarB.1 h).2.1; simp only at this; unfold spanA at this; linarith

theorem injOn_spanMap_collarSet {R : ℝ} (hR : R ≤ 2) : InjOn spanMap (collarSet R) := by
  intro p hp q hq hpq
  rcases (spanMap_eq_iff (collarSet_subset_spanDomain R hp) (collarSet_subset_spanDomain R hq)).1 hpq with
    h | ⟨r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h
  · exfalso
    have h1 := clasp_mem_collarSet hR hr hp
    have h2 := clasp_shift_mem_collarSet hR hr hq
    linarith
  · exfalso
    have h1 := clasp_mem_collarSet hR hr hq
    have h2 := clasp_shift_mem_collarSet hR hr hp
    linarith

theorem isClosed_spanDomain : IsClosed spanDomain := by
  have h1 : IsClosed {p : ℝ × ℝ | |p.2| ≤ 1} := isClosed_le (continuous_abs.comp continuous_snd) continuous_const
  have h2 : IsClosed {p : ℝ × ℝ | spanA - spanCap p.2 ≤ p.1} :=
    isClosed_le (continuous_const.sub (continuous_spanCap.comp continuous_snd)) continuous_fst
  have h3 : IsClosed {p : ℝ × ℝ | p.1 ≤ spanB + spanCap p.2} :=
    isClosed_le continuous_fst (continuous_const.add (continuous_spanCap.comp continuous_snd))
  exact (h1.inter (h2.inter h3))

theorem isClosed_collarSet {R : ℝ} (hR : R ≤ 2) : IsClosed (collarSet R) := by
  have hπ := pi_gt'
  have hRw : R * wtr ≤ 1 / 128 := by unfold wtr; linarith
  have hD := isClosed_spanDomain
  have hWc : Continuous fun p : ℝ × ℝ => ‖WI p.1‖ := (continuous_WI.comp continuous_fst).norm
  -- the closed side collars
  set CI : Set (ℝ × ℝ) := spanDomain ∩ ({p | spanA ≤ p.1} ∩ ({p | p.1 ≤ spanB} ∩
    {p | (1 - p.2) * ‖WI p.1‖ ≤ R * wtr})) with hCI
  set CIII : Set (ℝ × ℝ) := spanDomain ∩ ({p | spanA ≤ p.1} ∩ ({p | p.1 ≤ spanB} ∩
    {p | (1 + p.2) * ‖WI p.1‖ ≤ R * wtr})) with hCIII
  set CA : Set (ℝ × ℝ) := spanDomain ∩ ({p | spanB ≤ p.1} ∩
    {p | (1 / 4 - R * wtr) ^ 2 ≤ ((p.1 - spanB) / wtε) ^ 2 + (p.2 / 4) ^ 2}) with hCA
  set CB : Set (ℝ × ℝ) := spanDomain ∩ ({p | p.1 ≤ spanA} ∩
    {p | (1 / 4 - R * wtr) ^ 2 ≤ ((spanA - p.1) / wtε) ^ 2 + (p.2 / 4) ^ 2}) with hCB
  have cI : IsClosed CI := hD.inter ((isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le ((continuous_const.sub continuous_snd).mul hWc) continuous_const)))
  have cIII : IsClosed CIII := hD.inter ((isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le ((continuous_const.add continuous_snd).mul hWc) continuous_const)))
  have cA : IsClosed CA := hD.inter ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const ((((continuous_fst.sub continuous_const).div_const _).pow 2).add
      ((continuous_snd.div_const _).pow 2))))
  have cB : IsClosed CB := hD.inter ((isClosed_le continuous_fst continuous_const).inter
    (isClosed_le continuous_const ((((continuous_const.sub continuous_fst).div_const _).pow 2).add
      ((continuous_snd.div_const _).pow 2))))
  have heq : collarSet R = CI ∪ CIII ∪ CA ∪ CB := by
    ext p
    constructor
    · rintro (((h | h) | h) | h)
      · obtain ⟨hd, h1, h2, h3⟩ := mem_collarI.1 h
        exact Or.inl (Or.inl (Or.inl ⟨hd, h1.le, h2.le, h3⟩))
      · obtain ⟨hd, h1, h2, h3⟩ := mem_collarIII.1 h
        exact Or.inl (Or.inl (Or.inr ⟨hd, h1.le, h2.le, h3⟩))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro (((⟨hd, h1, h2, h3⟩ | ⟨hd, h1, h2, h3⟩) | h) | h)
      · rcases eq_or_lt_of_le (show spanA ≤ p.1 from h1) with e | e
        · -- the left end: collar B
          refine Or.inr (mem_collarB.2 ⟨hd, e.ge, ?_⟩)
          simp only [Set.mem_ofPred_eq] at h3
          rw [← e, norm_WI_spanA] at h3
          rw [← e, sub_self, zero_div]
          have ht : 1 / 4 - R * wtr ≤ p.2 / 4 := by linarith
          nlinarith
        · rcases eq_or_lt_of_le (show p.1 ≤ spanB from h2) with e' | e'
          · refine Or.inl (Or.inr (mem_collarA.2 ⟨hd, e'.ge, ?_⟩))
            simp only [Set.mem_ofPred_eq] at h3
            rw [e', norm_WI_spanB] at h3
            rw [e', sub_self, zero_div]
            have ht : 1 / 4 - R * wtr ≤ p.2 / 4 := by linarith
            nlinarith
          · exact Or.inl (Or.inl (Or.inl (mem_collarI.2 ⟨hd, e, e', h3⟩)))
      · rcases eq_or_lt_of_le (show spanA ≤ p.1 from h1) with e | e
        · refine Or.inr (mem_collarB.2 ⟨hd, e.ge, ?_⟩)
          simp only [Set.mem_ofPred_eq] at h3
          rw [← e, norm_WI_spanA] at h3
          rw [← e, sub_self, zero_div]
          have ht : 1 / 4 - R * wtr ≤ -(p.2 / 4) := by linarith
          nlinarith
        · rcases eq_or_lt_of_le (show p.1 ≤ spanB from h2) with e' | e'
          · refine Or.inl (Or.inr (mem_collarA.2 ⟨hd, e'.ge, ?_⟩))
            simp only [Set.mem_ofPred_eq] at h3
            rw [e', norm_WI_spanB] at h3
            rw [e', sub_self, zero_div]
            have ht : 1 / 4 - R * wtr ≤ -(p.2 / 4) := by linarith
            nlinarith
          · exact Or.inl (Or.inl (Or.inr (mem_collarIII.2 ⟨hd, e, e', h3⟩)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  rw [heq]
  exact ((cI.union cIII).union cA).union cB

theorem isCompact_collarSet {R : ℝ} (hR : R ≤ 2) : IsCompact (collarSet R) := by
  have hπ := pi_gt'
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 9)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
    (isClosed_collarSet hR) (fun p hp => ?_)
  obtain ⟨h1, h2⟩ := spanDomain_bounds (collarSet_subset_spanDomain R hp)
  obtain ⟨h3, h4⟩ := abs_le.1 (mem_spanDomain.1 (collarSet_subset_spanDomain R hp)).1
  exact ⟨⟨(by linarith : (-1 : ℝ) ≤ p.1), (by linarith [pi_lt'] : p.1 ≤ 9)⟩, ⟨h3, h4⟩⟩

/-! ### The collar map: an embedded annulus -/

/-- The collar point over the collar parameter `x` (unique by `injOn_spanMap_collarSet`). -/
def collarMap (R : ℝ) (x : Real.Angle × Set.Icc (0 : ℝ) 1) : ℝ × ℝ :=
  Function.invFunOn spanMap (collarSet R) (tubeChart (collarTau R x))

theorem collarMap_mem {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) (x : Real.Angle × Set.Icc (0 : ℝ) 1) :
    collarMap R x ∈ collarSet R :=
  Function.invFunOn_mem (exists_collar_point hR0 hR x)

theorem spanMap_collarMap {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) (x : Real.Angle × Set.Icc (0 : ℝ) 1) :
    spanMap (collarMap R x) = tubeChart (collarTau R x) :=
  Function.invFunOn_eq (exists_collar_point hR0 hR x)

theorem collarTau_mem_source {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) (x : Real.Angle × Set.Icc (0 : ℝ) 1) :
    collarTau R x ∈ tubeChart.source :=
  mem_tubeChart_source (by have := norm_collarTau_le hR0 x; unfold wtR; linarith)

theorem continuous_tubeChart_collarTau {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) :
    Continuous fun x => tubeChart (collarTau R x) :=
  tubeChart.continuousOn.comp_continuous (continuous_collarTau R) (collarTau_mem_source hR0 hR)

theorem continuous_collarMap {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) : Continuous (collarMap R) := by
  have : CompactSpace (collarSet R) := isCompact_iff_compactSpace.1 (isCompact_collarSet hR)
  have hinj : Function.Injective ((collarSet R).domRestrict spanMap) := (injOn_spanMap_collarSet hR).injective
  have hemb : Topology.IsClosedEmbedding ((collarSet R).domRestrict spanMap) :=
    (continuous_spanMap.comp continuous_subtype_val).isClosedEmbedding hinj
  let g : Real.Angle × Set.Icc (0 : ℝ) 1 → collarSet R := fun x => ⟨collarMap R x, collarMap_mem hR0 hR x⟩
  have hg : Continuous g := by
    rw [hemb.toIsEmbedding.toIsInducing.continuous_iff]
    show Continuous fun x => spanMap (collarMap R x)
    simp only [spanMap_collarMap hR0 hR]
    exact continuous_tubeChart_collarTau hR0 hR
  exact continuous_subtype_val.comp hg

theorem injective_collarTau {R : ℝ} (hR : 0 < R) : Function.Injective (collarTau R) := by
  intro x y h
  have h1 : x.1 = y.1 := by have := congrArg Prod.fst h; exact this
  have h2 : ‖(collarTau R x).2‖ = ‖(collarTau R y).2‖ := by rw [h]
  rw [norm_collarTau hR.le, norm_collarTau hR.le] at h2
  exact Prod.ext h1 (Subtype.ext (mul_right_cancel₀ hR.ne' h2))

theorem injective_collarMap {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) : Function.Injective (collarMap R) := by
  intro x y h
  have := congrArg spanMap h
  rw [spanMap_collarMap hR.le hR2, spanMap_collarMap hR.le hR2] at this
  exact injective_collarTau hR
    (tubeChart.injOn (collarTau_mem_source hR.le hR2 x) (collarTau_mem_source hR.le hR2 y) this)

/-- **The collar map is an embedding of the annulus.** -/
theorem isEmbedding_collarMap {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) : Topology.IsEmbedding (collarMap R) := by
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  exact ((continuous_collarMap hR.le hR2).isClosedEmbedding (injective_collarMap hR hR2)).toIsEmbedding

theorem spanEdge_subset_collarSet {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) : spanEdge ⊆ collarSet R := by
  intro q hq
  obtain ⟨u, hu⟩ := exists_tubeChart_zero_eq hq
  have hmem : spanMap q ∈ tubeSet R := ⟨(u, 0), ⟨mem_univ _, mem_closedBall_self hR0⟩, hu⟩
  have hqd := (mem_spanEdge.1 hq).1
  rcases (spanMap_mem_tubeSet_iff hR0 hR hqd).1 hmem with h | h | h | h | h | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
  · exact absurd (spanHatchLow_subset_spanInner hR (by rw [spanHatchLow_eq hR0]; exact h)) (mem_spanEdge.1 hq).2
  · exact absurd (spanHatchHigh_subset_spanInner hR (by rw [spanHatchHigh_eq hR0]; exact h)) (mem_spanEdge.1 hq).2

/-- **The outer circle of the annulus is the edge of the capsule** (over the original core). -/
theorem collarMap_image_zero {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) :
    collarMap R '' {p | (p.2 : ℝ) = 0} = spanEdge := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨q', hq', he⟩ := tubeChart_zero_mem_image x.1
    have h1 : spanMap (collarMap R x) = spanMap q' := by
      rw [spanMap_collarMap hR0 hR, collarTau_of_zero R hx, he]
    rw [injOn_spanMap_collarSet hR (collarMap_mem hR0 hR x) (spanEdge_subset_collarSet hR0 hR hq') h1]
    exact hq'
  · intro hq
    obtain ⟨u, hu⟩ := exists_tubeChart_zero_eq hq
    refine ⟨(u, ⟨0, le_rfl, zero_le_one⟩), rfl, ?_⟩
    apply injOn_spanMap_collarSet hR (collarMap_mem hR0 hR _) (spanEdge_subset_collarSet hR0 hR hq)
    rw [spanMap_collarMap hR0 hR, collarTau_of_zero R rfl, hu]

theorem sW1_lt_sW4_add : sW1 < sW4 + 2 * π := by have := pi_gt'; unfold sW1 sW4; linarith

/-- Every point of the collar set lies over some collar parameter. -/
theorem exists_collar_param {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ collarSet R) :
    ∃ x : Real.Angle × Set.Icc (0 : ℝ) 1, tubeChart (collarTau R x) = spanMap p := by
  have hπ := pi_gt'
  have hRw : 0 < R * wtr := mul_pos hR wtr_pos
  have hw0 : wtr ≠ 0 := wtr_pos.ne'
  have hR0 : R ≠ 0 := hR.ne'
  obtain ⟨s, t⟩ := p
  rcases hp with ((h | h) | h) | h
  · obtain ⟨hd, ha, hb, hc⟩ := mem_collarI.1 h
    simp only at ha hb hc
    have ht1 : t ≤ 1 := (abs_le.1 (mem_spanDomain.1 hd).1).2
    have h1 : sW4 < (s + 3 * π - 3 / 4) / 4 := by unfold sW4; unfold spanA at ha; linarith
    have h2 : (s + 3 * π - 3 / 4) / 4 < sW1 := by unfold sW1; unfold spanB at hb; linarith
    have hΘ : ΘI ((s + 3 * π - 3 / 4) / 4) = s := by unfold ΘI; ring
    have hW := norm_WI_pos s
    have hW0 : ‖WI s‖ ≠ 0 := hW.ne'
    have hv0 : 0 ≤ (1 - t) * ‖WI s‖ / (R * wtr) := div_nonneg (mul_nonneg (by linarith) hW.le) hRw.le
    have hv1 : (1 - t) * ‖WI s‖ / (R * wtr) ≤ 1 := by rw [div_le_one hRw]; exact hc
    refine ⟨((((s + 3 * π - 3 / 4) / 4 : ℝ) : Real.Angle), ⟨(1 - t) * ‖WI s‖ / (R * wtr), hv0, hv1⟩), ?_⟩
    obtain ⟨-, he⟩ := collar_arcI hR.le hR2 h1 h2 hv0 hv1
    show tubeChart ((((s + 3 * π - 3 / 4) / 4 : ℝ) : Real.Angle),
      ((((1 - t) * ‖WI s‖ / (R * wtr)) * R : ℝ) : ℂ) * collarNormal (((s + 3 * π - 3 / 4) / 4 : ℝ) : Real.Angle)) =
        spanMap (s, t)
    rw [collarNormal_coe h1 (h2.le.trans sW1_lt_sW4_add.le), normalG_of_arcI h2, ← he, hΘ]
    congr 2
    field_simp
    ring
  · obtain ⟨hd, ha, hb, hc⟩ := mem_collarIII.1 h
    simp only at ha hb hc
    have ht1 : -1 ≤ t := (abs_le.1 (mem_spanDomain.1 hd).1).1
    have h1 : sW2 < (9 * π - 3 / 4 - s) / 4 := by unfold sW2; unfold spanB at hb; linarith
    have h2 : (9 * π - 3 / 4 - s) / 4 < sW3 := by unfold sW3; unfold spanA at ha; linarith
    have hΘ : ΘIII ((9 * π - 3 / 4 - s) / 4) = s := by unfold ΘIII; ring
    have hW := norm_WI_pos s
    have hW0 : ‖WI s‖ ≠ 0 := hW.ne'
    have hv0 : 0 ≤ (1 + t) * ‖WI s‖ / (R * wtr) := div_nonneg (mul_nonneg (by linarith) hW.le) hRw.le
    have hv1 : (1 + t) * ‖WI s‖ / (R * wtr) ≤ 1 := by rw [div_le_one hRw]; exact hc
    refine ⟨((((9 * π - 3 / 4 - s) / 4 : ℝ) : Real.Angle), ⟨(1 + t) * ‖WI s‖ / (R * wtr), hv0, hv1⟩), ?_⟩
    obtain ⟨-, he⟩ := collar_arcIII hR.le hR2 h1 h2 hv0 hv1
    have h3 : (9 * π - 3 / 4 - s) / 4 ≤ sW4 + 2 * π := by unfold sW3 at h2; unfold sW4; linarith
    have h0 : sW4 < (9 * π - 3 / 4 - s) / 4 := by unfold sW2 at h1; unfold sW4; linarith
    show tubeChart ((((9 * π - 3 / 4 - s) / 4 : ℝ) : Real.Angle),
      ((((1 + t) * ‖WI s‖ / (R * wtr)) * R : ℝ) : ℂ) * collarNormal (((9 * π - 3 / 4 - s) / 4 : ℝ) : Real.Angle)) =
        spanMap (s, t)
    rw [collarNormal_coe h0 h3, normalG_of_arcIII h1, ← he, hΘ]
    congr 2
    field_simp
    ring
  · obtain ⟨hd, hb, hc⟩ := mem_collarA.1 h
    simp only at hb hc
    obtain ⟨ht, -, hu⟩ := mem_spanDomain.1 hd
    simp only at ht hu
    have hρ₀ : 0 < 1 / 4 - R * wtr := by unfold wtr; linarith
    have hX0 : 0 ≤ (s - spanB) / wtε := div_nonneg (sub_nonneg.2 hb) wtε_pos.le
    obtain ⟨ρ, φ, hρ, hρsq, hφ1, hφ2, hX, hY⟩ := exists_hook_polar hX0 hρ₀ hc
    have hXc : wtε * ((s - spanB) / wtε) ≤ spanCap t := by
      rw [mul_div_cancel₀ _ wtε_pos.ne']; linarith
    have hρle : ρ ≤ 1 / 4 := by
      have := cap_radius_le ht hX0 hXc
      nlinarith
    obtain ⟨h1, h2, hφA⟩ := hookA_param hφ1 hφ2
    have hv0 : 0 ≤ (1 / 4 - ρ) / (R * wtr) := div_nonneg (by linarith) hRw.le
    have hv1 : (1 / 4 - ρ) / (R * wtr) ≤ 1 := by rw [div_le_one hRw]; linarith
    refine ⟨(((cA - φ / κH : ℝ) : Real.Angle), ⟨(1 / 4 - ρ) / (R * wtr), hv0, hv1⟩), ?_⟩
    obtain ⟨-, he⟩ := collar_hookA hR.le hR2 h1 h2 hv0 hv1
    have hρ' : 1 / 4 - wtr * R * ((1 / 4 - ρ) / (R * wtr)) = ρ := by field_simp; ring
    have h0 : sW4 < cA - φ / κH := by have := LH_pos; unfold sW1 at h1; unfold sW4; linarith
    have h3 : cA - φ / κH ≤ sW4 + 2 * π := h2.trans (by have := LH_pos; rw [sW2_eq]; unfold cA; unfold sW1 sW4 LH; linarith)
    show tubeChart (((cA - φ / κH : ℝ) : Real.Angle),
      ((((1 / 4 - ρ) / (R * wtr)) * R : ℝ) : ℂ) * collarNormal ((cA - φ / κH : ℝ) : Real.Angle)) = spanMap (s, t)
    rw [collarNormal_coe h0 h3, normalG_of_hookA h1 h2, ← he, hφA, hρ']
    congr 2
    · rw [mul_assoc, hX, mul_div_cancel₀ _ wtε_pos.ne']; ring
    · rw [mul_assoc, hY]; ring
  · obtain ⟨hd, ha, hc⟩ := mem_collarB.1 h
    simp only at ha hc
    obtain ⟨ht, hl, -⟩ := mem_spanDomain.1 hd
    simp only at ht hl
    have hρ₀ : 0 < 1 / 4 - R * wtr := by unfold wtr; linarith
    have hX0 : 0 ≤ (spanA - s) / wtε := div_nonneg (sub_nonneg.2 ha) wtε_pos.le
    obtain ⟨ρ, φ, hρ, hρsq, hφ1, hφ2, hX, hY⟩ := exists_hook_polar hX0 hρ₀ hc
    have hXc : wtε * ((spanA - s) / wtε) ≤ spanCap t := by
      rw [mul_div_cancel₀ _ wtε_pos.ne']; linarith
    have hρle : ρ ≤ 1 / 4 := by
      have := cap_radius_le ht hX0 hXc
      nlinarith
    obtain ⟨h1, h2, hφB⟩ := hookB_param hφ1 hφ2
    have hv0 : 0 ≤ (1 / 4 - ρ) / (R * wtr) := div_nonneg (by linarith) hRw.le
    have hv1 : (1 / 4 - ρ) / (R * wtr) ≤ 1 := by rw [div_le_one hRw]; linarith
    refine ⟨(((cB + φ / κH : ℝ) : Real.Angle), ⟨(1 / 4 - ρ) / (R * wtr), hv0, hv1⟩), ?_⟩
    obtain ⟨-, he⟩ := collar_hookB hR.le hR2 h1 h2 hv0 hv1
    have hρ' : 1 / 4 - wtr * R * ((1 / 4 - ρ) / (R * wtr)) = ρ := by field_simp; ring
    have h0 : sW4 < cB + φ / κH := by unfold sW3 at h1; unfold sW4; linarith
    show tubeChart (((cB + φ / κH : ℝ) : Real.Angle),
      ((((1 / 4 - ρ) / (R * wtr)) * R : ℝ) : ℂ) * collarNormal ((cB + φ / κH : ℝ) : Real.Angle)) = spanMap (s, t)
    rw [collarNormal_coe h0 h2, normalG_of_hookB h1, ← he, hφB, hρ']
    congr 2
    · rw [mul_assoc, hX, mul_div_cancel₀ _ wtε_pos.ne']; ring
    · rw [mul_assoc, hY]; ring

/-- **The annulus is exactly the collar set.** -/
theorem range_collarMap {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) : Set.range (collarMap R) = collarSet R := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact collarMap_mem hR.le hR2 x
  · intro p hp
    obtain ⟨x, hx⟩ := exists_collar_param hR hR2 hp
    refine ⟨x, injOn_spanMap_collarSet hR2 (collarMap_mem hR.le hR2 x) hp ?_⟩
    rw [spanMap_collarMap hR.le hR2, hx]

theorem disjoint_collarSet_spanHatchLow {R : ℝ} (hR : R ≤ 2) : Disjoint (collarSet R) (spanHatchLow R) := by
  rw [Set.disjoint_right]
  intro p hp hc
  obtain ⟨h1, h2, h3, h4⟩ := spanHatchLow_not_mem_collars hR hp
  rcases hc with ((h | h) | h) | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h

theorem disjoint_collarSet_spanHatchHigh {R : ℝ} (hR : R ≤ 2) : Disjoint (collarSet R) (spanHatchHigh R) := by
  rw [Set.disjoint_right]
  intro p hp hc
  obtain ⟨h1, h2, h3, h4⟩ := spanHatchHigh_not_mem_collars hR hp
  rcases hc with ((h | h) | h) | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h

/-- **CL-WHITEHEAD-TUBE-PREIMAGE, completed milestone** (root's typed contract `CollarPatternContract R`, for every
`0 < R ≤ 2`): the preimage of the original tube in the capsule is an embedded annulus over the original core, with
inner circle at source normal radius `R`, plus the two hatched disks; all three pieces are disjoint. -/
theorem exists_original_tube_collar_pattern (R : ℝ) (hR : 0 < R) (hR2 : R ≤ 2) :
    ∃ (c : Real.Angle × Set.Icc (0 : ℝ) 1 → ℝ × ℝ) (τ : Real.Angle × Set.Icc (0 : ℝ) 1 → Real.Angle × ℂ),
      Topology.IsEmbedding c ∧ Continuous τ ∧
      Set.range c ⊆ spanDomain ∧
      c '' {p | (p.2 : ℝ) = 0} = spanEdge ∧
      (∀ p, spanMap (c p) = tubeChart (τ p)) ∧
      (∀ p, (τ p).1 = p.1) ∧
      (∀ p, ‖(τ p).2‖ ≤ R) ∧
      (∀ p, (p.2 : ℝ) = 0 → τ p = (p.1, 0)) ∧
      (∀ p, (p.2 : ℝ) = 1 → ‖(τ p).2‖ = R) ∧
      (spanDomain ∩ spanMap ⁻¹' spanClosedTube R = Set.range c ∪ spanHatchLow R ∪ spanHatchHigh R) ∧
      Disjoint (Set.range c) (spanHatchLow R) ∧
      Disjoint (Set.range c) (spanHatchHigh R) ∧
      Disjoint (spanHatchLow R) (spanHatchHigh R) := by
  have hcs : spanDomain ∩ (collarI R ∪ collarIII R ∪ collarA R ∪ collarB R) = collarSet R :=
    inter_eq_right.2 (collarSet_subset_spanDomain R)
  refine ⟨collarMap R, collarTau R, isEmbedding_collarMap hR hR2, continuous_collarTau R, ?_,
    collarMap_image_zero hR.le hR2, spanMap_collarMap hR.le hR2, collarTau_fst R, norm_collarTau_le hR.le,
    fun p hp => collarTau_of_zero R hp, fun p hp => norm_collarTau_of_one hR.le hp, ?_, ?_, ?_,
    disjoint_spanHatchLow_spanHatchHigh hR2⟩
  · rw [range_collarMap hR hR2]; exact collarSet_subset_spanDomain R
  · rw [spanDomain_inter_preimage_spanClosedTube hR.le hR2, range_collarMap hR hR2, hcs]
  · rw [range_collarMap hR hR2]; exact disjoint_collarSet_spanHatchLow hR2
  · rw [range_collarMap hR hR2]; exact disjoint_collarSet_spanHatchHigh hR2

end Poincare4D.BingShrinking.Whitehead
