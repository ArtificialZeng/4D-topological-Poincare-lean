import ActualBoundaryPsiTorusChartFloor

/-!
# E2.5e: the band chart, and its matching with the hole collars of the floor page

Same task (CL-ACTUAL-BOUNDARY-PSI), route `E2-TORUS-ROUTE.md`, step 2.

The floor band is the window part of tube A, in tube-chart parameters `(σ, ζ)` with `sI ≤ σ ≤ sIII`
(`sI = sigI θF`, `sIII = sigIII θF`) and `‖ζ‖ = 2`. Its chart is `(σ, ζ) ↦ (bandX σ, angCls (conj^c ζ))`:
* `bandX` is affine from `1/4` (hole I) to `3/4` (hole III), so the cap meridian `σ = cA` goes to `X = 1/2`;
* the rims `ζ = ±2` (the plane trace `Im q = 0`) go to `Y = 0` and `Y = 1/2`.

* `angCls_neg`, `angCls_conj`, `angCls_real_mul`: the angle class of `-v`, `v̄` and `r v`.
* `continuousOn_bandChart`, `injOn_bandChart`, `image_bandChart` (image `π '' {1/4 ≤ X ≤ 3/4}`).
* `floorChart_ring`, `floorChart_collarI`, `floorChart_collarIII`: on the ring and on both hole collars the floor
  chart IS the explicit chart (inversion; polar coordinates about a hole onto a vertical strip).
* **`floorChart_holeI`, `floorChart_holeIII`**: on both hole circles the floor chart and the band chart agree, where
  the hole points are the floor-level tube points `1 + (1/64) C ζ` and `-1 - (1/64) C ζ̄`.
* `seam_page_band`: the page and band images meet only in the images of the two hole circles.

Not claimed: the glued chart of the floor surface in window coordinates, `Z`, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TorusCore

open Complex Set Metric Topology Filter

/-! ### Angle classes -/

theorem angCls_eq (u : ℂ) : angCls u = ((-(Complex.arg u) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  unfold angCls
  change -(((Complex.arg u * ((2 * Real.pi)⁻¹ * 1) : ℝ)) : AddCircle (1 : ℝ)) = _
  rw [← AddCircle.coe_neg]
  congr 1
  field_simp

theorem coe_div_two_pi_of_angle {x y c : ℝ} (h : (x : Real.Angle) = (y : Real.Angle) + (c : Real.Angle)) :
    ((-x / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
      ((-y / (2 * Real.pi) - c / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  rw [coe_eq_coe_iff_int]
  refine ⟨-k, ?_⟩
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  field_simp
  linarith [hk]

theorem angCls_neg {v : ℂ} (hv : v ≠ 0) :
    angCls (-v) = angCls v + ((-(1 / 2) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [angCls_eq, angCls_eq, coe_div_two_pi_of_angle (Complex.arg_neg_coe_angle hv), ← AddCircle.coe_add]
  congr 1
  field_simp
  ring

theorem angCls_conj (v : ℂ) : angCls ((starRingEnd ℂ) v) = -angCls v := by
  rw [angCls_eq, angCls_eq, ← AddCircle.coe_neg]
  have h : (Complex.arg ((starRingEnd ℂ) v) : Real.Angle) =
      ((-Complex.arg v : ℝ) : Real.Angle) + ((0 : ℝ) : Real.Angle) := by
    rw [Complex.arg_conj_coe_angle, Real.Angle.coe_zero, add_zero, Real.Angle.coe_neg]
  rw [coe_div_two_pi_of_angle h]
  congr 1
  ring

theorem angCls_real_mul {r : ℝ} (hr : 0 < r) (v : ℂ) : angCls ((r : ℂ) * v) = angCls v := by
  rw [angCls_eq, angCls_eq, Complex.arg_real_mul v hr]

theorem arg_eq_of_angCls_eq {u u' : ℂ} (h : angCls u = angCls u') : Complex.arg u = Complex.arg u' := by
  rw [angCls_eq, angCls_eq, coe_eq_coe_iff_int] at h
  obtain ⟨k, hk⟩ := h
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have e : Complex.arg u' - Complex.arg u = k * (2 * Real.pi) := by
    field_simp at hk; linarith
  have h1 := Complex.neg_pi_lt_arg u
  have h2 := Complex.arg_le_pi u
  have h3 := Complex.neg_pi_lt_arg u'
  have h4 := Complex.arg_le_pi u'
  have hk0 : k = 0 := by
    apply int_eq_zero_of_abs_lt
    rw [abs_lt]
    constructor
    · by_contra hc
      have := not_lt.mp hc
      nlinarith
    · by_contra hc
      have := not_lt.mp hc
      nlinarith
  rw [hk0] at e
  push_cast at e
  linarith

theorem eq_of_angCls_eq {u u' : ℂ} (hn : ‖u‖ = ‖u'‖) (h : angCls u = angCls u') : u = u' := by
  have ha := arg_eq_of_angCls_eq h
  rw [← Complex.norm_mul_exp_arg_mul_I u, ← Complex.norm_mul_exp_arg_mul_I u', hn, ha]

/-! ### The target conjugation -/

/-- The target conjugation `conj^c` (`c = xor s true`). -/
def bconj (c : Bool) (w : ℂ) : ℂ := if c then (starRingEnd ℂ) w else w

theorem norm_bconj (c : Bool) (w : ℂ) : ‖bconj c w‖ = ‖w‖ := by unfold bconj; split_ifs <;> simp

theorem bconj_bconj (c : Bool) (w : ℂ) : bconj c (bconj c w) = w := by unfold bconj; split_ifs <;> simp

theorem bconj_conj (c : Bool) (w : ℂ) : bconj c ((starRingEnd ℂ) w) = (starRingEnd ℂ) (bconj c w) := by
  unfold bconj; split_ifs <;> simp

theorem bconj_real_mul (c : Bool) (r : ℝ) (w : ℂ) : bconj c ((r : ℂ) * w) = (r : ℂ) * bconj c w := by
  unfold bconj; split_ifs <;> simp [map_mul, Complex.conj_ofReal]

theorem continuous_bconj (c : Bool) : Continuous (bconj c) := by
  unfold bconj; split_ifs
  · exact Complex.continuous_conj
  · exact continuous_id

theorem bconj_ne_zero {c : Bool} {w : ℂ} (hw : w ≠ 0) : bconj c w ≠ 0 := by
  intro h; apply hw; rw [← norm_eq_zero, ← norm_bconj c w, h, norm_zero]

/-! ### The band chart -/

/-- The floor-level chart parameter of arc I, `sigI θF`. -/
def sI : ℝ := (5 * Real.pi - 1) / 4

/-- The floor-level chart parameter of arc III, `sigIII θF`. -/
def sIII : ℝ := (7 * Real.pi - 1 / 2) / 4

theorem sIII_sub_sI : sIII - sI = (4 * Real.pi + 1) / 8 := by unfold sI sIII; ring

theorem sI_lt_sIII : sI < sIII := by
  have := sIII_sub_sI; have := Real.pi_pos; linarith [show 0 < (4 * Real.pi + 1) / 8 by positivity]

/-- The band abscissa, affine from `1/4` to `3/4`. -/
def bandX (σ : ℝ) : ℝ := 1 / 4 + (σ - sI) / (sIII - sI) * (1 / 2)

/-- Its inverse. -/
def bandXinv (X : ℝ) : ℝ := sI + (X - 1 / 4) * 2 * (sIII - sI)

theorem bandX_bandXinv (X : ℝ) : bandX (bandXinv X) = X := by
  have h := sI_lt_sIII
  unfold bandX bandXinv; field_simp; ring

theorem bandX_sI : bandX sI = 1 / 4 := by unfold bandX; simp

theorem bandX_sIII : bandX sIII = 3 / 4 := by
  have h := sI_lt_sIII
  unfold bandX; field_simp; ring

theorem bandX_injective : Function.Injective bandX := by
  intro a b h
  have hpos := sub_pos.mpr sI_lt_sIII
  unfold bandX at h
  field_simp at h
  linarith

/-- The band parameters. -/
def Bpar : Set (ℝ × ℂ) := {p | sI ≤ p.1 ∧ p.1 ≤ sIII ∧ ‖p.2‖ = 2}

/-- The band strip of the torus, lifted. -/
def Lband : Set ℂ := {w | 1 / 4 ≤ w.re ∧ w.re ≤ 3 / 4}

/-- **The band chart.** -/
def bandChart (c : Bool) (p : ℝ × ℂ) : Tor := (((bandX p.1 : ℝ) : AddCircle (1 : ℝ)), angCls (bconj c p.2))

theorem π_apply (z : ℂ) : π z = (((z.re : ℝ) : AddCircle (1 : ℝ)), ((z.im : ℝ) : AddCircle (1 : ℝ))) := rfl

theorem bandChart_eq_π (c : Bool) (p : ℝ × ℂ) :
    bandChart c p = π (((bandX p.1 : ℝ) : ℂ) + ((-(Complex.arg (bconj c p.2)) / (2 * Real.pi) : ℝ) : ℂ) * I) := by
  have hre : (((bandX p.1 : ℝ) : ℂ) + ((-(Complex.arg (bconj c p.2)) / (2 * Real.pi) : ℝ) : ℂ) * I).re =
      bandX p.1 := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have him : (((bandX p.1 : ℝ) : ℂ) + ((-(Complex.arg (bconj c p.2)) / (2 * Real.pi) : ℝ) : ℂ) * I).im =
      -(Complex.arg (bconj c p.2)) / (2 * Real.pi) := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  rw [bandChart, angCls_eq, π_apply, hre, him]

theorem continuousOn_bandChart (c : Bool) : ContinuousOn (bandChart c) Bpar := by
  intro p hp
  have h2 : p.2 ≠ 0 := by intro h; have := hp.2.2; rw [h, norm_zero] at this; norm_num at this
  have hX : Continuous (fun p : ℝ × ℂ => ((bandX p.1 : ℝ) : AddCircle (1 : ℝ))) := by
    unfold bandX; fun_prop
  have hA : ContinuousAt (fun p : ℝ × ℂ => angCls (bconj c p.2)) p :=
    ((continuousAt_angCls (bconj_ne_zero h2)).comp (continuous_bconj c).continuousAt).comp
      continuous_snd.continuousAt
  exact (hX.continuousAt.prodMk hA).continuousWithinAt

theorem injOn_bandChart (c : Bool) : InjOn (bandChart c) Bpar := by
  rintro ⟨σ, ζ⟩ ⟨h1, h2, h3⟩ ⟨σ', ζ'⟩ ⟨h1', h2', h3'⟩ h
  simp only [bandChart, Prod.mk.injEq] at h
  obtain ⟨hX, hY⟩ := h
  rw [coe_eq_coe_iff_int] at hX
  obtain ⟨k, hk⟩ := hX
  have hpos := sub_pos.mpr sI_lt_sIII
  have hb : ∀ t, sI ≤ t → t ≤ sIII → 1 / 4 ≤ bandX t ∧ bandX t ≤ 3 / 4 := by
    intro t ht1 ht2
    unfold bandX
    constructor
    · have : 0 ≤ (t - sI) / (sIII - sI) := div_nonneg (by linarith) hpos.le
      linarith
    · have : (t - sI) / (sIII - sI) ≤ 1 := by rw [div_le_one hpos]; linarith
      linarith
  obtain ⟨b1, b2⟩ := hb σ h1 h2
  obtain ⟨b1', b2'⟩ := hb σ' h1' h2'
  have hk0 : k = 0 := by
    apply int_eq_zero_of_abs_lt; rw [abs_lt]; constructor <;> linarith
  rw [hk0] at hk
  push_cast at hk
  have hσ : σ = σ' := bandX_injective (by linarith)
  have hζ : bconj c ζ = bconj c ζ' := eq_of_angCls_eq (by rw [norm_bconj, norm_bconj, h3, h3']) hY
  have := congrArg (bconj c) hζ
  rw [bconj_bconj, bconj_bconj] at this
  simp only [Prod.mk.injEq]
  exact ⟨hσ, this⟩

theorem image_bandChart (c : Bool) : bandChart c '' Bpar = π '' Lband := by
  have hpos := sub_pos.mpr sI_lt_sIII
  ext t
  constructor
  · rintro ⟨⟨σ, ζ⟩, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨_, ?_, (bandChart_eq_π c (σ, ζ)).symm⟩
    simp only [Lband, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]
    unfold bandX
    constructor
    · have : 0 ≤ (σ - sI) / (sIII - sI) := div_nonneg (by linarith) hpos.le
      linarith
    · have : (σ - sI) / (sIII - sI) ≤ 1 := by rw [div_le_one hpos]; linarith
      linarith
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨(bandXinv z.re, bconj c (((2 : ℝ) : ℂ) * Complex.exp (((-(2 * Real.pi * z.im)) : ℝ) * I))), ⟨?_, ?_, ?_⟩, ?_⟩
    · unfold bandXinv; nlinarith
    · unfold bandXinv; nlinarith
    · rw [norm_bconj, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]; norm_num
    · simp only [bandChart, bandX_bandXinv, bconj_bconj, angCls_exp _ (by norm_num : (0 : ℝ) < 2), π_apply]
      congr 1
      congr 1
      field_simp

/-! ### The floor chart on the ring and on the hole collars -/

theorem refl_ff (z : ℂ) : refl false false z = z := by
  apply Complex.ext <;> simp [refl_re, refl_im, sgn]

theorem refl_ft (z : ℂ) : refl false true z = (starRingEnd ℂ) z := by
  apply Complex.ext <;> simp [refl_re, refl_im, sgn]

theorem refl_tf (z : ℂ) : refl true false z = -(starRingEnd ℂ) z := by
  apply Complex.ext <;> simp [refl_re, refl_im, sgn]

theorem refl_tt (z : ℂ) : refl true true z = -z := by
  apply Complex.ext <;> simp [refl_re, refl_im, sgn]

theorem mem_floorPage_of_ring {q : ℂ} (h2 : 2 ≤ ‖q‖) (h8 : ‖q‖ ≤ 8) : q ∈ floorPage := by
  refine ⟨h8, ?_, ?_⟩
  · have := norm_sub_norm_le q 1; rw [norm_one] at this; linarith
  · have := norm_sub_norm_le q (-1); rw [norm_neg, norm_one, sub_neg_eq_add] at this; linarith

theorem ringLift_refl (a b : Bool) (q : ℂ) : refl a b (ringLift (refl a b q)) = ringLift q := by
  cases a <;> cases b
  · rw [refl_ff, refl_ff]
  · rw [refl_ft, refl_ft, ringLift_conj]; simp
  · rw [refl_tf, refl_tf, ringLift_neg, ringLift_conj]; simp
  · rw [refl_tt, refl_tt, ringLift_neg, neg_neg]

/-- On the ring the floor chart is the ring chart. -/
theorem floorChart_ring {q : ℂ} (h2 : 2 ≤ ‖q‖) (h8 : ‖q‖ ≤ 8) : floorChart q = ringChart q := by
  have hq := mem_floorQ_self (mem_floorPage_of_ring h2 h8)
  rw [floorChart_eq hq]
  have hp := refl_mem_pageQ hq
  have hR : refl (qa q) (qb q) q ∈ ringQ := ⟨hp.1, hp.2.1, by rw [norm_refl]; exact h2, by rw [norm_refl]; exact h8⟩
  rw [quadLift_ring hR, ringLift_refl]
  rfl

/-- The collar about hole I. -/
def collarI : Set ℂ := {q | 1 / 32 ≤ ‖q - 1‖ ∧ ‖q - 1‖ ≤ 1 / 4}

/-- The collar about hole III. -/
def collarIII : Set ℂ := {q | 1 / 32 ≤ ‖q + 1‖ ∧ ‖q + 1‖ ≤ 1 / 4}

theorem mem_floorPage_of_collarI {q : ℂ} (hq : q ∈ collarI) : q ∈ floorPage := by
  refine ⟨?_, hq.1, ?_⟩
  · have := norm_sub_norm_le q 1; rw [norm_one] at this; linarith [hq.2]
  · have := norm_sub_norm_le (2 : ℂ) (1 - q)
    rw [show (2 : ℂ) - (1 - q) = q + 1 by ring, norm_sub_rev 1 q] at this
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith [hq.2]

theorem mem_floorPage_of_collarIII {q : ℂ} (hq : q ∈ collarIII) : q ∈ floorPage := by
  refine ⟨?_, ?_, hq.1⟩
  · have := norm_sub_norm_le q (-1); rw [norm_neg, norm_one, sub_neg_eq_add] at this; linarith [hq.2]
  · have := norm_sub_norm_le (2 : ℂ) (q + 1)
    rw [show (2 : ℂ) - (q + 1) = -(q - 1) by ring, norm_neg] at this
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith [hq.2]

theorem collarQ_of {p : ℂ} (h0 : 0 ≤ p.im) (h1 : 1 / 32 ≤ ‖p - 1‖) (h2 : ‖p - 1‖ ≤ 1 / 4) : p ∈ collarQ :=
  ⟨h0, h1, h2⟩

theorem π_collarLift (p : ℂ) :
    π (collarLift p) = (((collarX ‖p - 1‖ : ℝ) : AddCircle (1 : ℝ)),
      ((-(Complex.arg (p - 1)) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := by
  rw [π_apply, collarLift_re, collarLift_im]

/-- On the collar about hole I the floor chart is the collar chart. -/
theorem floorChart_collarI {q : ℂ} (hq : q ∈ collarI) : floorChart q = collarIChart q := by
  have hre : 0 ≤ q.re := by
    have := Complex.abs_re_le_norm (q - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    linarith [(abs_le.mp (this.trans hq.2)).1]
  have hP := mem_floorPage_of_collarI hq
  by_cases him : 0 ≤ q.im
  · have hQ : q ∈ floorQ false false := ⟨hP, by simp [sgn, hre], by simp [sgn, him]⟩
    rw [floorChart_eq hQ, refl_ff, refl_ff, quadLift_collar (collarQ_of him hq.1 hq.2), π_collarLift,
      collarIChart, angCls_eq]
  · have hQ : q ∈ floorQ false true := ⟨hP, by simp [sgn, hre], by simp [sgn]; linarith⟩
    have hn : ‖(starRingEnd ℂ) q - 1‖ = ‖q - 1‖ := by
      rw [show (starRingEnd ℂ) q - 1 = (starRingEnd ℂ) (q - 1) by simp, Complex.norm_conj]
    have hC : (starRingEnd ℂ) q ∈ collarQ := collarQ_of (by simp; linarith) (by rw [hn]; exact hq.1)
      (by rw [hn]; exact hq.2)
    rw [floorChart_eq hQ, refl_ft q, quadLift_collar hC, refl_ft, π_apply, collarIChart]
    simp only [Complex.conj_re, Complex.conj_im, collarLift_re, collarLift_im, hn]
    congr 1
    rw [show (starRingEnd ℂ) q - 1 = (starRingEnd ℂ) (q - 1) by simp]
    have h := angCls_conj (q - 1)
    rw [show angCls (q - 1) = -angCls ((starRingEnd ℂ) (q - 1)) by rw [h, neg_neg], angCls_eq,
      ← AddCircle.coe_neg]

/-- On the collar about hole III the floor chart is the collar chart. -/
theorem floorChart_collarIII {q : ℂ} (hq : q ∈ collarIII) : floorChart q = collarIIIChart q := by
  have hre : q.re < 0 := by
    have := Complex.abs_re_le_norm (q + 1)
    rw [Complex.add_re, Complex.one_re] at this
    linarith [(abs_le.mp (this.trans hq.2)).2]
  have hP := mem_floorPage_of_collarIII hq
  have hv : q + 1 ≠ 0 := by intro h; have := hq.1; rw [h, norm_zero] at this; norm_num at this
  by_cases him : 0 ≤ q.im
  · have hQ : q ∈ floorQ true false := ⟨hP, by simp [sgn]; linarith, by simp [sgn, him]⟩
    have hn : ‖-(starRingEnd ℂ) q - 1‖ = ‖q + 1‖ := by
      rw [show -(starRingEnd ℂ) q - 1 = -(starRingEnd ℂ) (q + 1) by simp; ring, norm_neg, Complex.norm_conj]
    have hC : -(starRingEnd ℂ) q ∈ collarQ := collarQ_of (by simp; linarith) (by rw [hn]; exact hq.1)
      (by rw [hn]; exact hq.2)
    rw [floorChart_eq hQ, refl_tf q, quadLift_collar hC, refl_tf, π_apply, collarIIIChart]
    simp only [Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg, collarLift_re,
      collarLift_im, hn]
    refine Prod.ext ?_ ?_
    · simp
    · change ((-(Complex.arg (-(starRingEnd ℂ) q - 1)) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) - angCls (q + 1)
      rw [show -(starRingEnd ℂ) q - 1 = -(starRingEnd ℂ) (q + 1) by simp; ring, ← angCls_eq,
        angCls_neg (by rw [map_ne_zero]; exact hv), angCls_conj, coe_half]
      abel
  · have hQ : q ∈ floorQ true true := ⟨hP, by simp [sgn]; linarith, by simp [sgn]; linarith⟩
    have hn : ‖-q - 1‖ = ‖q + 1‖ := by rw [show -q - 1 = -(q + 1) by ring, norm_neg]
    have hC : -q ∈ collarQ := collarQ_of (by simp; linarith) (by rw [hn]; exact hq.1) (by rw [hn]; exact hq.2)
    rw [floorChart_eq hQ, refl_tt q, quadLift_collar hC, refl_tt, π_apply, collarIIIChart]
    simp only [Complex.neg_re, Complex.neg_im, collarLift_re, collarLift_im, hn]
    refine Prod.ext ?_ ?_
    · simp
    · change ((-(-(Complex.arg (-q - 1)) / (2 * Real.pi)) : ℝ) : AddCircle (1 : ℝ)) =
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) - angCls (q + 1)
      have e : ((-(-(Complex.arg (-q - 1)) / (2 * Real.pi)) : ℝ) : AddCircle (1 : ℝ)) = -angCls (-q - 1) := by
        rw [angCls_eq, ← AddCircle.coe_neg]
      rw [e, show -q - 1 = -(q + 1) by ring, angCls_neg hv, AddCircle.coe_neg]
      abel

/-! ### The two hole circles -/

/-- **Hole I**: the floor chart of the floor-level tube point `1 + (1/64) C ζ` is the band chart at `sI`. -/
theorem floorChart_holeI (c : Bool) {ζ : ℂ} (hζ : ‖ζ‖ = 2) :
    floorChart (1 + ((1 / 64 : ℝ) : ℂ) * bconj c ζ) = bandChart c (sI, ζ) := by
  have hn : ‖(1 + ((1 / 64 : ℝ) : ℂ) * bconj c ζ) - 1‖ = 1 / 32 := by
    rw [add_sub_cancel_left, norm_mul, norm_bconj, hζ, Complex.norm_real]; norm_num
  rw [floorChart_collarI ⟨by rw [hn], by rw [hn]; norm_num⟩, collarIChart, hn, collarX_hole, bandChart, bandX_sI,
    add_sub_cancel_left, angCls_real_mul (by norm_num)]

/-- **Hole III**: the floor chart of the floor-level tube point `-1 - (1/64) C ζ̄` is the band chart at `sIII`. -/
theorem floorChart_holeIII (c : Bool) {ζ : ℂ} (hζ : ‖ζ‖ = 2) :
    floorChart (-1 - ((1 / 64 : ℝ) : ℂ) * bconj c ((starRingEnd ℂ) ζ)) = bandChart c (sIII, ζ) := by
  have hv : bconj c ((starRingEnd ℂ) ζ) ≠ 0 := by
    intro h; have := norm_bconj c ((starRingEnd ℂ) ζ); rw [h, norm_zero, Complex.norm_conj, hζ] at this
    norm_num at this
  have he : (-1 - ((1 / 64 : ℝ) : ℂ) * bconj c ((starRingEnd ℂ) ζ)) + 1 =
      -(((1 / 64 : ℝ) : ℂ) * bconj c ((starRingEnd ℂ) ζ)) := by ring
  have hn : ‖(-1 - ((1 / 64 : ℝ) : ℂ) * bconj c ((starRingEnd ℂ) ζ)) + 1‖ = 1 / 32 := by
    rw [he, norm_neg, norm_mul, norm_bconj, Complex.norm_conj, hζ, Complex.norm_real]; norm_num
  rw [floorChart_collarIII ⟨by rw [hn], by rw [hn]; norm_num⟩, collarIIIChart, hn, collarX_hole, bandChart,
    bandX_sIII, he, angCls_neg (mul_ne_zero (by norm_num) hv), angCls_real_mul (by norm_num), bconj_conj,
    angCls_conj]
  refine Prod.ext ?_ ?_
  · change (((-(1 / 4) : ℝ)) : AddCircle (1 : ℝ)) = (((3 / 4 : ℝ)) : AddCircle (1 : ℝ))
    rw [coe_eq_coe_iff_int]; exact ⟨-1, by norm_num⟩
  · change ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) - (-angCls (bconj c ζ) + ((-(1 / 2) : ℝ) : AddCircle (1 : ℝ))) =
      angCls (bconj c ζ)
    rw [← coe_half]
    abel

/-! ### The seam of the page and the band -/

theorem seam_page_band {t : Tor} (h1 : t ∈ π '' Lpage) (h2 : t ∈ π '' Lband) (c : Bool) :
    ∃ ζ : ℂ, ‖ζ‖ = 2 ∧ (t = bandChart c (sI, ζ) ∨ t = bandChart c (sIII, ζ)) := by
  obtain ⟨z, ⟨hz1, hz2, -⟩, rfl⟩ := h1
  obtain ⟨z', ⟨hz1', hz2'⟩, hzz⟩ := h2
  obtain ⟨m, n, hmn⟩ := π_eq_π_iff.mp hzz
  have hre := congrArg Complex.re hmn
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at hre
  have ha := abs_le.mp hz1
  have hm : m = 0 ∨ m = 1 := by
    have h1 : (m : ℝ) < 2 := by linarith
    have h2 : (-1 : ℝ) < m := by linarith
    have h1' : m < 2 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  have hX : z'.re = 1 / 4 ∨ z'.re = 3 / 4 := by
    rcases hm with hm | hm <;> rw [hm] at hre <;> push_cast at hre
    · left; linarith
    · right; linarith
  have hsurj := (image_bandChart c).symm ▸ (show π z' ∈ π '' Lband from ⟨z', ⟨hz1', hz2'⟩, rfl⟩)
  obtain ⟨⟨σ, ζ⟩, ⟨hs1, hs2, hs3⟩, hσζ⟩ := hsurj
  have hσX : bandX σ = z'.re := by
    have := congrArg Prod.fst hσζ
    simp only [bandChart, π_apply] at this
    rw [coe_eq_coe_iff_int] at this
    obtain ⟨k, hk⟩ := this
    have hpos := sub_pos.mpr sI_lt_sIII
    have hb1 : 1 / 4 ≤ bandX σ := by
      unfold bandX; have : 0 ≤ (σ - sI) / (sIII - sI) := div_nonneg (by linarith) hpos.le; linarith
    have hb2 : bandX σ ≤ 3 / 4 := by
      unfold bandX; have : (σ - sI) / (sIII - sI) ≤ 1 := by rw [div_le_one hpos]; linarith
      linarith
    have hk0 : k = 0 := by apply int_eq_zero_of_abs_lt; rw [abs_lt]; constructor <;> linarith
    rw [hk0] at hk; push_cast at hk; linarith
  refine ⟨ζ, hs3, ?_⟩
  rw [← hzz, ← hσζ]
  rcases hX with hX | hX
  · left
    have : σ = sI := bandX_injective (by rw [hσX, hX, bandX_sI])
    rw [this]
  · right
    have : σ = sIII := bandX_injective (by rw [hσX, hX, bandX_sIII])
    rw [this]

end Poincare4D.ActualBoundaryPsi.TorusCore
