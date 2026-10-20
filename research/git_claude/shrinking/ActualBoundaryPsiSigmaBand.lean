import ActualBoundaryPsiPageHomeo

/-!
# E2.8b: the band part of `Σ'`, and its junction with the page part at both hole circles

Same task (CL-ACTUAL-BOUNDARY-PSI), `E2-SIGMA-SOURCE-DESIGN.md` (band part). The ceiling correspondence of the window
reads the ceiling band through the return map and the stretch `pageStr θC ∘ pageStr θF⁻¹`. On the band this stretch is
the affine transport `aff⁻¹`, where `aff = levelStr θF ∘ levelStr θC⁻¹` maps `[eL θC, eR θC]` onto `[eL θF, eR θF]`.
The window symmetry sends the floor band point of core parameter `σ` to the ceiling coface angle `uC = σ + 3/8`
(receipt 67 `tubeChart_sym`). So the band part of `Σ'` is, in tube-chart parameters:

  `sigmaBand (σ, ζ) = (σF σ, e^{i(3/4 + 2σ + 2 σF σ)} ζ)`, with `σF σ = 2π - arccos (aff (ρ cos (σ + 3/8)) / ρ)`.

* `aff_levelStr`: `aff ∘ levelStr θC = levelStr θF` on `[-ρ, ρ]`. It is strictly increasing.
* `σF`: a strictly increasing continuous self-map of `[sI, sIII]` fixing both ends, with
  `ρ cos (2π - σF σ) = aff (ρ cos (σ + 3/8))` (`cos_σF`).
* `sigmaBand` is a continuous bijection of the band parameters `Bpar`.
* **`sigmaPage_holeI`, `sigmaPage_holeIII`**: on both hole circles the page part `sigmaPage` (receipt 67) is exactly
  the band rotation at the end parameters. At hole I the rotation `π - 1/4` is the collar twist `Δtw`. At hole III the
  conjugated frame turns `π + 1/4` into the same twist. Both hold for both signs.

Not claimed: `Σ'` on the whole floor surface, the ceiling correspondence, the isotopies, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open TorusCore (sI sIII Bpar bconj)

variable (s : Bool)

/-! ### The affine band transport -/

/-- The affine transport of the band from the ceiling level to the floor level, `levelStr θF ∘ levelStr θC⁻¹`. -/
def aff (y : ℝ) : ℝ := eL s thF + (y - eL s thC) * ((eR s thF - eL s thF) / (eR s thC - eL s thC))

theorem eRC_sub_eLC_pos : 0 < eR s thC - eL s thC := by have := eL_lt_eR s thC_mem; linarith
theorem eRF_sub_eLF_pos : 0 < eR s thF - eL s thF := by have := eL_lt_eR s thF_mem; linarith

theorem aff_levelStr {x : ℝ} (hx : |x| ≤ rho s) : aff s (levelStr s thC x) = levelStr s thF x := by
  have hρ := rho_pos s
  have hC := eRC_sub_eLC_pos s
  rw [levelStr_of_middle s thC hx, levelStr_of_middle s thF hx]
  unfold aff
  field_simp
  ring

theorem aff_eL : aff s (eL s thC) = eL s thF := by unfold aff; ring

theorem aff_eR : aff s (eR s thC) = eR s thF := by
  have hC := eRC_sub_eLC_pos s
  unfold aff; field_simp; ring

theorem continuous_aff : Continuous (aff s) := by unfold aff; fun_prop

theorem aff_strictMono : StrictMono (aff s) := by
  intro x y hxy
  have hC := eRC_sub_eLC_pos s
  have hF := eRF_sub_eLF_pos s
  have : 0 < (eR s thF - eL s thF) / (eR s thC - eL s thC) := div_pos hF hC
  unfold aff
  nlinarith

/-! ### The ceiling coface angle -/

/-- The ceiling coface angle of the floor band core parameter `σ`. -/
def uCσ (σ : ℝ) : ℝ := σ + 3 / 8

theorem sI_add : sI + 3 / 8 = Real.pi - vL thC := by unfold TorusCore.sI vL; rw [thC_eq]; ring
theorem sIII_add : sIII + 3 / 8 = 2 * Real.pi + vR thC := by unfold TorusCore.sIII vR; rw [thC_eq]; ring

theorem vL_thC_neg : vL thC < 0 := by unfold vL; rw [thC_eq]; linarith [Real.pi_pos]
theorem vR_thC_neg : vR thC < 0 := by unfold vR; rw [thC_eq]; linarith [Real.two_le_pi]

theorem cos_strictMonoOn_pi : StrictMonoOn Real.cos (Icc Real.pi (2 * Real.pi)) := by
  intro x hx y hy hxy
  have h1 : Real.cos x = -Real.cos (x - Real.pi) := by rw [Real.cos_sub_pi]; ring
  have h2 : Real.cos y = -Real.cos (y - Real.pi) := by rw [Real.cos_sub_pi]; ring
  rw [h1, h2, neg_lt_neg_iff]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hy.2]) (by linarith)

theorem uC_mem {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) : uCσ σ ∈ Icc Real.pi (2 * Real.pi) := by
  have := sI_add; have := sIII_add; have := vL_thC_neg; have := vR_thC_neg
  unfold uCσ; constructor <;> linarith

theorem cos_uC_sI : rho s * Real.cos (uCσ sI) = eL s thC := by
  unfold uCσ eL; rw [sI_add, Real.cos_pi_sub]; ring

theorem cos_uC_sIII : rho s * Real.cos (uCσ sIII) = eR s thC := by
  unfold uCσ eR; rw [sIII_add, add_comm, Real.cos_add_two_pi]

theorem sI_le_sIII : sI ≤ sIII := TorusCore.sI_lt_sIII.le

theorem cos_uC_strictMonoOn : StrictMonoOn (fun σ => rho s * Real.cos (uCσ σ)) (Icc sI sIII) := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left (cos_strictMonoOn_pi (uC_mem hx.1 hx.2) (uC_mem hy.1 hy.2) (by unfold uCσ; linarith))
    (rho_pos s)

theorem cos_uC_bounds {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) :
    eL s thC ≤ rho s * Real.cos (uCσ σ) ∧ rho s * Real.cos (uCσ σ) ≤ eR s thC := by
  rw [← cos_uC_sI s, ← cos_uC_sIII s]
  exact ⟨(cos_uC_strictMonoOn s).monotoneOn ⟨le_rfl, sI_le_sIII⟩ ⟨h1, h2⟩ h1,
    (cos_uC_strictMonoOn s).monotoneOn ⟨h1, h2⟩ ⟨sI_le_sIII, le_rfl⟩ h2⟩

/-! ### The floor band core parameter `σF` -/

/-- The floor coface angle of `Σ'`. -/
def uFσ (σ : ℝ) : ℝ := Real.arccos (aff s (rho s * Real.cos (uCσ σ)) / rho s)

/-- **The floor band core parameter of `Σ'`.** -/
def σF (σ : ℝ) : ℝ := 2 * Real.pi - uFσ s σ

theorem aff_cos_bounds {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) :
    eL s thF ≤ aff s (rho s * Real.cos (uCσ σ)) ∧ aff s (rho s * Real.cos (uCσ σ)) ≤ eR s thF := by
  obtain ⟨b1, b2⟩ := cos_uC_bounds s h1 h2
  rw [← aff_eL s, ← aff_eR s]
  exact ⟨(aff_strictMono s).monotone b1, (aff_strictMono s).monotone b2⟩

theorem ratio_mem {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) :
    -1 ≤ aff s (rho s * Real.cos (uCσ σ)) / rho s ∧ aff s (rho s * Real.cos (uCσ σ)) / rho s ≤ 1 := by
  have hρ := rho_pos s
  obtain ⟨b1, b2⟩ := aff_cos_bounds s h1 h2
  have := eL_ge s thF; have := eR_le s thF
  constructor
  · rw [le_div_iff₀ hρ]; linarith
  · rw [div_le_one hρ]; linarith

/-- **The floor band point of `Σ'`**: `ρ cos uF = aff (ρ cos uC)`. -/
theorem cos_uF {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) :
    rho s * Real.cos (uFσ s σ) = aff s (rho s * Real.cos (uCσ σ)) := by
  have hρ := rho_pos s
  obtain ⟨r1, r2⟩ := ratio_mem s h1 h2
  unfold uFσ
  rw [Real.cos_arccos r1 r2]
  field_simp

theorem cos_σF {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) :
    rho s * Real.cos (2 * Real.pi - σF s σ) = aff s (rho s * Real.cos (uCσ σ)) := by
  unfold σF; rw [show 2 * Real.pi - (2 * Real.pi - uFσ s σ) = uFσ s σ by ring]; exact cos_uF s h1 h2

theorem continuous_σF : Continuous (σF s) := by
  unfold σF uFσ uCσ
  have := continuous_aff s
  exact continuous_const.sub (Real.continuous_arccos.comp ((this.comp (continuous_const.mul
    (Real.continuous_cos.comp (continuous_id.add continuous_const)))).div_const _))

theorem σF_sI : σF s sI = sI := by
  have hρ := rho_pos s
  unfold σF uFσ
  rw [cos_uC_sI, aff_eL]
  unfold eL
  rw [show -(rho s * Real.cos (vL thF)) / rho s = Real.cos (Real.pi - vL thF) by
    rw [Real.cos_pi_sub]; field_simp]
  rw [Real.arccos_cos (by linarith [vL_thF_mem.2]) (by linarith [vL_thF_mem.1]), sI_eq]; ring

theorem σF_sIII : σF s sIII = sIII := by
  have hρ := rho_pos s
  unfold σF uFσ
  rw [cos_uC_sIII, aff_eR]
  unfold eR
  rw [show rho s * Real.cos (vR thF) / rho s = Real.cos (vR thF) by field_simp]
  rw [Real.arccos_cos vR_thF_mem.1 vR_thF_mem.2, sIII_eq]

theorem σF_strictMonoOn : StrictMonoOn (σF s) (Icc sI sIII) := by
  intro x hx y hy hxy
  have hρ := rho_pos s
  have h1 := (cos_uC_strictMonoOn s) hx hy hxy
  have h2 := aff_strictMono s h1
  have h3 : aff s (rho s * Real.cos (uCσ x)) / rho s < aff s (rho s * Real.cos (uCσ y)) / rho s :=
    div_lt_div_of_pos_right h2 hρ
  have h4 := Real.strictAntiOn_arccos ⟨(ratio_mem s hx.1 hx.2).1, (ratio_mem s hx.1 hx.2).2⟩
    ⟨(ratio_mem s hy.1 hy.2).1, (ratio_mem s hy.1 hy.2).2⟩ h3
  unfold σF uFσ
  linarith

theorem σF_mem {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) : sI ≤ σF s σ ∧ σF s σ ≤ sIII := by
  rw [← σF_sI s, ← σF_sIII s] at *
  have hm := (σF_strictMonoOn s).monotoneOn
  constructor
  · rw [σF_sI] at h1 ⊢
    exact (σF_sI s) ▸ hm ⟨le_rfl, sI_le_sIII⟩ ⟨h1, by rw [σF_sIII] at h2; exact h2⟩ h1
  · rw [σF_sIII] at h2 ⊢
    exact (σF_sIII s) ▸ hm ⟨by rw [σF_sI] at h1; exact h1, h2⟩ ⟨sI_le_sIII, le_rfl⟩ h2

theorem σF_surjOn {τ' : ℝ} (h1 : sI ≤ τ') (h2 : τ' ≤ sIII) : ∃ σ ∈ Icc sI sIII, σF s σ = τ' := by
  have hiv := intermediate_value_Icc sI_le_sIII (continuous_σF s).continuousOn
  rw [σF_sI, σF_sIII] at hiv
  exact hiv ⟨h1, h2⟩

/-! ### The band part of `Σ'` -/

/-- The cross-section rotation angle of `Σ'` on the band. -/
def rotσ (σ : ℝ) : ℝ := 3 / 4 + 2 * σ + 2 * σF s σ

/-- **The band part of `Σ'`**, in tube-chart parameters. -/
def sigmaBand (p : ℝ × ℂ) : ℝ × ℂ := (σF s p.1, Complex.exp ((rotσ s p.1 : ℂ) * Complex.I) * p.2)

theorem sigmaBand_mem {p : ℝ × ℂ} (hp : p ∈ Bpar) : sigmaBand s p ∈ Bpar := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨b1, b2⟩ := σF_mem s h1 h2
  refine ⟨b1, b2, ?_⟩
  show ‖Complex.exp ((rotσ s p.1 : ℂ) * Complex.I) * p.2‖ = 2
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, h3]

theorem continuous_rotσ : Continuous (rotσ s) := by
  unfold rotσ; have := continuous_σF s; fun_prop

theorem continuous_sigmaBand : Continuous (sigmaBand s) := by
  have h1 : Continuous (fun p : ℝ × ℂ => σF s p.1) := (continuous_σF s).comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℂ => Complex.exp ((rotσ s p.1 : ℂ) * Complex.I) * p.2) :=
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_rotσ s).comp continuous_fst)).mul
      continuous_const)).mul continuous_snd)
  exact h1.prodMk h2

theorem sigmaBand_injOn : InjOn (sigmaBand s) Bpar := by
  intro p hp q hq h
  have h1 : σF s p.1 = σF s q.1 := congrArg Prod.fst h
  have h1' : p.1 = q.1 := (σF_strictMonoOn s).injOn ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩ h1
  have h2 : Complex.exp ((rotσ s p.1 : ℂ) * Complex.I) * p.2 = Complex.exp ((rotσ s q.1 : ℂ) * Complex.I) * q.2 :=
    congrArg Prod.snd h
  rw [h1'] at h2
  exact Prod.ext h1' (mul_left_cancel₀ (Complex.exp_ne_zero _) h2)

theorem sigmaBand_surjOn : SurjOn (sigmaBand s) Bpar Bpar := by
  rintro ⟨τ', ζ'⟩ ⟨h1, h2, h3⟩
  obtain ⟨σ, hσ, hσe⟩ := σF_surjOn s h1 h2
  refine ⟨(σ, Complex.exp (((-rotσ s σ : ℝ) : ℂ) * Complex.I) * ζ'), ⟨hσ.1, hσ.2, ?_⟩, ?_⟩
  · show ‖Complex.exp (((-rotσ s σ : ℝ) : ℂ) * Complex.I) * ζ'‖ = 2
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact h3
  · show (σF s σ, Complex.exp ((rotσ s σ : ℂ) * Complex.I) * (Complex.exp (((-rotσ s σ : ℝ) : ℂ) * Complex.I) * ζ')) =
      (τ', ζ')
    rw [hσe, ← mul_assoc, ← Complex.exp_add,
      show (rotσ s σ : ℂ) * Complex.I + ((-rotσ s σ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]

/-! ### The junction with the page part at the hole circles -/

theorem exp_add_four_pi (a : ℝ) :
    Complex.exp (((a + 4 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp ((a : ℂ) * Complex.I) := by
  have : ((a + 4 * Real.pi : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I + ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem exp_rot_sI : Complex.exp ((rotσ s sI : ℂ) * Complex.I) = Complex.exp (((Real.pi - 1 / 4 : ℝ) : ℂ) * Complex.I) := by
  have h : rotσ s sI = (Real.pi - 1 / 4) + 4 * Real.pi := by
    unfold rotσ; rw [σF_sI]; unfold TorusCore.sI; ring
  rw [h, exp_add_four_pi]

theorem exp_neg_rot_sIII :
    Complex.exp (((-rotσ s sIII : ℝ) : ℂ) * Complex.I) = Complex.exp (((Real.pi - 1 / 4 : ℝ) : ℂ) * Complex.I) := by
  have h : -rotσ s sIII = ((Real.pi - 1 / 4) - 4 * Real.pi) - 4 * Real.pi := by
    unfold rotσ; rw [σF_sIII]; unfold TorusCore.sIII; ring
  rw [h, ← exp_add_four_pi, show (Real.pi - 1 / 4 - 4 * Real.pi - 4 * Real.pi + 4 * Real.pi : ℝ) =
    (Real.pi - 1 / 4 - 4 * Real.pi) by ring, ← exp_add_four_pi, show (Real.pi - 1 / 4 - 4 * Real.pi + 4 * Real.pi : ℝ) =
    Real.pi - 1 / 4 by ring]

theorem bconj_mul (c : Bool) (a b : ℂ) : bconj c (a * b) = bconj c a * bconj c b := by
  unfold TorusCore.bconj; split_ifs <;> simp

theorem norm_bconj (c : Bool) (a : ℂ) : ‖bconj c a‖ = ‖a‖ := by
  unfold TorusCore.bconj; split_ifs <;> simp

theorem bconj_exp (a : ℝ) :
    bconj (xor s true) (Complex.exp ((a : ℂ) * Complex.I)) = Complex.exp (((epsS s * a : ℝ) : ℂ) * Complex.I) := by
  cases s
  · simp only [TorusCore.bconj, epsS, Bool.false_bne, ↓reduceIte]
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  · simp [TorusCore.bconj, epsS]

/-- **At hole I the page part of `Σ'` is the band rotation at `sI`.** -/
theorem sigmaPage_holeI {ζ : ℂ} (hζ : ‖ζ‖ = 2) :
    sigmaPage s (1 + ((1 / 64 : ℝ) : ℂ) * bconj (xor s true) ζ) =
      1 + ((1 / 64 : ℝ) : ℂ) * bconj (xor s true) (Complex.exp ((rotσ s sI : ℂ) * Complex.I) * ζ) := by
  have hw : ‖bconj (xor s true) ζ‖ = 2 := by rw [norm_bconj]; exact hζ
  have hs : ‖((1 / 64 : ℝ) : ℂ) * bconj (xor s true) ζ‖ = 1 / 32 := by
    rw [norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have hq1 : ‖(1 + ((1 / 64 : ℝ) : ℂ) * bconj (xor s true) ζ) - 1‖ = 1 / 32 := by rw [add_sub_cancel_left, hs]
  have hq2 : ‖1 + ((1 / 64 : ℝ) : ℂ) * bconj (xor s true) ζ‖ ≤ 2 := by
    have := norm_add_le (1 : ℂ) (((1 / 64 : ℝ) : ℂ) * bconj (xor s true) ζ)
    rw [norm_one, hs] at this; linarith
  have hq3 : 1 / 4 ≤ ‖(1 + ((1 / 64 : ℝ) : ℂ) * bconj (xor s true) ζ) - (-1)‖ := by
    have := norm_sub_norm_le (2 : ℂ) (-(((1 / 64 : ℝ) : ℂ) * bconj (xor s true) ζ))
    rw [norm_neg, hs, show ‖(2 : ℂ)‖ = 2 by simp] at this
    rw [show (1 + ((1 / 64 : ℝ) : ℂ) * bconj (xor s true) ζ) - (-1) =
      (2 : ℂ) - (-(((1 / 64 : ℝ) : ℂ) * bconj (xor s true) ζ)) by ring]
    linarith
  rw [sigmaPage_of_le s _ hq2, holeTwist_of_far (-1) _ hq3]
  unfold holeTwist
  rw [hq1, twCut_of_le (by norm_num), mul_one, add_sub_cancel_left, exp_rot_sI, bconj_mul, bconj_exp]
  unfold Δtw
  ring

/-- **At hole III the page part of `Σ'` is the band rotation at `sIII`**, through the conjugated frame. -/
theorem sigmaPage_holeIII {ζ : ℂ} (hζ : ‖ζ‖ = 2) :
    sigmaPage s (-1 - ((1 / 64 : ℝ) : ℂ) * bconj (xor s true) ((starRingEnd ℂ) ζ)) =
      -1 - ((1 / 64 : ℝ) : ℂ) * bconj (xor s true) ((starRingEnd ℂ) (Complex.exp ((rotσ s sIII : ℂ) * Complex.I) * ζ)) := by
  have hw : ‖bconj (xor s true) ((starRingEnd ℂ) ζ)‖ = 2 := by rw [norm_bconj, Complex.norm_conj]; exact hζ
  set w := bconj (xor s true) ((starRingEnd ℂ) ζ) with hwdef
  have hs : ‖((1 / 64 : ℝ) : ℂ) * w‖ = 1 / 32 := by
    rw [norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have hq1 : ‖(-1 - ((1 / 64 : ℝ) : ℂ) * w) - (-1)‖ = 1 / 32 := by
    rw [show (-1 - ((1 / 64 : ℝ) : ℂ) * w) - (-1) = -(((1 / 64 : ℝ) : ℂ) * w) by ring, norm_neg, hs]
  have hq2 : ‖-1 - ((1 / 64 : ℝ) : ℂ) * w‖ ≤ 2 := by
    have := norm_sub_le (-1 : ℂ) (((1 / 64 : ℝ) : ℂ) * w)
    rw [norm_neg, norm_one, hs] at this; linarith
  rw [sigmaPage_of_le s _ hq2]
  have hstep : holeTwist (-1) (Δtw s) (-1 - ((1 / 64 : ℝ) : ℂ) * w) =
      -1 - ((1 / 64 : ℝ) : ℂ) * (Complex.exp ((Δtw s : ℂ) * Complex.I) * w) := by
    unfold holeTwist
    rw [hq1, twCut_of_le (by norm_num), mul_one]
    ring
  have hs' : ‖((1 / 64 : ℝ) : ℂ) * (Complex.exp ((Δtw s : ℂ) * Complex.I) * w)‖ = 1 / 32 := by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hw, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]; norm_num
  have hfar : 1 / 4 ≤ ‖(-1 - ((1 / 64 : ℝ) : ℂ) * (Complex.exp ((Δtw s : ℂ) * Complex.I) * w)) - 1‖ := by
    have := norm_sub_norm_le (-2 : ℂ) (((1 / 64 : ℝ) : ℂ) * (Complex.exp ((Δtw s : ℂ) * Complex.I) * w))
    rw [hs', show ‖(-2 : ℂ)‖ = 2 by simp] at this
    rw [show (-1 - ((1 / 64 : ℝ) : ℂ) * (Complex.exp ((Δtw s : ℂ) * Complex.I) * w)) - 1 =
      (-2 : ℂ) - ((1 / 64 : ℝ) : ℂ) * (Complex.exp ((Δtw s : ℂ) * Complex.I) * w) by ring]
    linarith
  rw [hstep, holeTwist_of_far 1 _ hfar, conj_exp_mul, bconj_mul, exp_neg_rot_sIII, bconj_exp, ← hwdef]
  unfold Δtw
  ring

end Poincare4D.ActualBoundaryPsi
