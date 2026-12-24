import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_01_OutwardCapA4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Geom2B — Module 02A: `ε`-Controlled Outward A-Cap Collar Splice Profile
(`BKKPR15_16Stage4_SwarmTorusGeom2B_02A_SpliceProfile`)

Constructs an explicit `C^∞` family `spOutA_ext (ε : ℝ) : Euc4 → Euc4` (`0 < ε ≤ 1/128`) that:
1. Agrees identically with `swarmMeridianAExt (u, (w₀, -w₁))` on `{‖u‖ ≤ 25/32}` (providing a full
   open gluing annulus `1/2 < ‖u‖ < 25/32` for splicing onto ANY `swarmModelMeridianA`-collared
   A-cap while fixing its entire inner 2D core `{‖u‖ ≤ 1/2}` pointwise!),
2. Agrees identically with `swarmMeridianAExt` on `attachingRegion` (`‖u‖ = 1`),
3. Satisfies the strict outward-bend inequality `(R₁ - 1)² + (R₂ - 1)² > 2 / 64²` on `{‖u‖ < 1}`
   (clearing `swarmModelStage.toThickened.thickening` AND every `swarmParTorusMap`!),
4. Stays inside `Metric.ball 0 2` with `z 2 > 0 ∧ z 3 > 0`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SpliceScalarProfiles

/-- Smooth cutoff `τ₁(r)`: `0` on `(-∞, 13/16]`, `1` on `[27/32, ∞)`. -/
def spOutA_tau1 (r : ℝ) : ℝ :=
  Real.smoothTransition ((r - 13 / 16) / (1 / 32))

/-- Affine ramp `a(r) = 23/25 + (1/2) * (r - 13/16)`. -/
def spOutA_a (r : ℝ) : ℝ :=
  23 / 25 + (1 / 2) * (r - 13 / 16)

/-- Smooth radial scaling `s₂(r)`: equals `spOutA_a r` on `r ≤ 27/32`, strictly increasing on
`[27/32, 7/8)`, and equals `1` on `r ≥ 7/8`. -/
def spOutA_s2 (r : ℝ) : ℝ :=
  spOutA_a r + Real.smoothTransition ((r - 27 / 32) / (1 / 32)) * (1 - spOutA_a r)

/-- Unified polar radius `ρ_eff(ε, r)`: equals `√2/64` on `r ≤ 25/32`, rises to `√2/64 + ε` on
`[25/32, 13/16]`, stays constant `√2/64 + ε` on `[13/16, 55/64]`, strictly decreases on `(55/64, ∞)`,
and equals `√2/64` at `r = 1`. -/
def spOutA_rhoEff (ε r : ℝ) : ℝ :=
  Real.sqrt 2 / 64 +
    ε * Real.smoothTransition ((r - 25 / 32) / (1 / 32)) -
    ε * (expNegInvGlue (r - 55 / 64) / expNegInvGlue (9 / 64))

/-- Polar angle `θ(r)`: constant `3π/4` on `r ≤ 7/8`, rotating smoothly down to `π/4` on `[7/8, 31/32]`. -/
def spOutA_theta (r : ℝ) : ℝ :=
  3 * Real.pi / 4 - (Real.pi / 2) * Real.smoothTransition ((r - 7 / 8) / (3 / 32))

def spOutA_R1 (ε r β : ℝ) : ℝ :=
  (1 - spOutA_tau1 r) * (r * (1 + (1 / 64) * (Real.cos β - Real.sin β))) +
    spOutA_tau1 r * (spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)))

def spOutA_R2 (ε r β : ℝ) : ℝ :=
  1 + spOutA_rhoEff ε r * Real.sin (spOutA_theta r - β)

def spOutA_R1Hat (ε r β : ℝ) : ℝ :=
  if r ≤ 1 / 2 then 1 + (1 / 64) * (Real.cos β - Real.sin β)
  else spOutA_R1 ε r β / r

/-- `ε`-controlled smooth outward A-cap collar splice map on `Euc4`. -/
def spOutA_ext (ε : ℝ) (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let w := euc4SndCLM z
  let r := ‖u‖
  let β := w 1 / 8
  euc2ProdToEuc4
    (spOutA_R1Hat ε r β • swarmDiskShift2D (-u),
     spOutA_R2 ε r β • rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0)

/-! ### Elementary Trig & Profile Lemmas -/

lemma spOutA_sqrt2_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

lemma spOutA_cos_sub_sin_bounds {β : ℝ} (hβ : |β| ≤ 1 / 8) :
    3 / 4 < Real.cos β - Real.sin β ∧ Real.cos β - Real.sin β ≤ 5 / 4 := by
  have hsin : |Real.sin β| ≤ 1 / 8 := Real.abs_sin_le_abs.trans hβ
  have hsin' := abs_le.mp hsin
  have hcos_le : Real.cos β ≤ 1 := Real.cos_le_one β
  have hcos_ge : 7 / 8 < Real.cos β := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := β)
    have hsq : β ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
    linarith
  constructor <;> linarith

lemma spOutA_cos_add_sin_bounds {β : ℝ} (hβ : |β| ≤ 1 / 8) :
    3 / 4 < Real.cos β + Real.sin β ∧ Real.cos β + Real.sin β ≤ 5 / 4 := by
  have h := spOutA_cos_sub_sin_bounds (β := -β) (by simpa using hβ)
  rw [Real.cos_neg, Real.sin_neg, sub_neg_eq_add] at h
  exact h

lemma spOutA_sin_3pi4_sub (β : ℝ) :
    Real.sin (3 * Real.pi / 4 - β) = (Real.cos β + Real.sin β) / Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ≠ 0 := by linarith [spOutA_sqrt2_bounds.1]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.sin_sub, show (3 * Real.pi / 4 : ℝ) = Real.pi / 2 + Real.pi / 4 by ring,
    Real.sin_add, Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  field_simp [hsq]; rw [h2]; ring

lemma spOutA_cos_3pi4_sub (β : ℝ) :
    Real.cos (3 * Real.pi / 4 - β) = -(Real.cos β - Real.sin β) / Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ≠ 0 := by linarith [spOutA_sqrt2_bounds.1]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_sub, show (3 * Real.pi / 4 : ℝ) = Real.pi / 2 + Real.pi / 4 by ring,
    Real.sin_add, Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  field_simp [hsq]; rw [h2]; ring

lemma spOutA_cos_pi4_sub (β : ℝ) :
    Real.cos (Real.pi / 4 - β) = (Real.cos β + Real.sin β) / Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ≠ 0 := by linarith [spOutA_sqrt2_bounds.1]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  field_simp [hsq]; rw [h2]

lemma spOutA_sin_pi4_sub (β : ℝ) :
    Real.sin (Real.pi / 4 - β) = (Real.cos β - Real.sin β) / Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ≠ 0 := by linarith [spOutA_sqrt2_bounds.1]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  field_simp [hsq]; rw [h2]

lemma spOutA_euc4_norm_sq (a b : Euc 2) :
    ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [euc2ProdToEuc4, mkEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma contDiff_spOutA_tau1 : ContDiff ℝ ∞ spOutA_tau1 :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma spOutA_tau1_zero {r : ℝ} (hr : r ≤ 13 / 16) : spOutA_tau1 r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

lemma spOutA_tau1_one {r : ℝ} (hr : 27 / 32 ≤ r) : spOutA_tau1 r = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith)

lemma spOutA_tau1_bounds (r : ℝ) : 0 ≤ spOutA_tau1 r ∧ spOutA_tau1 r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma deriv_spOutA_tau1_nonneg (r : ℝ) : 0 ≤ deriv spOutA_tau1 r :=
  (show Monotone spOutA_tau1 from fun _ _ h =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))).deriv_nonneg

lemma contDiff_spOutA_a : ContDiff ℝ ∞ spOutA_a :=
  contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma hasDerivAt_spOutA_a (r : ℝ) : HasDerivAt spOutA_a (1 / 2) r := by
  have h := (((hasDerivAt_id r).sub_const (13 / 16 : ℝ)).const_mul (1 / 2 : ℝ)).const_add (23 / 25 : ℝ)
  convert h using 1
  · funext t; rfl
  · norm_num

lemma contDiff_spOutA_s2 : ContDiff ℝ ∞ spOutA_s2 :=
  contDiff_spOutA_a.add
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (contDiff_const.sub contDiff_spOutA_a))

lemma spOutA_s2_eq_a {r : ℝ} (hr : r ≤ 27 / 32) : spOutA_s2 r = spOutA_a r := by
  unfold spOutA_s2
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
    zero_mul, add_zero]

lemma spOutA_s2_eq_one {r : ℝ} (hr : 7 / 8 ≤ r) : spOutA_s2 r = 1 := by
  unfold spOutA_s2
  rw [Real.smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith), one_mul]
  ring

lemma spOutA_s2_bounds {r : ℝ} (hr0 : 13 / 16 ≤ r) :
    23 / 25 ≤ spOutA_s2 r ∧ spOutA_s2 r ≤ 1 := by
  by_cases h78 : 7 / 8 ≤ r
  · rw [spOutA_s2_eq_one h78]; norm_num
  · push Not at h78
    have h0 := Real.smoothTransition.nonneg ((r - 27 / 32) / (1 / 32))
    have h1 := Real.smoothTransition.le_one ((r - 27 / 32) / (1 / 32))
    have ha0 : (23 / 25 : ℝ) ≤ spOutA_a r := by unfold spOutA_a; linarith
    have ha1 : spOutA_a r < 1 := by unfold spOutA_a; linarith
    unfold spOutA_s2; constructor <;> nlinarith

lemma deriv_spOutA_s2_pos {r : ℝ} (hr : r < 7 / 8) : 0 < deriv spOutA_s2 r := by
  let τ₂ : ℝ → ℝ := fun t => Real.smoothTransition ((t - 27 / 32) / (1 / 32))
  have hτ₂_cd : ContDiff ℝ ∞ τ₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hτ₂_nn : 0 ≤ deriv τ₂ r :=
    (show Monotone τ₂ from fun _ _ h =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))).deriv_nonneg
  have hτ₂_lt : τ₂ r < 1 := by
    dsimp only [τ₂, Real.smoothTransition]
    have hlt : (r - 27 / 32) / (1 / 32 : ℝ) < 1 := (div_lt_one (by norm_num)).mpr (by linarith)
    have hpos : 0 < expNegInvGlue (1 - (r - 27 / 32) / (1 / 32 : ℝ)) :=
      expNegInvGlue.pos_of_pos (by linarith)
    have hnn : 0 ≤ expNegInvGlue ((r - 27 / 32) / (1 / 32 : ℝ)) := expNegInvGlue.nonneg _
    rw [div_lt_one (by linarith)]; linarith
  have hd_τ : HasDerivAt τ₂ (deriv τ₂ r) r := (hτ₂_cd.differentiable (by simp) r).hasDerivAt
  have hd_a := hasDerivAt_spOutA_a r
  have hd : HasDerivAt spOutA_s2
      (1 / 2 + (deriv τ₂ r * (1 - spOutA_a r) + τ₂ r * -(1 / 2))) r := by
    have h := hd_a.fun_add (hd_τ.fun_mul (hd_a.const_sub (1 : ℝ)))
    convert h using 1
    funext i; rfl
  rw [hd.deriv]
  have ha1 : spOutA_a r < 1 := by unfold spOutA_a; linarith
  nlinarith

lemma contDiff_spOutA_rhoEff (ε : ℝ) : ContDiff ℝ ∞ (spOutA_rhoEff ε) :=
  (contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))).sub
    (contDiff_const.mul ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _))

lemma spOutA_rhoEff_le_25_32 (ε : ℝ) {r : ℝ} (hr : r ≤ 25 / 32) :
    spOutA_rhoEff ε r = Real.sqrt 2 / 64 := by
  unfold spOutA_rhoEff
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
    expNegInvGlue.zero_of_nonpos (by linarith)]
  ring

lemma spOutA_rhoEff_mid (ε : ℝ) {r : ℝ} (hr1 : 13 / 16 ≤ r) (hr2 : r ≤ 55 / 64) :
    spOutA_rhoEff ε r = Real.sqrt 2 / 64 + ε := by
  unfold spOutA_rhoEff
  rw [Real.smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith),
    expNegInvGlue.zero_of_nonpos (by linarith)]
  ring

lemma spOutA_rhoEff_at_one (ε : ℝ) : spOutA_rhoEff ε 1 = Real.sqrt 2 / 64 := by
  unfold spOutA_rhoEff
  have hpos : 0 < expNegInvGlue (9 / 64 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [Real.smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; norm_num),
    show (1 : ℝ) - 55 / 64 = 9 / 64 by norm_num, div_self hpos.ne']
  ring

private lemma hasDerivAt_expNegInvGlue_pos' {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := by
  have hev : expNegInvGlue =ᶠ[𝓝 x] Real.exp ∘ fun s => -s⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with s hs
    have hs' : 0 < s := hs
    simp [expNegInvGlue, not_le.mpr hs']
  have h1 : HasDerivAt (fun s : ℝ => -s⁻¹) (x⁻¹ ^ 2) x := by
    have h := (hasDerivAt_inv hx.ne').fun_neg
    simpa [neg_neg, inv_pow] using h
  exact ((Real.hasDerivAt_exp (-x⁻¹)).comp x h1).congr_of_eventuallyEq hev

lemma deriv_spOutA_rhoEff_nonneg {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : r ≤ 13 / 16) :
    0 ≤ deriv (spOutA_rhoEff ε) r := by
  let f : ℝ → ℝ := fun t => Real.sqrt 2 / 64 + ε * Real.smoothTransition ((t - 25 / 32) / (1 / 32))
  have hev : spOutA_rhoEff ε =ᶠ[𝓝 r] f := by
    filter_upwards [Iio_mem_nhds (by linarith : r < 55 / 64)] with t ht
    have ht' : t < 55 / 64 := ht
    dsimp only [spOutA_rhoEff, f]
    rw [expNegInvGlue.zero_of_nonpos (by linarith : t - 55 / 64 ≤ 0), zero_div, mul_zero, sub_zero]
  rw [hev.deriv_eq]
  have hmono : Monotone f := fun x y hxy => by
    dsimp only [f]
    have htr := Real.smoothTransition.monotone
      (show (x - 25 / 32) / (1 / 32 : ℝ) ≤ (y - 25 / 32) / (1 / 32) by linarith)
    nlinarith
  exact hmono.deriv_nonneg

lemma deriv_spOutA_rhoEff_neg {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 55 / 64 < r) :
    deriv (spOutA_rhoEff ε) r < 0 := by
  have h964 : 0 < expNegInvGlue (9 / 64 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  have hev : spOutA_rhoEff ε =ᶠ[𝓝 r]
      fun t => (Real.sqrt 2 / 64 + ε) - ε * (expNegInvGlue (t - 55 / 64) / expNegInvGlue (9 / 64)) := by
    filter_upwards [Ioi_mem_nhds (by linarith : (13 / 16 : ℝ) < r)] with t ht
    have ht' : (13 / 16 : ℝ) < t := ht
    unfold spOutA_rhoEff
    rw [Real.smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith), mul_one]
  have hd_g : HasDerivAt (fun t : ℝ => expNegInvGlue (t - 55 / 64))
      (Real.exp (-(r - 55 / 64)⁻¹) * (r - 55 / 64)⁻¹ ^ 2) r := by
    have h1 : HasDerivAt (fun t : ℝ => t - 55 / 64) 1 r := by
      simpa using (hasDerivAt_id r).sub_const (55 / 64 : ℝ)
    have hc := (hasDerivAt_expNegInvGlue_pos' (by linarith : 0 < r - 55 / 64)).comp r h1
    convert hc using 1
    · funext t; rfl
    · ring
  have hd : HasDerivAt (spOutA_rhoEff ε)
      (-(ε * ((Real.exp (-(r - 55 / 64)⁻¹) * (r - 55 / 64)⁻¹ ^ 2) / expNegInvGlue (9 / 64)))) r :=
    (((hd_g.div_const (expNegInvGlue (9 / 64))).const_mul ε).const_sub (Real.sqrt 2 / 64 + ε)).congr_of_eventuallyEq hev
  rw [hd.deriv]
  have hpos : 0 < ε * ((Real.exp (-(r - 55 / 64)⁻¹) * (r - 55 / 64)⁻¹ ^ 2) / expNegInvGlue (9 / 64)) :=
    mul_pos hε (div_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (inv_pos.mpr (by linarith)))) h964)
  linarith

lemma deriv_spOutA_rhoEff_nonpos {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 27 / 32 ≤ r) :
    deriv (spOutA_rhoEff ε) r ≤ 0 := by
  by_cases h55 : 55 / 64 < r
  · exact (deriv_spOutA_rhoEff_neg hε h55).le
  · push Not at h55
    rcases lt_or_eq_of_le h55 with hlt | rfl
    · have hev : spOutA_rhoEff ε =ᶠ[𝓝 r] fun _ => Real.sqrt 2 / 64 + ε := by
        filter_upwards [Ioo_mem_nhds (by linarith : (13 / 16 : ℝ) < r) hlt] with t ht
        exact spOutA_rhoEff_mid ε ht.1.le ht.2.le
      rw [hev.deriv_eq, deriv_const]
    · have hcont : Continuous (deriv (spOutA_rhoEff ε)) :=
        (contDiff_spOutA_rhoEff ε).continuous_deriv (by simp)
      have htend : Tendsto (deriv (spOutA_rhoEff ε)) (𝓝[>] (55 / 64 : ℝ))
          (𝓝 (deriv (spOutA_rhoEff ε) (55 / 64))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht => (deriv_spOutA_rhoEff_neg hε ht).le)

lemma spOutA_rhoEff_strictAntiOn {ε : ℝ} (hε : 0 < ε) :
    StrictAntiOn (spOutA_rhoEff ε) (Set.Ici (55 / 64 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (contDiff_spOutA_rhoEff ε).continuous.continuousOn
    fun r hr => ?_
  rw [interior_Ici] at hr
  exact deriv_spOutA_rhoEff_neg hε hr

lemma spOutA_rhoEff_bounds {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr1 : r ≤ 1) :
    Real.sqrt 2 / 64 ≤ spOutA_rhoEff ε r ∧ spOutA_rhoEff ε r ≤ Real.sqrt 2 / 64 + ε := by
  by_cases h55 : r ≤ 55 / 64
  · have h0 := Real.smoothTransition.nonneg ((r - 25 / 32) / (1 / 32))
    have h1 := Real.smoothTransition.le_one ((r - 25 / 32) / (1 / 32))
    unfold spOutA_rhoEff
    rw [expNegInvGlue.zero_of_nonpos (by linarith : r - 55 / 64 ≤ 0), zero_div, mul_zero, sub_zero]
    constructor <;> nlinarith
  · push Not at h55
    refine ⟨?_, ?_⟩
    · rw [← spOutA_rhoEff_at_one ε]
      exact (spOutA_rhoEff_strictAntiOn hε).antitoneOn (mem_Ici.mpr h55.le) (mem_Ici.mpr (by norm_num)) hr1
    · rw [← spOutA_rhoEff_mid ε (by norm_num : (13 / 16 : ℝ) ≤ 55 / 64) le_rfl]
      exact (spOutA_rhoEff_strictAntiOn hε).antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h55.le) h55.le

lemma spOutA_rhoEff_gt_at_lt_one {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr0 : 13 / 16 ≤ r) (hr1 : r < 1) :
    Real.sqrt 2 / 64 < spOutA_rhoEff ε r := by
  rw [← spOutA_rhoEff_at_one ε]
  by_cases h55 : r ≤ 55 / 64
  · rw [spOutA_rhoEff_mid ε hr0 h55, ← spOutA_rhoEff_mid ε (by norm_num : (13 / 16 : ℝ) ≤ 55 / 64) le_rfl]
    exact spOutA_rhoEff_strictAntiOn hε (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by norm_num)) (by norm_num)
  · push Not at h55
    exact spOutA_rhoEff_strictAntiOn hε (mem_Ici.mpr h55.le) (mem_Ici.mpr (by norm_num)) hr1

lemma contDiff_spOutA_theta : ContDiff ℝ ∞ spOutA_theta :=
  contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

lemma spOutA_theta_eq_3pi4 {r : ℝ} (hr : r ≤ 7 / 8) : spOutA_theta r = 3 * Real.pi / 4 := by
  unfold spOutA_theta
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
    mul_zero, sub_zero]

lemma spOutA_theta_eq_pi4 {r : ℝ} (hr : 31 / 32 ≤ r) : spOutA_theta r = Real.pi / 4 := by
  unfold spOutA_theta
  rw [Real.smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith), mul_one]; ring

lemma spOutA_theta_bounds (r : ℝ) :
    Real.pi / 4 ≤ spOutA_theta r ∧ spOutA_theta r ≤ 3 * Real.pi / 4 := by
  have h0 := Real.smoothTransition.nonneg ((r - 7 / 8) / (3 / 32))
  have h1 := Real.smoothTransition.le_one ((r - 7 / 8) / (3 / 32))
  have hpi := Real.pi_pos
  unfold spOutA_theta; constructor <;> nlinarith

lemma spOutA_sin_theta_sub_pos {r β : ℝ} (hβ : |β| ≤ 1 / 8) :
    0 < Real.sin (spOutA_theta r - β) := by
  obtain ⟨hlo, hhi⟩ := spOutA_theta_bounds r
  have hβ' := abs_le.mp hβ
  have hpi := Real.two_le_pi
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-! ### Smoothness, Inner/Boundary Agreement & Outward Clearances -/

lemma contDiff_spOutA_R1 (ε : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => spOutA_R1 ε p.1 p.2) := by
  unfold spOutA_R1
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => spOutA_tau1 p.1) := contDiff_spOutA_tau1.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos p.2 - Real.sin p.2) :=
    (Real.contDiff_cos.comp contDiff_snd).sub (Real.contDiff_sin.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => spOutA_s2 p.1) := contDiff_spOutA_s2.comp contDiff_fst
  have h4 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => spOutA_rhoEff ε p.1) :=
    (contDiff_spOutA_rhoEff ε).comp contDiff_fst
  have h5 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos (spOutA_theta p.1 - p.2)) :=
    Real.contDiff_cos.comp ((contDiff_spOutA_theta.comp contDiff_fst).sub contDiff_snd)
  exact ((contDiff_const.sub h1).mul (contDiff_fst.mul (contDiff_const.add (contDiff_const.mul h2)))).add
    (h1.mul (h3.mul (contDiff_const.add (h4.mul h5))))

lemma contDiff_spOutA_R2 (ε : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => spOutA_R2 ε p.1 p.2) :=
  contDiff_const.add (((contDiff_spOutA_rhoEff ε).comp contDiff_fst).mul
    (Real.contDiff_sin.comp ((contDiff_spOutA_theta.comp contDiff_fst).sub contDiff_snd)))

lemma spOutA_R1Hat_eq_inner (ε : ℝ) {r : ℝ} (hr : r ≤ 13 / 16) (β : ℝ) :
    spOutA_R1Hat ε r β = 1 + (1 / 64) * (Real.cos β - Real.sin β) := by
  unfold spOutA_R1Hat
  split_ifs with h
  · rfl
  · push Not at h
    unfold spOutA_R1
    rw [spOutA_tau1_zero hr, sub_zero, one_mul, zero_mul, add_zero, mul_div_cancel_left₀ _ (by linarith)]

lemma spOutA_R1Hat_mul (ε : ℝ) (r β : ℝ) : spOutA_R1Hat ε r β * r = spOutA_R1 ε r β := by
  unfold spOutA_R1Hat
  split_ifs with h
  · unfold spOutA_R1
    rw [spOutA_tau1_zero (by linarith : r ≤ 13 / 16)]; ring
  · exact div_mul_cancel₀ _ (by linarith)

lemma contDiff_spOutA_R1Hat (ε : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => spOutA_R1Hat ε p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨r, β⟩
  by_cases hr : r < 13 / 16
  · have hev : (fun p : ℝ × ℝ => spOutA_R1Hat ε p.1 p.2) =ᶠ[𝓝 (r, β)]
        fun p : ℝ × ℝ => 1 + (1 / 64) * (Real.cos p.2 - Real.sin p.2) := by
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hr] with p hp
      exact spOutA_R1Hat_eq_inner ε hp.le p.2
    exact (contDiff_const.add (contDiff_const.mul
      ((Real.contDiff_cos.comp contDiff_snd).sub (Real.contDiff_sin.comp contDiff_snd)))).contDiffAt.congr_of_eventuallyEq hev
  · push Not at hr
    have hev : (fun p : ℝ × ℝ => spOutA_R1Hat ε p.1 p.2) =ᶠ[𝓝 (r, β)]
        fun p : ℝ × ℝ => spOutA_R1 ε p.1 p.2 / p.1 := by
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds (by linarith : (1 / 2 : ℝ) < r)] with p hp
      have hp' : (1 / 2 : ℝ) < p.1 := hp
      simp only [spOutA_R1Hat, not_le.mpr hp', ↓reduceIte]
    exact ((contDiff_spOutA_R1 ε).contDiffAt.div contDiffAt_fst (by change r ≠ 0; linarith)).congr_of_eventuallyEq hev

private lemma contDiff_spOutA_ext_R1Hat (ε : ℝ) :
    ContDiff ℝ ∞ (fun z : Euc4 => spOutA_R1Hat ε ‖euc4FstCLM z‖ ((euc4SndCLM z) 1 / 8)) := by
  have hβ_cd : ContDiff ℝ ∞ (fun q : Euc4 => (euc4SndCLM q) 1 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hz : ‖euc4FstCLM z‖ < 1 / 2
  · have hev : (fun q : Euc4 => spOutA_R1Hat ε ‖euc4FstCLM q‖ ((euc4SndCLM q) 1 / 8)) =ᶠ[𝓝 z]
        fun q : Euc4 => 1 + (1 / 64) * (Real.cos ((euc4SndCLM q) 1 / 8) - Real.sin ((euc4SndCLM q) 1 / 8)) := by
      filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hz] with q hq
      exact spOutA_R1Hat_eq_inner ε (by linarith : ‖euc4FstCLM q‖ ≤ 13 / 16) _
    exact (contDiff_const.add (contDiff_const.mul
      ((Real.contDiff_cos.comp hβ_cd).sub (Real.contDiff_sin.comp hβ_cd)))).contDiffAt.congr_of_eventuallyEq hev
  · push Not at hz
    have hnorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖) z :=
      (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by linarith))).comp z euc4FstCLM.contDiff.contDiffAt
    exact (contDiff_spOutA_R1Hat ε).contDiffAt.comp z (hnorm_cd.prodMk hβ_cd.contDiffAt)

private lemma contDiff_spOutA_ext_R2 (ε : ℝ) :
    ContDiff ℝ ∞ (fun z : Euc4 => spOutA_R2 ε ‖euc4FstCLM z‖ ((euc4SndCLM z) 1 / 8)) := by
  have hβ_cd : ContDiff ℝ ∞ (fun q : Euc4 => (euc4SndCLM q) 1 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hz : ‖euc4FstCLM z‖ < 1 / 2
  · have hev : (fun q : Euc4 => spOutA_R2 ε ‖euc4FstCLM q‖ ((euc4SndCLM q) 1 / 8)) =ᶠ[𝓝 z]
        fun q : Euc4 => 1 + (1 / 64) * (Real.cos ((euc4SndCLM q) 1 / 8) + Real.sin ((euc4SndCLM q) 1 / 8)) := by
      filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hz] with q hq
      unfold spOutA_R2
      rw [spOutA_rhoEff_le_25_32 ε (by linarith), spOutA_theta_eq_3pi4 (by linarith), spOutA_sin_3pi4_sub]
      have hsq : Real.sqrt 2 ≠ 0 := by linarith [spOutA_sqrt2_bounds.1]
      field_simp [hsq]
    exact (contDiff_const.add (contDiff_const.mul
      ((Real.contDiff_cos.comp hβ_cd).add (Real.contDiff_sin.comp hβ_cd)))).contDiffAt.congr_of_eventuallyEq hev
  · push Not at hz
    have hnorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖) z :=
      (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by linarith))).comp z euc4FstCLM.contDiff.contDiffAt
    have hrho := (contDiff_spOutA_rhoEff ε).contDiffAt.comp z hnorm_cd
    have hth := contDiff_spOutA_theta.contDiffAt.comp z hnorm_cd
    have hsin := Real.contDiff_sin.contDiffAt.comp z (hth.sub hβ_cd.contDiffAt)
    exact contDiffAt_const.add (hrho.mul hsin)

lemma contDiff_spOutA_ext (ε : ℝ) : ContDiff ℝ ∞ (spOutA_ext ε) := by
  have hfst : ContDiff ℝ ∞ (fun z : Euc4 =>
      spOutA_R1Hat ε ‖euc4FstCLM z‖ ((euc4SndCLM z) 1 / 8) • swarmDiskShift2D (-euc4FstCLM z)) :=
    (contDiff_spOutA_ext_R1Hat ε).smul (contDiff_swarmDiskShift2D.comp euc4FstCLM.contDiff.neg)
  have hsnd : ContDiff ℝ ∞ (fun z : Euc4 =>
      spOutA_R2 ε ‖euc4FstCLM z‖ ((euc4SndCLM z) 1 / 8) •
        rotAngle2D (swarmShiftAngle ((euc4SndCLM z) 0 / 8)) torusBaseE0) := by
    have hα : ContDiff ℝ ∞ (fun z : Euc4 => swarmShiftAngle ((euc4SndCLM z) 0 / 8)) :=
      contDiff_swarmShiftAngle.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8)
    have hrot : ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D (swarmShiftAngle ((euc4SndCLM z) 0 / 8)) torusBaseE0) := by
      have heq : (fun z : Euc4 => rotAngle2D (swarmShiftAngle ((euc4SndCLM z) 0 / 8)) torusBaseE0) =
          fun z => (EuclideanSpace.equiv (Fin 2) ℝ).symm
            ![Real.cos (swarmShiftAngle ((euc4SndCLM z) 0 / 8)),
              Real.sin (swarmShiftAngle ((euc4SndCLM z) 0 / 8))] := by
        funext z; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
      rw [heq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact Real.contDiff_cos.comp hα
      · exact Real.contDiff_sin.comp hα
    exact (contDiff_spOutA_ext_R2 ε).smul hrot
  exact contDiff_euc2ProdToEuc4.comp (hfst.prodMk hsnd)

/-- Linear involution flipping the second normal coordinate `(w₀, w₁) ↦ (w₀, -w₁)`. -/
def spOutA_flipW1 (w : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![w 0, -w 1]

lemma spOutA_flipW1_norm (w : Euc 2) : ‖spOutA_flipW1 w‖ = ‖w‖ := by
  have hsq : ‖spOutA_flipW1 w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [spOutA_flipW1]
  nlinarith [norm_nonneg (spOutA_flipW1 w), norm_nonneg w]

lemma spOutA_flipW1_zero : spOutA_flipW1 0 = 0 := by
  ext i; fin_cases i <;> simp [spOutA_flipW1]

lemma spOutA_flipW1_invol (w : Euc 2) : spOutA_flipW1 (spOutA_flipW1 w) = w := by
  ext i; fin_cases i <;> simp [spOutA_flipW1]

/-- **Exact Inner Overlap**: on `{‖u‖ ≤ 25/32}`, `spOutA_ext ε (u, w) = swarmMeridianAExt (u, (w₀, -w₁))`! -/
lemma spOutA_ext_eq_inner (ε : ℝ) {z : Euc4} (hz : ‖euc4FstCLM z‖ ≤ 25 / 32) :
    spOutA_ext ε z =
      swarmMeridianAExt (euc2ProdToEuc4 (euc4FstCLM z, spOutA_flipW1 (euc4SndCLM z))) := by
  have hsq : Real.sqrt 2 ≠ 0 := by linarith [spOutA_sqrt2_bounds.1]
  have hz1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 25 / 32 := hz
  have hc1 : spOutA_R1Hat ε ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1 / 8) =
      1 + (Real.cos (-((euc4ToEuc2Prod z).2 1) / 8) + Real.sin (-((euc4ToEuc2Prod z).2 1) / 8)) / 64 := by
    rw [spOutA_R1Hat_eq_inner ε (by linarith), neg_div, Real.cos_neg, Real.sin_neg]; ring
  have hc2 : spOutA_R2 ε ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1 / 8) =
      1 + (Real.cos (-((euc4ToEuc2Prod z).2 1) / 8) - Real.sin (-((euc4ToEuc2Prod z).2 1) / 8)) / 64 := by
    unfold spOutA_R2
    rw [spOutA_rhoEff_le_25_32 ε hz1, spOutA_theta_eq_3pi4 (by linarith), spOutA_sin_3pi4_sub,
      neg_div, Real.cos_neg, Real.sin_neg]
    field_simp [hsq]; ring
  unfold spOutA_ext swarmMeridianAExt
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, spOutA_flipW1, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hc1, hc2]

/-- **Exact Boundary Agreement**: on `‖u‖ = 1`, `spOutA_ext ε` agrees identically with `swarmMeridianAExt`! -/
lemma spOutA_ext_eq_boundary (ε : ℝ) {z : Euc4} (hz : ‖euc4FstCLM z‖ = 1) :
    spOutA_ext ε z = swarmMeridianAExt z := by
  have hsq : Real.sqrt 2 ≠ 0 := by linarith [spOutA_sqrt2_bounds.1]
  have hc1 : spOutA_R1Hat ε 1 ((euc4SndCLM z) 1 / 8) =
      1 + (Real.cos ((euc4SndCLM z) 1 / 8) + Real.sin ((euc4SndCLM z) 1 / 8)) / 64 := by
    unfold spOutA_R1Hat spOutA_R1
    simp only [show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, div_one,
      spOutA_tau1_one (by norm_num : (27 / 32 : ℝ) ≤ 1), sub_self, zero_mul, zero_add, one_mul,
      spOutA_s2_eq_one (by norm_num : (7 / 8 : ℝ) ≤ 1), spOutA_rhoEff_at_one ε,
      spOutA_theta_eq_pi4 (by norm_num : (31 / 32 : ℝ) ≤ 1), spOutA_cos_pi4_sub]
    field_simp [hsq]
  have hc2 : spOutA_R2 ε 1 ((euc4SndCLM z) 1 / 8) =
      1 + (Real.cos ((euc4SndCLM z) 1 / 8) - Real.sin ((euc4SndCLM z) 1 / 8)) / 64 := by
    unfold spOutA_R2
    rw [spOutA_rhoEff_at_one ε, spOutA_theta_eq_pi4 (by norm_num : (31 / 32 : ℝ) ≤ 1), spOutA_sin_pi4_sub]
    field_simp [hsq]
  unfold spOutA_ext swarmMeridianAExt
  simp only [hz, hc1, hc2]

lemma spOutA_R1_R2_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    {r β : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hβ : |β| ≤ 1 / 8) :
    0 ≤ spOutA_R1 ε r β ∧ 1 < spOutA_R2 ε r β ∧ spOutA_R2 ε r β < 5 / 4 ∧ spOutA_R1 ε r β < 5 / 4 := by
  obtain ⟨hρlo, hρhi⟩ := spOutA_rhoEff_bounds hε0 hr1
  obtain ⟨hτ0, hτ1⟩ := spOutA_tau1_bounds r
  have hρpos : 0 < spOutA_rhoEff ε r := lt_of_lt_of_le (by positivity) hρlo
  have hρlt : spOutA_rhoEff ε r < 1 / 16 := by linarith [spOutA_sqrt2_bounds.2]
  have hsin := spOutA_sin_theta_sub_pos (r := r) hβ
  have hcos_le : |Real.cos (spOutA_theta r - β)| ≤ 1 := Real.abs_cos_le_one _
  have hsin_le : Real.sin (spOutA_theta r - β) ≤ 1 := Real.sin_le_one _
  obtain ⟨hcs_lo, hcs_hi⟩ := spOutA_cos_sub_sin_bounds hβ
  have hR2_gt : 1 < spOutA_R2 ε r β := by unfold spOutA_R2; nlinarith
  have hR2_lt : spOutA_R2 ε r β < 5 / 4 := by unfold spOutA_R2; nlinarith
  have hterm1_nn : 0 ≤ r * (1 + (1 / 64) * (Real.cos β - Real.sin β)) := by nlinarith
  have hterm1_lt : r * (1 + (1 / 64) * (Real.cos β - Real.sin β)) < 5 / 4 := by nlinarith
  have hR1_bounds : 0 ≤ spOutA_R1 ε r β ∧ spOutA_R1 ε r β < 5 / 4 := by
    by_cases h13 : r ≤ 13 / 16
    · unfold spOutA_R1; rw [spOutA_tau1_zero h13]; constructor <;> linarith
    · push Not at h13
      obtain ⟨hs0, hs1⟩ := spOutA_s2_bounds h13.le
      have hfac_lo : 0 < 1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β) := by
        nlinarith [(abs_le.mp hcos_le).1]
      have hfac_hi : 1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β) < 5 / 4 := by
        nlinarith [(abs_le.mp hcos_le).2]
      have hterm2_nn : 0 ≤ spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) := by nlinarith
      have hterm2_lt : spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) < 5 / 4 := by nlinarith
      unfold spOutA_R1
      refine ⟨by nlinarith, ?_⟩
      have h1 : (1 - spOutA_tau1 r) * (r * (1 + 1 / 64 * (Real.cos β - Real.sin β))) ≤
          (1 - spOutA_tau1 r) * (5 / 4) := by nlinarith
      by_cases hτ : spOutA_tau1 r = 0
      · rw [hτ]; linarith
      · have hτp : 0 < spOutA_tau1 r := lt_of_le_of_ne hτ0 (Ne.symm hτ)
        have h2s : spOutA_tau1 r * (spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β))) <
            spOutA_tau1 r * (5 / 4) := mul_lt_mul_of_pos_left hterm2_lt hτp
        linarith
  exact ⟨hR1_bounds.1, hR2_gt, hR2_lt, hR1_bounds.2⟩

lemma spOutA_ext_norms {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128) (p : StandardHandle) :
    ‖euc4FstCLM (spOutA_ext ε (handleToEuc4 p))‖ = spOutA_R1 ε ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) ∧
    ‖euc4SndCLM (spOutA_ext ε (handleToEuc4 p))‖ = spOutA_R2 ε ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) := by
  have hr1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hβ : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  obtain ⟨hR1nn, hR2gt, _, _⟩ := spOutA_R1_R2_pos hε0 hε1 (norm_nonneg _) hr1 hβ
  have hHat_nn : 0 ≤ spOutA_R1Hat ε ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) := by
    unfold spOutA_R1Hat
    split_ifs with h
    · linarith [(spOutA_cos_sub_sin_bounds hβ).1]
    · exact div_nonneg hR1nn (by linarith)
  have h1 : euc4FstCLM (spOutA_ext ε (handleToEuc4 p)) =
      spOutA_R1Hat ε ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) • swarmDiskShift2D (-(p.1 : Euc 2)) := by
    simp [spOutA_ext, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have h2 : euc4SndCLM (spOutA_ext ε (handleToEuc4 p)) =
      spOutA_R2 ε ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) •
        rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0 := by
    simp [spOutA_ext, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  constructor
  · rw [h1, norm_smul, norm_swarmDiskShift2D, norm_neg, Real.norm_of_nonneg hHat_nn, spOutA_R1Hat_mul]
  · rw [h2, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one, Real.norm_of_nonneg (by linarith)]

/-- **Strict Outward-Bend Inequality**: for EVERY `p : StandardHandle` with `‖p.1‖ < 1`,
`spOutA_ext ε` lies STRICTLY OUTSIDE `(R₁ - 1)² + (R₂ - 1)² ≤ 2 / 64²`! -/
theorem spOutA_ext_open_norm_sq_gt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ < 1) :
    2 / 64 ^ 2 <
      (‖euc4FstCLM (spOutA_ext ε (handleToEuc4 p))‖ - 1) ^ 2 +
      (‖euc4SndCLM (spOutA_ext ε (handleToEuc4 p))‖ - 1) ^ 2 := by
  obtain ⟨hN1, hN2⟩ := spOutA_ext_norms hε0 hε1 p
  rw [hN1, hN2]
  set r := ‖(p.1 : Euc 2)‖
  set β := (p.2 : Euc 2) 1 / 8
  have hr0 : 0 ≤ r := norm_nonneg _
  have hβ : |β| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  obtain ⟨hcs_lo, hcs_hi⟩ := spOutA_cos_sub_sin_bounds hβ
  by_cases h27 : r ≤ 27 / 32
  · have hR1_le : spOutA_R1 ε r β ≤ 19 / 20 := by
      by_cases h13 : r ≤ 13 / 16
      · unfold spOutA_R1; rw [spOutA_tau1_zero h13]; nlinarith
      · push Not at h13
        obtain ⟨hτ0, hτ1⟩ := spOutA_tau1_bounds r
        have h1 : r * (1 + (1 / 64) * (Real.cos β - Real.sin β)) ≤ 19 / 20 := by nlinarith
        have hcos_neg : Real.cos (spOutA_theta r - β) < 0 := by
          rw [spOutA_theta_eq_3pi4 (by linarith), spOutA_cos_3pi4_sub]
          exact div_neg_of_neg_of_pos (by linarith) (by linarith [spOutA_sqrt2_bounds.1])
        have hρpos : 0 < spOutA_rhoEff ε r := lt_of_lt_of_le (by positivity) (spOutA_rhoEff_bounds hε0 hp.le).1
        have ha_le : spOutA_s2 r ≤ 19 / 20 := by rw [spOutA_s2_eq_a h27]; unfold spOutA_a; linarith
        have ha_nn : 0 ≤ spOutA_s2 r := by rw [spOutA_s2_eq_a h27]; unfold spOutA_a; linarith
        have hfac_le : 1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β) ≤ 1 := by nlinarith
        have h2 : spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) ≤ 19 / 20 := by nlinarith
        unfold spOutA_R1; nlinarith
    nlinarith [sq_nonneg (spOutA_R2 ε r β - 1)]
  · push Not at h27
    have hρgt : Real.sqrt 2 / 64 < spOutA_rhoEff ε r := spOutA_rhoEff_gt_at_lt_one hε0 (by linarith) hp
    have hρsq : 2 / 64 ^ 2 < spOutA_rhoEff ε r ^ 2 := by
      have hsq2 : (Real.sqrt 2 / 64) ^ 2 = 2 / 64 ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [hsq2, show (0 : ℝ) ≤ Real.sqrt 2 / 64 by positivity]
    by_cases h78 : r ≤ 7 / 8
    · have hcos_neg : Real.cos (spOutA_theta r - β) < 0 := by
        rw [spOutA_theta_eq_3pi4 h78, spOutA_cos_3pi4_sub]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith [spOutA_sqrt2_bounds.1])
      obtain ⟨hs0, hs1⟩ := spOutA_s2_bounds (r := r) (by linarith)
      have hR1_eq : spOutA_R1 ε r β = spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) := by
        unfold spOutA_R1; rw [spOutA_tau1_one h27.le]; ring
      have hρpos : 0 < spOutA_rhoEff ε r := lt_trans (by positivity) hρgt
      have hfac_pos : 0 < 1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β) := by
        have hρhi := (spOutA_rhoEff_bounds hε0 hp.le).2
        have hρlt : spOutA_rhoEff ε r < 1 / 16 := by linarith [spOutA_sqrt2_bounds.2]
        nlinarith [(abs_le.mp (Real.abs_cos_le_one (spOutA_theta r - β))).1]
      have hR1_le : spOutA_R1 ε r β ≤ 1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β) := by
        rw [hR1_eq]; nlinarith
      have hrc_neg : spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β) < 0 := mul_neg_of_pos_of_neg hρpos hcos_neg
      have hsq_ge : (spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) ^ 2 ≤ (spOutA_R1 ε r β - 1) ^ 2 := by
        nlinarith
      have hpyth : (spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) ^ 2 +
          (spOutA_R2 ε r β - 1) ^ 2 = spOutA_rhoEff ε r ^ 2 := by
        unfold spOutA_R2
        have hcs := Real.cos_sq_add_sin_sq (spOutA_theta r - β)
        nlinarith
      linarith
    · push Not at h78
      have hR1_eq : spOutA_R1 ε r β = 1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β) := by
        unfold spOutA_R1; rw [spOutA_tau1_one h27.le, spOutA_s2_eq_one h78.le]; ring
      have hpyth : (spOutA_R1 ε r β - 1) ^ 2 + (spOutA_R2 ε r β - 1) ^ 2 = spOutA_rhoEff ε r ^ 2 := by
        rw [hR1_eq]; unfold spOutA_R2
        have hcs := Real.cos_sq_add_sin_sq (spOutA_theta r - β)
        nlinarith
      linarith

lemma spOutA_ext_mem_ball2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128) (p : StandardHandle) :
    spOutA_ext ε (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) 2 := by
  rw [mem_ball_zero_iff]
  obtain ⟨hN1, hN2⟩ := spOutA_ext_norms hε0 hε1 p
  have hβ : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  obtain ⟨hR1nn, hR2gt, hR2lt, hR1lt⟩ := spOutA_R1_R2_pos hε0 hε1 (norm_nonneg _) (mem_closedBall_zero_iff.mp p.1.2) hβ
  have hsq : ‖spOutA_ext ε (handleToEuc4 p)‖ ^ 2 =
      ‖euc4FstCLM (spOutA_ext ε (handleToEuc4 p))‖ ^ 2 +
      ‖euc4SndCLM (spOutA_ext ε (handleToEuc4 p))‖ ^ 2 := by
    have heq := euc2ProdToEuc4_euc4ToEuc2Prod (spOutA_ext ε (handleToEuc4 p))
    conv_lhs => rw [← heq]
    exact spOutA_euc4_norm_sq _ _
  rw [hN1, hN2] at hsq
  nlinarith [norm_nonneg (spOutA_ext ε (handleToEuc4 p))]

lemma spOutA_ext_snd_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128) (p : StandardHandle) :
    0 < (spOutA_ext ε (handleToEuc4 p)) 2 ∧ 0 < (spOutA_ext ε (handleToEuc4 p)) 3 := by
  have hβ : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hR2_pos : 0 < spOutA_R2 ε ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) :=
    lt_trans zero_lt_one (spOutA_R1_R2_pos hε0 hε1 (norm_nonneg _) (mem_closedBall_zero_iff.mp p.1.2) hβ).2.1
  have hα0 : |(p.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcos := cos_swarmShiftAngle_pos_of_abs_le hα0
  have hsin := sin_swarmShiftAngle_pos_of_abs_le hα0
  have hfst : euc4FstCLM (handleToEuc4 p) = p.1.1 := by
    simp [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hsnd : euc4SndCLM (handleToEuc4 p) = p.2.1 := by
    simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  constructor
  · have h2 : (spOutA_ext ε (handleToEuc4 p)) 2 =
        spOutA_R2 ε ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) * Real.cos (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
      unfold spOutA_ext; dsimp only; rw [hfst, hsnd]
      simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
    rw [h2]; exact mul_pos hR2_pos hcos
  · have h3 : (spOutA_ext ε (handleToEuc4 p)) 3 =
        spOutA_R2 ε ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) * Real.sin (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
      unfold spOutA_ext; dsimp only; rw [hfst, hsnd]
      simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
    rw [h3]; exact mul_pos hR2_pos hsin

end SpliceScalarProfiles

#print axioms spOutA_ext_open_norm_sq_gt

end Poincare4DModern.Core
