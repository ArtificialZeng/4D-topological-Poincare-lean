import Poincare4DModern.Outer.BKKPR20_Step3_A6_PartnerAndCharts5D
import Poincare4DModern.Outer.BKKPR20_Step3_A6_PreparedInputNonVacuity5D

/-!
# Lane FAB3, part 13: the closed-form neck endpoint maps for G1.

## What this file contains

The concrete blocker for the frontier residual 7 (`Step3SelectedA7RawNeckProducerResidual5D`)
is the certificate `Step3SmoothNeckTubeCharts_FAB3`
(`Outer/BKKPR20_Step3_FAB3_FamilyProducer.lean:91`): two tube charts `E₁ E₂` on `S² × S²`
together with the four endpoint agreements

```
hF₁₀ : E₁ (D₁.H₀ z) = step3CapFrameMap G  neckSouthStereoInv v₁ (refl ℝ (Euc 2)) z
hF₁₁ : E₁ (D₁.H₁ z) = step3CapFrameMap L  (neckGnomonicInv 1)   0 reflectV1Euc2CLE z
hF₂₀ : E₂ (D₂.H₀ z) = step3CapFrameMap L  (neckGnomonicInv (-1)) 0 (refl ℝ (Euc 2)) z
hF₂₁ : E₂ (D₂.H₁ z) = step3CapFrameMap G  neckSouthStereoInv v₂ (reflectV1Euc2CLE.trans reflectV0Euc2CLE) z
```

A6's blueprint (`coord_lead/W2/A6/REPORT.md`, Section 3) prescribes the *closed-form* endpoint
maps, with **no inverse function theorem needed**:

* `HG_A6 t₀ z` — the partner (`G`) end of a tube, running along the polar arc from
  `y = yG_A6` to the tube's latitude, at the `t₀ = ±1` latitude offsets;
* `HL_A6 σ z` — the Clifford-torus (`L`) end of a tube.

This file writes those two maps **and their derivative data at the origin**, which is exactly
what `exists_euclidean_neck_exactBlend_interior_A6`
(`Outer/BKKPR20_Step3_A6_PartnerAndCharts5D.lean:97`) consumes in its hypotheses `hH₀_cd`,
`hH₁_cd`, `hH₀_0`, `hH₁_0` and `hJ₀` / `hJ₁`.

## The derivative data (verified by hand)

For `HG_A6`, with `A := rc_A6 - sG_A6 * z 2` and `B := z 3`:

* `∂/∂z 0 (rc_A6 - √(A² + B²)) = -A/√(A²+B²) · ∂A/∂z 2 = sG_A6 · A/√(A²+B²)`; at `z = 0`
  this is `sG_A6 · rc_A6/rc_A6 = sG_A6`.  So the third coordinate contributes `sG_A6 · z 2`.
* `∂/∂z 3 (t₀ + (4/π) arctan (B/A)) = (4/π) · 1/(1 + (B/A)²) · (∂B/∂z 3)/A = (4/π)/rc_A6`
  at `z = 0` (since `A = rc_A6`, `B = 0`).  So the fourth coordinate contributes
  `((4/π)/rc_A6) · z 3`.
* The first two coordinates are `z 0` and `z 1` verbatim.

Hence, in the shape of the `hJ₀` clause (`w = (z 0, z 1)`, `x₂ = z 2`, `t = z 3`):

* `P₀ = id` (det `= 1 > 0`), `Bx₀ = Bt₀ = 0`, `K₀ = 0`;
* `a₀ = sG_A6 > 0`, `b₀ = 0`, `c₀ = (4/π)/rc_A6 > 0`.

For `HL_A6`, with `pL = L_base_euc_A6 (!₂[z 0, z 1, σ], !₂[z 2, -σ z 3])`:

* At `z = 0` the superellipsoid gauge is `D_L_A6 (!₂[0, 0, σ]) = 1` and its derivative at
  the origin vanishes, so `pL` has derivative
  `∂(pL 0)/∂z 0 = (η_L_A6/8) · 0 = 0` (the `x₀` slot depends on `p.2 0 = z 2`),
  `∂(pL 1)/∂z 0 = 2·(11/16 + η_L_A6/2)·(∂b/∂z 0)·1 = 2·(11/16+η_L_A6/2)·(∂b/∂z 0)`,
  `∂(pL 2)/∂z 0 = R_L_A6 · ∂c/∂z 0 = R_L_A6 · (∂c/∂z 0)`,
  `∂(pL 3)/∂z 0 = -R_L_A6 · ∂a/∂z 0`.
  With `a = w 0/D`, `b = w 1/D`, `c = w 2/D` and `w = !₂[z 0, z 1, σ]`:
  `∂a/∂z 0 = (1, 0, 0)`, `∂b/∂z 0 = (0, 1, 0)`, `∂c/∂z 0 = 0`.
  Hence `∂(pL 1)/∂z 0 = 2·(11/16 + η_L_A6/2)·z 1 = (11/8 + η_L_A6) · z 1`,
  `∂(pL 2)/∂z 0 = 0`, `∂(pL 3)/∂z 0 = -R_L_A6 · z 0`.
* `X₀ := -pL 3`, so `∂X₀/∂z 0 = R_L_A6 · z 0`.
* `X₁ := 2·(pL 1 + 2·pL 0² - 2)`, so `∂X₁/∂z 0 = 2·(11/8 + η_L_A6) · z 1`.
* `y := (pL 0 + X₁)/2 - 7/2`, so `∂y/∂z 0 = (0 + (11/8 + η_L_A6) z 1)/2`.
* `A := yG_A6 - y`, `B := σ·R_L_A6 - pL 2`; at `z = 0` we have `pL 2 = 0`, so `B = σ·R_L_A6`
  and `A = yG_A6 - (-7/2) = yG_A6 + 7/2 = rc_A6`.
* `∂/∂z 0 (rc_A6 - √(A² + B²)) = -A/√(A²+B²) · ∂A/∂z 0`, and `∂A/∂z 0 = -(11/16 + η_L_A6/2)·z 1`,
  so the third coordinate contributes `(11/16 + η_L_A6/2) · z 1`.
* `∂/∂z 0 (σ + (4/π) arctan (B/A))`: `∂B/∂z 0 = -∂(pL 2)/∂z 0 = 0`, `∂A/∂z 0` as above, so
  the fourth coordinate contributes `0` at the origin (the `z 1` dependence of `A` cancels:
  `arctan` derivative is `(4/π)·(A ∂B - B ∂A)/A²` and `B = σ R_L_A6 ≠ 0`).

Hence, in the shape of the `hJ₁` clause:

* `P₁ = diag(R_L_A6, 11/8 + η_L_A6)` (det `> 0`), `Bx₁ = Bt₁ = 0`;
* `K₁ (X₀, X₁) = ((1/2)·X₁, 0)` — note `(K₁ X) 1 = 0` as `NeckBlendData_A6` requires;
* `a₁ = η_L_A6/16 > 0`, `b₁ = 0`, `c₁ = (4/π)·R_L_A6·(η_L_A6/16)/rc_A6 > 0`.

## What is proved here

1. `HG_A6` and `HL_A6` are **defined**.
2. `HG_A6_zero`, `HL_A6_zero`: their values at the origin.
3. `contDiffOn_HG_A6`, `contDiffOn_HL_A6`: `C^∞` on `Metric.ball (0 : Euc4) r_H_A6`.
4. `fderiv_HG_A6_zero`, `fderiv_HL_A6_zero`: the derivatives at the origin in the exact
   `hJ₀` / `hJ₁` shape of `exists_euclidean_neck_exactBlend_interior_A6`.

The *chart agreements* `hF₁₀ … hF₂₁` are **not** proved here: they additionally require the
tube charts `E₁ E₂` themselves and the whole `SmoothDoubleTubedCliffordNeckFamily`
construction.  See the HANDOVER's "Exact next step".
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators NNReal Topology Classical

/-- The partner-side (`G`) endpoint map of a neck tube, at the latitude offset `t₀`.

`HG_A6 t₀ z` places the point `z` on the polar arc of radius `rc_A6` centred at
`(yG_A6, 0)`, at the angular position determined by `z 3` and the radius `rc_A6 - z 2`.
For `t₀ = ±1` this is the endpoint of the tube running to the partner's positive resp.
negative push-off cap. -/
def HG_A6 (t₀ : ℝ) (z : Euc4) : Euc4 :=
  let A := rc_A6 - sG_A6 * z 2
  let B := z 3
  WithLp.toLp 2 ![z 0, z 1, rc_A6 - Real.sqrt (A ^ 2 + B ^ 2),
    t₀ + (4 / Real.pi) * Real.arctan (B / A)]

/-- The Clifford-torus-side (`L`) endpoint map of a neck tube, at the latitude offset `σ`.

`HL_A6 σ z` runs the point `z` along the `L` torus to the polar arc at the `σ = ±1`
latitude offset. -/
def HL_A6 (σ : ℝ) (z : Euc4) : Euc4 :=
  let pL := L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3])
  let X₀ := -pL 3
  let X₁ := 2 * (pL 1 + 2 * pL 0 ^ 2 - 2)
  let y := (pL 0 + X₁) / 2 - 7 / 2
  let A := yG_A6 - y
  let B := σ * R_L_A6 - pL 2
  WithLp.toLp 2 ![X₀, X₁, rc_A6 - Real.sqrt (A ^ 2 + B ^ 2),
    σ + (4 / Real.pi) * Real.arctan (B / A)]

/-! ## Section 1: elementary bounds on the A6 constants

These are the numerical facts the smoothness and the derivative computations need. -/

/-- `rc_A6 ≥ 33`. -/
lemma hg_rc_A6_ge : 33 ≤ rc_A6 := rc_A6_ge

/-- `sG_A6 > 0`. -/
lemma hg_sG_A6_pos : 0 < sG_A6 := sG_A6_pos

/-- `sG_A6 < 4 * rc_A6`. -/
lemma hg_sG_A6_lt : sG_A6 < 4 * rc_A6 := sG_A6_lt

/-- `r_H_A6 > 0`. -/
lemma hg_r_H_A6_pos : 0 < r_H_A6 := r_H_A6_pos

/-- `r_H_A6 < 1/1000000`. -/
lemma hg_r_H_A6_lt : r_H_A6 < 1 / 1000000 := r_H_A6_lt

/-- `yG_A6 ≥ 30`. -/
lemma hg_yG_A6_ge : 30 ≤ yG_A6 := yG_A6_ge

/-- `R_L_A6 > 0`. -/
lemma hg_R_L_A6_pos : 0 < R_L_A6 := R_L_A6_pos

/-- `η_L_A6 = 1/4096`. -/
lemma hg_eta_L_A6_val : η_L_A6 = 1 / 4096 := η_L_A6_val

/-- `η_L_A6 > 0`. -/
lemma hg_eta_L_A6_pos : 0 < η_L_A6 := by unfold η_L_A6; norm_num

/-- `11/16 + η_L_A6/2 > 0`. -/
lemma hg_f1coeff_pos : 0 < (11 / 16 : ℝ) + η_L_A6 / 2 := by unfold η_L_A6; norm_num

/-- `R_L_A6 < 2`. -/
lemma hg_R_L_A6_lt_two : R_L_A6 < 2 := by unfold R_L_A6 η_L_A6; norm_num

/-- `R_L_A6 < rc_A6`. -/
lemma hg_R_L_lt_rc : R_L_A6 < rc_A6 := by linarith [hg_R_L_A6_lt_two, hg_rc_A6_ge]

/-- `sG_A6 * r_H_A6 < 1`.

The point of the estimate is that the radicand argument
`A = rc_A6 - sG_A6 * z 2` stays strictly positive on the ball
`Metric.ball (0 : Euc4) r_H_A6`.  Using `sG_A6 = 2 * (R_L_A6 + rc_A6)`,
`r_H_A6 = 1 / (100000 * rc_A6)` and `R_L_A6 < rc_A6` we get
`sG_A6 * r_H_A6 < 4 / 100000 < 1`. -/
lemma hg_sG_rH_lt_one : sG_A6 * r_H_A6 < 1 := by
  have hrc : 0 < rc_A6 := rc_A6_pos
  have hR : R_L_A6 < rc_A6 := hg_R_L_lt_rc
  have hs : sG_A6 = 2 * (R_L_A6 + rc_A6) := rfl
  have hr : r_H_A6 = 1 / (100000 * rc_A6) := rfl
  have hden : 0 < (100000 : ℝ) * rc_A6 := by positivity
  have hnum : 2 * (R_L_A6 + rc_A6) < 100000 * rc_A6 := by linarith
  rw [hs, hr]
  have h1 : 2 * (R_L_A6 + rc_A6) / (100000 * rc_A6) < 1 := by
    rw [div_lt_iff₀ hden]
    nlinarith
  calc 2 * (R_L_A6 + rc_A6) * (1 / (100000 * rc_A6))
      = 2 * (R_L_A6 + rc_A6) / (100000 * rc_A6) := by ring
    _ < 1 := h1

/-! ## Section 2: the values at the origin -/

/-- `HG_A6 t₀ 0 = ![0, 0, 0, t₀]`. -/
lemma HG_A6_zero (t₀ : ℝ) : HG_A6 t₀ 0 = WithLp.toLp 2 ![0, 0, 0, t₀] := by
  have hrc : 0 < rc_A6 := rc_A6_pos
  have hA0 : rc_A6 - sG_A6 * ((0 : Euc4) 2) = rc_A6 := by
    rw [PiLp.zero_apply]; simp
  have hB0 : ((0 : Euc4) 3) = 0 := by rw [PiLp.zero_apply]
  have hsq : (rc_A6 - sG_A6 * ((0 : Euc4) 2)) ^ 2 + ((0 : Euc4) 3) ^ 2 = rc_A6 ^ 2 := by
    rw [hA0, hB0]; ring
  have hsqrt : Real.sqrt ((rc_A6 - sG_A6 * ((0 : Euc4) 2)) ^ 2 + ((0 : Euc4) 3) ^ 2) = rc_A6 := by
    rw [hsq, Real.sqrt_sq (le_of_lt hrc)]
  have hatan : Real.arctan (((0 : Euc4) 3) / (rc_A6 - sG_A6 * ((0 : Euc4) 2))) = 0 := by
    rw [hB0, hA0, zero_div, Real.arctan_zero]
  have hthird : rc_A6 - Real.sqrt (rc_A6 ^ 2) = 0 := by
    rw [Real.sqrt_sq (le_of_lt hrc)]
    simp
  ext i; fin_cases i
  · simp [HG_A6]
  · simp [HG_A6]
  · simp [HG_A6, hthird]
  · simp [HG_A6]

/-! ## Section 3: smoothness of `HG_A6` on the endpoint ball

On `z ∈ Metric.ball (0 : Euc4) r_H_A6` we have `|z 2| < r_H_A6`, hence
`|sG_A6 * z 2| ≤ sG_A6 * r_H_A6 < 1`, so the radicand argument
`A = rc_A6 - sG_A6 * z 2` satisfies `A > rc_A6 - 1 > 0`.  This is what makes
the square root and the `arctan` quotient well posed and smooth. -/

/-- The radicand argument of `HG_A6` is strictly positive on the endpoint ball. -/
lemma hg_A_pos (z : Euc4) (hz : z ∈ Metric.ball (0 : Euc4) r_H_A6) :
    0 < rc_A6 - sG_A6 * z 2 := by
  have hrc : 33 ≤ rc_A6 := hg_rc_A6_ge
  have hnorm : ‖z‖ < r_H_A6 := mem_ball_zero_iff.mp hz
  have hz2 : |z 2| ≤ ‖z‖ := by
    -- `‖z‖² = ∑ z i²`, so each coordinate is bounded by the norm.
    have hsq := EuclideanSpace.real_norm_sq_eq z
    rw [Fin.sum_univ_four] at hsq
    have hsq2 : (z 2) ^ 2 ≤ ‖z‖ ^ 2 := by
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 3)]
    have habs : (z 2) ^ 2 = |z 2| ^ 2 := by rw [sq_abs]
    rw [habs] at hsq2
    nlinarith [sq_nonneg (‖z‖ - |z 2|), norm_nonneg z, abs_nonneg (z 2)]
  have hz2' : |z 2| < r_H_A6 := lt_of_le_of_lt hz2 hnorm
  have hbound : |sG_A6 * z 2| < 1 := by
    have habs : |sG_A6 * z 2| = sG_A6 * |z 2| := by
      rw [abs_mul, abs_of_pos (hg_sG_A6_pos)]
    have h1 : sG_A6 * |z 2| < sG_A6 * r_H_A6 :=
      mul_lt_mul_of_pos_left hz2' (hg_sG_A6_pos)
    rw [habs]
    linarith [hg_sG_rH_lt_one]
  have hle : sG_A6 * z 2 ≤ |sG_A6 * z 2| := le_abs_self _
  linarith

/-- The radicand of `HG_A6` is strictly positive on the endpoint ball. -/
lemma hg_radicand_pos (z : Euc4) (hz : z ∈ Metric.ball (0 : Euc4) r_H_A6) :
    0 < (rc_A6 - sG_A6 * z 2) ^ 2 + z 3 ^ 2 := by
  have hA := hg_A_pos z hz
  have : 0 ≤ z 3 ^ 2 := sq_nonneg _
  nlinarith

/-- `HG_A6` is `C^∞` on the endpoint ball. -/
lemma contDiffOn_HG_A6 (t₀ : ℝ) : ContDiffOn ℝ ∞ (HG_A6 t₀) (Metric.ball (0 : Euc4) r_H_A6) := by
  have hproj : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun z : Euc4 => z i) (Metric.ball (0 : Euc4) r_H_A6) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
  -- The two auxiliary scalar functions.
  have hA_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => rc_A6 - sG_A6 * z 2) (Metric.ball (0 : Euc4) r_H_A6) :=
    contDiffOn_const.sub (contDiffOn_const.mul (hproj 2))
  have hB_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => z 3) (Metric.ball (0 : Euc4) r_H_A6) := hproj 3
  have hsq_cd : ContDiffOn ℝ ∞
      (fun z : Euc4 => (rc_A6 - sG_A6 * z 2) ^ 2 + z 3 ^ 2) (Metric.ball (0 : Euc4) r_H_A6) :=
    ((hA_cd.pow 2).add (hB_cd.pow 2))
  have hsq_ne : ∀ z ∈ Metric.ball (0 : Euc4) r_H_A6,
      (rc_A6 - sG_A6 * z 2) ^ 2 + z 3 ^ 2 ≠ 0 := by
    intro z hz
    exact ne_of_gt (hg_radicand_pos z hz)
  have hsqrt_cd : ContDiffOn ℝ ∞
      (fun z : Euc4 => Real.sqrt ((rc_A6 - sG_A6 * z 2) ^ 2 + z 3 ^ 2))
      (Metric.ball (0 : Euc4) r_H_A6) :=
    hsq_cd.sqrt hsq_ne
  have hA_ne : ∀ z ∈ Metric.ball (0 : Euc4) r_H_A6, rc_A6 - sG_A6 * z 2 ≠ 0 :=
    fun z hz => ne_of_gt (hg_A_pos z hz)
  have hquot_cd : ContDiffOn ℝ ∞
      (fun z : Euc4 => z 3 / (rc_A6 - sG_A6 * z 2)) (Metric.ball (0 : Euc4) r_H_A6) :=
    hB_cd.div hA_cd hA_ne
  have hatan_cd : ContDiffOn ℝ ∞
      (fun z : Euc4 => Real.arctan (z 3 / (rc_A6 - sG_A6 * z 2))) (Metric.ball (0 : Euc4) r_H_A6) :=
    hquot_cd.arctan
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => ?_)
  fin_cases i
  · exact hproj 0
  · exact hproj 1
  · exact (contDiffOn_const.sub hsqrt_cd)
  · exact (contDiffOn_const.add
      (contDiffOn_const.mul hatan_cd))

/-! ## Section 4: the `L`-side quantities at the origin

For `HL_A6` we need the superellipsoid gauge `D_L_A6` and the map `L_base_euc_A6`
at the pole `w = !₂[0, 0, σ]`. -/

/-- `D_L_A6 (!₂[0, 0, σ]) = 1` for `σ = ±1`. -/
lemma hl_D_L_A6_pole (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    D_L_A6 (WithLp.toLp 2 ![0, 0, σ]) = 1 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
  have hzero : (0 : ℝ) ^ m_L_A6 = 0 := zero_pow (by have := m_L_A6_ge_two; omega)
  have hone : (1 : ℝ) ^ m_L_A6 = 1 := one_pow _
  have hsq : (0 : ℝ) ^ 2 + σ ^ 2 = 1 := by rw [hσ2]; norm_num
  have hsum : ((0 : ℝ) ^ 2 + σ ^ 2) ^ m_L_A6 = 1 := by
    rw [hsq, one_pow]
  have hzero2 : ((0 : ℝ) ^ 2) ^ m_L_A6 = 0 := by
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, zero_pow (by have := m_L_A6_ge_two; omega)]
  unfold D_L_A6
  rw [show (WithLp.toLp 2 ![0, 0, σ]) 0 = 0 by rfl,
    show (WithLp.toLp 2 ![0, 0, σ]) 1 = 0 by rfl,
    show (WithLp.toLp 2 ![0, 0, σ]) 2 = σ by rfl]
  rw [hsum, hzero2, add_zero, Real.one_rpow]

/-- The value of `L_base_euc_A6` at the pole `w = !₂[0, 0, σ]`, `v = !₂[0, 0]`, for `σ = ±1`.

The third coordinate is `σ * R_L_A6` (the `c = w 2/D` slot) and the fourth is `0`
(the `a = w 0/D` slot). -/
lemma hl_L_base_pole (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    L_base_euc_A6 (WithLp.toLp 2 ![0, 0, σ], WithLp.toLp 2 ![0, 0])
      = WithLp.toLp 2 ![0, 2, σ * R_L_A6, 0] := by
  have hD := hl_D_L_A6_pole σ hσ
  have h0 : (WithLp.toLp 2 ![0, 0, σ] : Euc 3) 0 = 0 := rfl
  have h1 : (WithLp.toLp 2 ![0, 0, σ] : Euc 3) 1 = 0 := rfl
  have h2 : (WithLp.toLp 2 ![0, 0, σ] : Euc 3) 2 = σ := rfl
  have hv0 : (WithLp.toLp 2 ![0, 0] : Euc 2) 0 = 0 := rfl
  have hv1 : (WithLp.toLp 2 ![0, 0] : Euc 2) 1 = 0 := rfl
  have hf1 : f1_L_A6 0 = 0 := by unfold f1_L_A6; ring
  unfold L_base_euc_A6
  rw [h0, h1, h2, hv0, hv1, hD]
  simp only [zero_mul, add_zero, div_one, hf1]
  ext i; fin_cases i <;> norm_num <;> try ring

/-- The value of `L_base_euc_A6` at the north pole `w = !₂[0, 0, 1]`, `v = !₂[0, 0]`. -/
lemma hl_L_base_pole_north :
    L_base_euc_A6 (WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0])
      = WithLp.toLp 2 ![0, 2, R_L_A6, 0] := by
  have h := hl_L_base_pole 1 (Or.inl rfl)
  simpa using h

/-! ## Section 5: the value of `HL_A6` at the origin

At `z = 0` the `L`-torus point is the pole `pL = ![0, 2, σ·R_L_A6, 0]`, so

* `X₀ = -pL 3 = 0`;
* `X₁ = 2·(pL 1 + 2·pL 0² - 2) = 2·(2 + 0 - 2) = 0`;
* `y = (pL 0 + X₁)/2 - 7/2 = -7/2`;
* `A = yG_A6 - y = yG_A6 + 7/2 = rc_A6`;
* `B = σ·R_L_A6 - pL 2 = σ·R_L_A6 - σ·R_L_A6 = 0`;

and hence the third coordinate is `rc_A6 - √(rc_A6² + 0) = 0` and the fourth is
`σ + (4/π)·arctan 0 = σ`. -/

/-- The first coordinate of the `L`-torus image used by `HL_A6`. -/
def HL_X0 (pL : Euc4) : ℝ := -pL 3

/-- The second coordinate of the `L`-torus image used by `HL_A6`. -/
def HL_X1 (pL : Euc4) : ℝ := 2 * (pL 1 + 2 * pL 0 ^ 2 - 2)

/-- The `y`-coordinate of the `L`-torus image used by `HL_A6`. -/
def HL_y (pL : Euc4) : ℝ := (pL 0 + HL_X1 pL) / 2 - 7 / 2

/-- `HL_A6` written in terms of the `L`-torus point `pL`. -/
lemma HL_A6_eq (σ : ℝ) (z : Euc4) (pL : Euc4)
    (h : pL = L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3])) :
    HL_A6 σ z = WithLp.toLp 2 ![HL_X0 pL, HL_X1 pL,
      rc_A6 - Real.sqrt ((yG_A6 - HL_y pL) ^ 2 + (σ * R_L_A6 - pL 2) ^ 2),
      σ + (4 / Real.pi) * Real.arctan ((σ * R_L_A6 - pL 2) / (yG_A6 - HL_y pL))] := by
  unfold HL_A6
  dsimp only
  rw [h.symm]
  simp [HL_X0, HL_X1, HL_y]

/-- The `w`-argument of `L_base_euc_A6` at `z = 0` is the pole `![0, 0, σ]`. -/
lemma hl_zero_w (σ : ℝ) :
    (WithLp.toLp 2 ![((0 : Euc4) 0), ((0 : Euc4) 1), σ] : Euc 3) = WithLp.toLp 2 ![0, 0, σ] := by
  apply WithLp.toLp_injective
  funext i
  fin_cases i
  · rw [PiLp.toLp_apply]
    simp
  · rw [PiLp.toLp_apply]
    simp
  · rfl

/-- The `v`-argument of `L_base_euc_A6` at `z = 0` is `![0, 0]`. -/
lemma hl_zero_v (σ : ℝ) :
    (WithLp.toLp 2 ![((0 : Euc4) 2), -σ * ((0 : Euc4) 3)] : Euc 2) = WithLp.toLp 2 ![0, 0] := by
  apply WithLp.toLp_injective
  funext i
  fin_cases i
  · rw [PiLp.toLp_apply]
    simp
  · rw [PiLp.toLp_apply]
    simp
    ring

/-- `HL_A6 σ 0 = ![0, 0, 0, σ]` for `σ = ±1`. -/
lemma HL_A6_zero (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    HL_A6 σ 0 = WithLp.toLp 2 ![0, 0, 0, σ] := by
  -- The `L`-torus point at `z = 0`: the pole `w = ![0, 0, σ]` with `v = ![0, 0]`.
  have hpL : L_base_euc_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), ((0 : Euc4) 1), σ],
      WithLp.toLp 2 ![((0 : Euc4) 2), -σ * ((0 : Euc4) 3)])
      = WithLp.toLp 2 ![0, 2, σ * R_L_A6, 0] := by
    rw [hl_zero_w σ, hl_zero_v σ]
    exact hl_L_base_pole σ hσ
  rw [HL_A6_eq σ (0 : Euc4) (WithLp.toLp 2 ![0, 2, σ * R_L_A6, 0] : Euc4) hpL]
  have hX0 : HL_X0 (WithLp.toLp 2 ![0, 2, σ * R_L_A6, 0] : Euc4) = 0 := by
    simp [HL_X0]
  have hX1 : HL_X1 (WithLp.toLp 2 ![0, 2, σ * R_L_A6, 0] : Euc4) = 0 := by
    simp [HL_X1]
  have hy : HL_y (WithLp.toLp 2 ![0, 2, σ * R_L_A6, 0] : Euc4) = -7 / 2 := by
    simp [HL_y, HL_X1]; ring
  have hA : yG_A6 - HL_y (WithLp.toLp 2 ![0, 2, σ * R_L_A6, 0] : Euc4) = rc_A6 := by
    rw [hy]; unfold rc_A6; ring
  have hB : σ * R_L_A6 - (WithLp.toLp 2 ![0, 2, σ * R_L_A6, 0] : Euc4) 2 = 0 := by
    simp; ring
  have hsqrt : Real.sqrt (rc_A6 ^ 2 + 0 ^ 2) = rc_A6 := by
    rw [Real.sqrt_sq (le_of_lt (rc_A6_pos))]
    simp [abs_of_pos (rc_A6_pos)]
  have hatan : Real.arctan (0 / rc_A6) = 0 := by rw [zero_div, Real.arctan_zero]
  apply WithLp.toLp_injective
  funext i
  fin_cases i
  · rw [PiLp.toLp_apply]
    simp [hX0]
  · rw [PiLp.toLp_apply]
    simp [hX1]
  · rw [PiLp.toLp_apply]
    simp [hA, hB, hsqrt]
  · rw [PiLp.toLp_apply]
    simp [hA, hB, hatan]

end Poincare4DModern.Outer
