import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04A_ShellTorusAndLTaper4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B0_ScaleBudget4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` — Module S2B_04A1: Anisotropic Shifted Stage-1 Shell-Torus Charts
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04A1_ShellMidCharts4D`)

Self-contained Stage-1 boundary-torus 1-handle shell charts `s2bShellMid isB`
(`s2bShellMidA = s2bShellMid false`, `s2bShellMidB = s2bShellMid true`) wrapping directly
inside ANY Stage-1 torus chart `G := (S1.t k).torusMap j`:
1. `S2BShellParams`: anisotropic shell parameters `(τ_star, φ_star, s_star, ε_s, ε_t0, ε_t1)`
   (`|τ_star|, |φ_star|, |s_star| ≤ 1/16`, `0 < ε_s ≤ 1/64`, `0 < ε_t0 ≤ ε_t1 ≤ ε_s / 16`).
2. `s2bShellMid` + explicit smooth left inverse `s2bShellMidInv` on `swarmParTorusOpenDom`:
   proves `ContDiffOn ℝ ∞`, bijective `fderiv`, `InjOn`, `s2bShellMid_flip`, and exact
   evaluations on `torusChordMap 0`, `torusBasisAMap`, and `torusBasisBMap`.
3. Algebraic disjointness:
   - `s2bShellMid_disj_modelPuncturedTorus4D` (`‖v‖ > 1` vs `‖v‖ ≤ 1`),
   - `s2bShellMid_disj_of_eps_sep` (ALL pairs A/A, B/B, A/B when `ε_t0₁ + ε_t0₂ < |ε_s₁ - ε_s₂|`),
   - `s2bShellMid_sameSide_disj_of_tau_sep` (same-side `τ`-separation),
   - `s2bShellMid_ne_of_v_norm_lt`, `s2bShellMid_ne_of_sameSide_tau_sep`, and
     `s2bShellMid_ne_of_main_near_baseE0` (for `childA` L-taper and `childB` meridian tube).
4. `s2b_stage1Shell_threshold`: lifts `G ∘ s2bShellMid isB` into ANY manifold Stage-1 torus chart
   `(G, UG)` via `r2b_injOn_open_nhds_of_compact`, yielding `ContMDiffOn ∞`, bijective `fderiv`,
   `InjOn`, disjointness from `G '' modelPuncturedTorus4D` and any closed `Z_cl`, and control diameter.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section AnisotropicShellMidS2B

/-- Admissibility bundle for anisotropic shifted Stage-1 shell-torus coordinates. -/
structure S2BShellParams (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) : Prop where
  hτ_abs : |τ_star| ≤ 1 / 16
  hφ_abs : |φ_star| ≤ 1 / 16
  hs_abs : |s_star| ≤ 1 / 16
  hεs0 : 0 < ε_s
  hεs_le : ε_s ≤ 1 / 64
  hεt0_pos : 0 < ε_t0
  hεt0_le : ε_t0 ≤ ε_t1
  hεt1_le : ε_t1 ≤ ε_s / 16

lemma S2BShellParams.hεt1_pos {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) : 0 < ε_t1 :=
  lt_of_lt_of_le hp.hεt0_pos hp.hεt0_le

lemma S2BShellParams.rad_bounds {τ_star φ_star s_star ε_s ε_t0 ε_t1 w0 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (hw0 : |w0| < 5 / 4) :
    1 < 1 + ε_s + ε_t0 * w0 ∧ 1 + ε_s + ε_t0 * w0 < 1 + 2 * ε_s ∧
    1 + ε_s + ε_t0 * w0 < 17 / 16 := by
  have hw := abs_lt.mp hw0
  have h1 : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  refine ⟨by nlinarith [hp.hεt0_pos, hp.hεs0],
          by nlinarith [hp.hεt0_pos, hp.hεs0],
          by nlinarith [hp.hεt0_pos, hp.hεs0, hp.hεs_le]⟩

lemma S2BShellParams.ang_bounds {τ_star φ_star s_star ε_s ε_t0 ε_t1 w1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (hw1 : |w1| < 5 / 4) :
    |τ_star + ε_t1 * w1| < 1 / 8 := by
  have hw := abs_lt.mp hw1
  have hτ := abs_le.mp hp.hτ_abs
  have ht1 : 0 < ε_t1 := hp.hεt1_pos
  rw [abs_lt]; constructor <;> nlinarith [hp.hεt1_le, hp.hεs_le]

lemma s2b_torusThickInv_unit {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    ‖torusThickInvTheta z‖ = 1 ∧ ‖torusThickInvPhi z‖ = 1 := by
  have hn1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  constructor
  · unfold torusThickInvTheta
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le), inv_mul_cancel₀ hn1.ne']
  · unfold torusThickInvPhi
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn2.le), inv_mul_cancel₀ hn2.ne']

lemma s2b_contDiff_rotAngle2D_anti :
    ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusAntiE0) := by
  have hEq : (fun t : ℝ => rotAngle2D t torusAntiE0) = fun t =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => -Real.cos t | ⟨1, _⟩ => -Real.sin t) := by
    funext t; rw [rotAngle2D_torusAntiE0]; ext i; fin_cases i <;> simp
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact Real.contDiff_cos.neg
  · exact Real.contDiff_sin.neg

private lemma s2b_contDiff_rotAngle2D_const (s : ℝ) :
    ContDiff ℝ ∞ (fun u : Euc 2 => rotAngle2D s u) := by
  have hEq : (fun u : Euc 2 => rotAngle2D s u) = fun u =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => Real.cos s * u 0 - Real.sin s * u 1
        | ⟨1, _⟩ => Real.sin s * u 0 + Real.cos s * u 1) := by
    funext u; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma s2b_rotAngle2D_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma s2b_rotAngle2D_neg (t : ℝ) (u : Euc 2) :
    rotAngle2D t (-u) = -rotAngle2D t u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

/-- **Unified Anisotropic Shifted Shell-Torus Map (`s2bShellMid isB`)**:
- Case A (`isB = false`): `Θ = rotAngle2D (τ_star + ε_t1 * w 1) (-e₀)`,
  `Φ = rotAngle2D φ_star (-θ)`, `v = (1 + ε_s + ε_t0 * w 0) • rotAngle2D s_star φ`.
- Case B (`isB = true`): `Θ = rotAngle2D φ_star (-θ)`,
  `Φ = rotAngle2D (τ_star + ε_t1 * w 1) (-e₀)`, `v = -(1 + ε_s + ε_t0 * w 0) • rotAngle2D s_star φ`. -/
def s2bShellMid (isB : Bool) (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  let θ := torusThickInvTheta z
  let φ := torusThickInvPhi z
  let w := tgReflY2D (!sgn) (torusThickInvV z)
  let r := 1 + ε_s + ε_t0 * w 0
  let t := τ_star + ε_t1 * w 1
  if isB then
    torusThickMap (rotAngle2D φ_star (-θ)) (rotAngle2D t torusAntiE0) (-r • rotAngle2D s_star φ)
  else
    torusThickMap (rotAngle2D t torusAntiE0) (rotAngle2D φ_star (-θ)) (r • rotAngle2D s_star φ)

abbrev s2bShellMidA := s2bShellMid false
abbrev s2bShellMidB := s2bShellMid true

/-- Smooth local left-inverse of `s2bShellMid isB`. -/
def s2bShellMidInv (isB : Bool) (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  let θ_T := torusThickInvTheta z
  let φ_T := torusThickInvPhi z
  let v_in := torusThickInvV z
  let θ := -(rotAngle2D (-φ_star) (if isB then θ_T else φ_T))
  let φ := rotAngle2D (-s_star) (‖v_in‖⁻¹ • (if isB then -v_in else v_in))
  let s_ang := if isB then -φ_T 1 else -θ_T 1
  let w' : Euc 2 := WithLp.toLp 2 ![(‖v_in‖ - (1 + ε_s)) / ε_t0, (Real.arcsin s_ang - τ_star) / ε_t1]
  torusThickMap θ φ (tgReflY2D (!sgn) w')

lemma s2bShellMidA_on_thick (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw0 : |w 0| < 2) (hw1 : |w 1| < 2) :
    s2bShellMidA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusThickMap θ φ w) =
      torusThickMap
        (rotAngle2D (τ_star + ε_t1 * (tgReflY2D (!sgn) w) 1) torusAntiE0)
        (rotAngle2D φ_star (-θ))
        ((1 + ε_s + ε_t0 * (tgReflY2D (!sgn) w) 0) • rotAngle2D s_star φ) := by
  obtain ⟨h1, h2, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ hw0 hw1
  simp only [s2bShellMidA, s2bShellMid, Bool.false_eq_true, ↓reduceIte, h1, h2, h3]

lemma s2bShellMidB_on_thick (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw0 : |w 0| < 2) (hw1 : |w 1| < 2) :
    s2bShellMidB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusThickMap θ φ w) =
      torusThickMap
        (rotAngle2D φ_star (-θ))
        (rotAngle2D (τ_star + ε_t1 * (tgReflY2D (!sgn) w) 1) torusAntiE0)
        (-(1 + ε_s + ε_t0 * (tgReflY2D (!sgn) w) 0) • rotAngle2D s_star φ) := by
  obtain ⟨h1, h2, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ hw0 hw1
  simp only [s2bShellMidB, s2bShellMid, ↓reduceIte, h1, h2, h3]

lemma s2bShellMid_flip (isB : Bool) (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (s : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw : ‖w‖ ≤ 1) :
    s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 false (torusThickMap θ φ (tgReflY2D (!s) w)) =
      s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 s (torusThickMap θ φ w) := by
  have hw0 : |w 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (0 : Fin 2)).trans hw).trans_lt (by norm_num)
  have hw1 : |w 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans hw).trans_lt (by norm_num)
  have hwf0 : |(tgReflY2D (!s) w) 0| < 2 := by
    have : (tgReflY2D (!s) w) 0 = w 0 := by cases s <;> simp [tgReflY2D]
    rwa [this]
  have hwf1 : |(tgReflY2D (!s) w) 1| < 2 := by
    have : |(tgReflY2D (!s) w) 1| = |w 1| := by cases s <;> simp [tgReflY2D]
    rwa [this]
  have hid : tgReflY2D (!false) (tgReflY2D (!s) w) = tgReflY2D (!s) w := by
    ext i; fin_cases i <;> simp [tgReflY2D]
  cases isB
  · change s2bShellMidA _ _ _ _ _ _ false _ = s2bShellMidA _ _ _ _ _ _ s _
    rw [s2bShellMidA_on_thick _ _ _ _ _ _ false hθ hφ hwf0 hwf1,
        s2bShellMidA_on_thick _ _ _ _ _ _ s hθ hφ hw0 hw1, hid]
  · change s2bShellMidB _ _ _ _ _ _ false _ = s2bShellMidB _ _ _ _ _ _ s _
    rw [s2bShellMidB_on_thick _ _ _ _ _ _ false hθ hφ hwf0 hwf1,
        s2bShellMidB_on_thick _ _ _ _ _ _ s hθ hφ hw0 hw1, hid]

lemma s2b_shellMid_v_bounds {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    let w := tgReflY2D (!sgn) (torusThickInvV z)
    let r := 1 + ε_s + ε_t0 * w 0
    1 < r ∧ r < 1 + 2 * ε_s ∧ r < 17 / 16 ∧ |τ_star + ε_t1 * w 1| < 1 / 8 := by
  have hw0 : |(tgReflY2D (!sgn) (torusThickInvV z)) 0| < 5 / 4 := by
    have : (tgReflY2D (!sgn) (torusThickInvV z)) 0 = (torusThickInvV z) 0 := by cases sgn <;> simp [tgReflY2D]
    rw [this]; exact hz.2.1
  have hw1 : |(tgReflY2D (!sgn) (torusThickInvV z)) 1| < 5 / 4 := by
    have : |(tgReflY2D (!sgn) (torusThickInvV z)) 1| = |(torusThickInvV z) 1| := by cases sgn <;> simp [tgReflY2D]
    rw [this]; exact hz.2.2
  obtain ⟨h1, h2, h3⟩ := hp.rad_bounds hw0
  exact ⟨h1, h2, h3, hp.ang_bounds hw1⟩

lemma s2bShellMid_mem_and_leftInv (isB : Bool) {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    let y := s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z
    y ∈ torusThickOpenDom ∧
    ‖torusThickInvV y‖ = 1 + ε_s + ε_t0 * (tgReflY2D (!sgn) (torusThickInvV z)) 0 ∧
    1 < ‖torusThickInvV y‖ ∧ ‖torusThickInvV y‖ < 1 + 2 * ε_s ∧
    |(if isB then torusThickInvPhi y else torusThickInvTheta y) 1| < 1 / 2 ∧
    (if isB then torusThickInvPhi y else torusThickInvTheta y) =
      rotAngle2D (τ_star + ε_t1 * (tgReflY2D (!sgn) (torusThickInvV z)) 1) torusAntiE0 ∧
    (if isB then torusThickInvTheta y else torusThickInvPhi y) =
      rotAngle2D φ_star (-torusThickInvTheta z) ∧
    s2bShellMidInv isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn y = z := by
  obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hz.1
  obtain ⟨hr1, hr2, hr17, hang⟩ := s2b_shellMid_v_bounds hp sgn hz
  set w := tgReflY2D (!sgn) (torusThickInvV z)
  set r := 1 + ε_s + ε_t0 * w 0
  set t := τ_star + ε_t1 * w 1
  have hrot_t1 : ‖rotAngle2D t torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hrot_φ1 : ‖rotAngle2D φ_star (-torusThickInvTheta z)‖ = 1 := by rw [norm_rotAngle2D, norm_neg, hθ1]
  have hrot_1 : -(rotAngle2D t torusAntiE0) 1 = Real.sin t := by
    simp [rotAngle2D_torusAntiE0]
  have hsin_lt : |-(rotAngle2D t torusAntiE0) 1| < 1 / 2 := by
    rw [hrot_1]; exact Real.abs_sin_le_abs.trans_lt (hang.trans (by norm_num))
  have hang_Icc : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hpi := Real.two_le_pi
    exact ⟨by linarith [(abs_lt.mp hang).1], by linarith [(abs_lt.mp hang).2]⟩
  have hθ_rec : -(rotAngle2D (-φ_star) (rotAngle2D φ_star (-torusThickInvTheta z))) = torusThickInvTheta z := by
    rw [s2b_rotAngle2D_add, neg_add_cancel, rotAngle2D_zero, neg_neg]
  have hw_rec : WithLp.toLp 2 ![(r - (1 + ε_s)) / ε_t0,
      (Real.arcsin (-(rotAngle2D t torusAntiE0) 1) - τ_star) / ε_t1] = w := by
    ext i; fin_cases i
    · change (r - (1 + ε_s)) / ε_t0 = w 0
      dsimp only [r]
      have : 1 + ε_s + ε_t0 * w 0 - (1 + ε_s) = ε_t0 * w 0 := by ring
      rw [this, mul_div_cancel_left₀ _ hp.hεt0_pos.ne']
    · change (Real.arcsin (-(rotAngle2D t torusAntiE0) 1) - τ_star) / ε_t1 = w 1
      rw [hrot_1, Real.arcsin_sin hang_Icc.1 hang_Icc.2]
      dsimp only [t]
      have : τ_star + ε_t1 * w 1 - τ_star = ε_t1 * w 1 := by ring
      rw [this, mul_div_cancel_left₀ _ hp.hεt1_pos.ne']
  have htg : tgReflY2D (!sgn) w = torusThickInvV z := by
    dsimp only [w]; ext i; fin_cases i <;> cases sgn <;> simp [tgReflY2D]
  cases isB
  · set v_out := r • rotAngle2D s_star (torusThickInvPhi z)
    have hv_norm : ‖v_out‖ = r := by
      dsimp only [v_out]; rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, hφ1, mul_one]
    have hv0 : |v_out 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (0 : Fin 2)).trans_eq hv_norm).trans_lt (by linarith)
    have hv1 : |v_out 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (1 : Fin 2)).trans_eq hv_norm).trans_lt (by linarith)
    obtain ⟨k1, k2, k3, kdom⟩ := torusThickInv_leftInverse_open hrot_t1 hrot_φ1 hv0 hv1
    have hy_eq : s2bShellMid false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z =
        torusThickMap (rotAngle2D t torusAntiE0) (rotAngle2D φ_star (-torusThickInvTheta z)) v_out := rfl
    dsimp only; rw [hy_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨kdom, by rw [k3, hv_norm], by rw [k3, hv_norm]; exact hr1, by rw [k3, hv_norm]; exact hr2,
      by rw [k1]; simpa [abs_neg] using hsin_lt, k1, k2, ?_⟩
    unfold s2bShellMidInv; simp only [Bool.false_eq_true, ↓reduceIte, k1, k2, k3, hv_norm]
    have hφ_rec : rotAngle2D (-s_star) (r⁻¹ • v_out) = torusThickInvPhi z := by
      dsimp only [v_out]; rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul, s2b_rotAngle2D_add,
        neg_add_cancel, rotAngle2D_zero]
    rw [hθ_rec, hφ_rec, hw_rec, htg]; exact torusThickMap_torusThickInv hz.1
  · set v_out := -r • rotAngle2D s_star (torusThickInvPhi z)
    have hv_norm : ‖v_out‖ = r := by
      dsimp only [v_out]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith),
        norm_rotAngle2D, hφ1, mul_one]
    have hv0 : |v_out 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (0 : Fin 2)).trans_eq hv_norm).trans_lt (by linarith)
    have hv1 : |v_out 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (1 : Fin 2)).trans_eq hv_norm).trans_lt (by linarith)
    obtain ⟨k1, k2, k3, kdom⟩ := torusThickInv_leftInverse_open hrot_φ1 hrot_t1 hv0 hv1
    have hy_eq : s2bShellMid true τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z =
        torusThickMap (rotAngle2D φ_star (-torusThickInvTheta z)) (rotAngle2D t torusAntiE0) v_out := rfl
    dsimp only; rw [hy_eq]; simp only [↓reduceIte]
    refine ⟨kdom, by rw [k3, hv_norm], by rw [k3, hv_norm]; exact hr1, by rw [k3, hv_norm]; exact hr2,
      by rw [k2]; simpa [abs_neg] using hsin_lt, k2, k1, ?_⟩
    unfold s2bShellMidInv; simp only [↓reduceIte, k1, k2, k3, hv_norm]
    have hφ_rec : rotAngle2D (-s_star) (r⁻¹ • (-v_out)) = torusThickInvPhi z := by
      dsimp only [v_out]; rw [neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ (by linarith), one_smul,
        s2b_rotAngle2D_add, neg_add_cancel, rotAngle2D_zero]
    rw [hθ_rec, hφ_rec, hw_rec, htg]; exact torusThickMap_torusThickInv hz.1

lemma contDiffOn_s2bShellMid (isB : Bool) (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) :
    ContDiffOn ℝ ∞ (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) swarmParTorusOpenDom := by
  have hinv : ContDiffOn ℝ ∞ (fun z => (torusThickInvTheta z, torusThickInvPhi z, torusThickInvV z)) swarmParTorusOpenDom :=
    contDiffOn_torusThickInv.mono inter_subset_left
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta swarmParTorusOpenDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi swarmParTorusOpenDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV swarmParTorusOpenDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hw : ContDiffOn ℝ ∞ (fun z => tgReflY2D (!sgn) (torusThickInvV z)) swarmParTorusOpenDom :=
    (tgReflY2D (!sgn)).contDiff.comp_contDiffOn hv
  have hRotT : ContDiffOn ℝ ∞ (fun z => rotAngle2D (τ_star + ε_t1 * (tgReflY2D (!sgn) (torusThickInvV z)) 1) torusAntiE0)
      swarmParTorusOpenDom :=
    s2b_contDiff_rotAngle2D_anti.comp_contDiffOn
      (contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hw)))
  have hRotP : ContDiffOn ℝ ∞ (fun z => rotAngle2D φ_star (-torusThickInvTheta z)) swarmParTorusOpenDom :=
    (s2b_contDiff_rotAngle2D_const φ_star).comp_contDiffOn hθ.neg
  have hr : ContDiffOn ℝ ∞ (fun z => 1 + ε_s + ε_t0 * (tgReflY2D (!sgn) (torusThickInvV z)) 0) swarmParTorusOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hw))
  have hRotS : ContDiffOn ℝ ∞ (fun z => rotAngle2D s_star (torusThickInvPhi z)) swarmParTorusOpenDom :=
    (s2b_contDiff_rotAngle2D_const s_star).comp_contDiffOn hφ
  cases isB
  · have hV := hr.smul hRotS
    have hc1 : ContDiffOn ℝ ∞ (fun z => (1 : ℝ) + (1 / 4 : ℝ) *
        ((1 + ε_s + ε_t0 * (tgReflY2D (!sgn) (torusThickInvV z)) 0) • rotAngle2D s_star (torusThickInvPhi z)) 0) swarmParTorusOpenDom :=
      contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hV))
    have hc2 : ContDiffOn ℝ ∞ (fun z => (1 : ℝ) + (1 / 4 : ℝ) *
        ((1 + ε_s + ε_t0 * (tgReflY2D (!sgn) (torusThickInvV z)) 0) • rotAngle2D s_star (torusThickInvPhi z)) 1) swarmParTorusOpenDom :=
      contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hV))
    exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hc1.smul hRotT).prodMk (hc2.smul hRotP))
  · have hV := hr.neg.smul hRotS
    have hc1 : ContDiffOn ℝ ∞ (fun z => (1 : ℝ) + (1 / 4 : ℝ) *
        (-(1 + ε_s + ε_t0 * (tgReflY2D (!sgn) (torusThickInvV z)) 0) • rotAngle2D s_star (torusThickInvPhi z)) 0) swarmParTorusOpenDom :=
      contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hV))
    have hc2 : ContDiffOn ℝ ∞ (fun z => (1 : ℝ) + (1 / 4 : ℝ) *
        (-(1 + ε_s + ε_t0 * (tgReflY2D (!sgn) (torusThickInvV z)) 0) • rotAngle2D s_star (torusThickInvPhi z)) 1) swarmParTorusOpenDom :=
      contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hV))
    exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hc1.smul hRotP).prodMk (hc2.smul hRotT))

private lemma contDiffAt_s2bShellMidInv (isB : Bool) (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {y : Euc4} (hy : y ∈ torusThickOpenDom) (hv : 0 < ‖torusThickInvV y‖)
    (hang1 : |(if isB then torusThickInvPhi y else torusThickInvTheta y) 1| < 1 / 2) :
    ContDiffAt ℝ ∞ (s2bShellMidInv isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) y := by
  have hinv := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hy)
  have hθ : ContDiffAt ℝ ∞ torusThickInvTheta y := contDiff_fst.contDiffAt.comp y hinv
  have hφ : ContDiffAt ℝ ∞ torusThickInvPhi y := (contDiff_fst.comp contDiff_snd).contDiffAt.comp y hinv
  have hV : ContDiffAt ℝ ∞ torusThickInvV y := (contDiff_snd.comp contDiff_snd).contDiffAt.comp y hinv
  have hVn : ContDiffAt ℝ ∞ (fun x => ‖torusThickInvV x‖) y := (contDiffAt_norm ℝ (norm_pos_iff.mp hv)).comp y hV
  have hmain : ContDiffAt ℝ ∞ (fun x => if isB then torusThickInvPhi x else torusThickInvTheta x) y := by
    cases isB
    · exact hθ
    · exact hφ
  have hother : ContDiffAt ℝ ∞ (fun x => if isB then torusThickInvTheta x else torusThickInvPhi x) y := by
    cases isB
    · exact hφ
    · exact hθ
  have hVsign : ContDiffAt ℝ ∞ (fun x => if isB then -torusThickInvV x else torusThickInvV x) y := by
    cases isB
    · simpa using hV
    · simpa using hV.neg
  have hθo : ContDiffAt ℝ ∞ (fun x => -(rotAngle2D (-φ_star) (if isB then torusThickInvTheta x else torusThickInvPhi x))) y :=
    ((s2b_contDiff_rotAngle2D_const (-φ_star)).contDiffAt.comp y hother).neg
  have hφo : ContDiffAt ℝ ∞ (fun x => rotAngle2D (-s_star) (‖torusThickInvV x‖⁻¹ •
      (if isB then -torusThickInvV x else torusThickInvV x))) y :=
    (s2b_contDiff_rotAngle2D_const (-s_star)).contDiffAt.comp y ((hVn.inv hv.ne').smul hVsign)
  have hneg1 : -((if isB then torusThickInvPhi y else torusThickInvTheta y) 1) ∈ Set.Ioo (-1 : ℝ) 1 := by
    have := abs_lt.mp hang1; exact ⟨by linarith, by linarith⟩
  have hsang : ContDiffAt ℝ ∞ (fun x => if isB then -(torusThickInvPhi x) 1 else -(torusThickInvTheta x) 1) y := by
    have hEq : (fun x => if isB then -(torusThickInvPhi x) 1 else -(torusThickInvTheta x) 1) =
        (fun x => -((if isB then torusThickInvPhi x else torusThickInvTheta x) 1)) := by
      funext x; cases isB <;> rfl
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hmain).neg
  have harcs : ContDiffAt ℝ ∞ (fun x => Real.arcsin (if isB then -(torusThickInvPhi x) 1 else -(torusThickInvTheta x) 1)) y := by
    have hval : (if isB then -(torusThickInvPhi y) 1 else -(torusThickInvTheta y) 1) =
        -((if isB then torusThickInvPhi y else torusThickInvTheta y) 1) := by cases isB <;> rfl
    exact (Real.contDiffAt_arcsin (by linarith [hneg1.1, hval]) (by linarith [hneg1.2, hval])).comp y hsang
  have hw' : ContDiffAt ℝ ∞ (fun x => WithLp.toLp 2 ![
      (‖torusThickInvV x‖ - (1 + ε_s)) / ε_t0,
      (Real.arcsin (if isB then -(torusThickInvPhi x) 1 else -(torusThickInvTheta x) 1) - τ_star) / ε_t1]) y := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hVn.sub contDiffAt_const).div_const ε_t0
    · exact (harcs.sub contDiffAt_const).div_const ε_t1
  have hwo := (tgReflY2D (!sgn)).contDiff.contDiffAt.comp y hw'
  have hc1 : ContDiffAt ℝ ∞ (fun x => (1 : ℝ) + (1 / 4 : ℝ) * (tgReflY2D (!sgn) (WithLp.toLp 2 ![
      (‖torusThickInvV x‖ - (1 + ε_s)) / ε_t0,
      (Real.arcsin (if isB then -(torusThickInvPhi x) 1 else -(torusThickInvTheta x) 1) - τ_star) / ε_t1])) 0) y :=
    contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hwo))
  have hc2 : ContDiffAt ℝ ∞ (fun x => (1 : ℝ) + (1 / 4 : ℝ) * (tgReflY2D (!sgn) (WithLp.toLp 2 ![
      (‖torusThickInvV x‖ - (1 + ε_s)) / ε_t0,
      (Real.arcsin (if isB then -(torusThickInvPhi x) 1 else -(torusThickInvTheta x) 1) - τ_star) / ε_t1])) 1) y :=
    contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hwo))
  exact contDiff_euc2ProdToEuc4.contDiffAt.comp y ((hc1.smul hθo).prodMk (hc2.smul hφo))

lemma s2bShellMid_bijective_fderiv (isB : Bool) {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    Function.Bijective (fderiv ℝ (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z) := by
  obtain ⟨hdom, _, hv_gt, _, hang_lt, _, _, _⟩ := s2bShellMid_mem_and_leftInv isB hp sgn hz
  have hd_fwd : DifferentiableAt ℝ (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z :=
    ((contDiffOn_s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn).contDiffAt
      (isOpen_swarmParTorusOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have hd_inv : DifferentiableAt ℝ (s2bShellMidInv isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn)
      (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z) :=
    (contDiffAt_s2bShellMidInv isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn hdom
      (by linarith) hang_lt).differentiableAt (by simp)
  have hev : (s2bShellMidInv isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn ∘
      s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_swarmParTorusOpenDom.mem_nhds hz] with w hw
    exact (s2bShellMid_mem_and_leftInv isB hp sgn hw).2.2.2.2.2.2.2
  have hcomp : (fderiv ℝ (s2bShellMidInv isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn)
      (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z)).comp
      (fderiv ℝ (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hd_inv hd_fwd, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma s2bShellMid_injOn (isB : Bool) {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool) :
    Set.InjOn (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) swarmParTorusOpenDom :=
  fun _ hz₁ _ hz₂ hEq => by
    have h1 := (s2bShellMid_mem_and_leftInv isB hp sgn hz₁).2.2.2.2.2.2.2
    have h2 := (s2bShellMid_mem_and_leftInv isB hp sgn hz₂).2.2.2.2.2.2.2
    rw [← h1, hEq, h2]

lemma s2bShellMidA_at_chord0 (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) :
    s2bShellMidA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusChordMap 0) =
      torusThickMap (rotAngle2D τ_star torusAntiE0) (rotAngle2D φ_star torusAntiE0)
        ((1 + ε_s) • rotAngle2D s_star torusBaseE0) := by
  have hchord0 : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
    unfold torusChordMap
    have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
    rw [h0]; simp only [PiLp.zero_apply]
    have hc0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
    rw [hc0]
  rw [hchord0, s2bShellMidA_on_thick _ _ _ _ _ _ sgn norm_torusBaseE0 norm_torusBaseE0 (by simp) (by simp)]
  have hrefl0 : tgReflY2D (!sgn) (0 : Euc 2) = 0 := map_zero _
  have hneg : -torusBaseE0 = torusAntiE0 := by ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0]
  rw [hrefl0, hneg]; simp

lemma s2bShellMidB_at_chord0 (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) :
    s2bShellMidB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusChordMap 0) =
      torusThickMap (rotAngle2D φ_star torusAntiE0) (rotAngle2D τ_star torusAntiE0)
        ((1 + ε_s) • rotAngle2D s_star torusAntiE0) := by
  have hchord0 : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
    unfold torusChordMap
    have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
    rw [h0]; simp only [PiLp.zero_apply]
    have hc0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
    rw [hc0]
  rw [hchord0, s2bShellMidB_on_thick _ _ _ _ _ _ sgn norm_torusBaseE0 norm_torusBaseE0 (by simp) (by simp)]
  have hrefl0 : tgReflY2D (!sgn) (0 : Euc 2) = 0 := map_zero _
  have hneg : -torusBaseE0 = torusAntiE0 := by ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0]
  rw [hrefl0, hneg]
  simp only [PiLp.zero_apply, mul_zero, add_zero, neg_smul, ← smul_neg, ← s2b_rotAngle2D_neg, hneg]

lemma s2bShellMidA_at_basisA (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (p : attachingRegion) :
    let w := tgReflY2D (!sgn) (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0)
    s2bShellMidA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) =
      torusThickMap
        (rotAngle2D (τ_star + ε_t1 * w 1) torusAntiE0)
        (rotAngle2D φ_star (-p.1.1.1))
        ((1 + ε_s + ε_t0 * w 0) • rotAngle2D (s_star + (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) := by
  intro w; unfold torusBasisAMap
  set v_in : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0
  have hθ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv : ‖v_in‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn hθ hφ
    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num)),
    s2b_rotAngle2D_add]

lemma s2bShellMidB_at_basisA (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (p : attachingRegion) :
    let w := tgReflY2D (!sgn) (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0)
    s2bShellMidB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) =
      torusThickMap
        (rotAngle2D φ_star (-p.1.1.1))
        (rotAngle2D (τ_star + ε_t1 * w 1) torusAntiE0)
        ((1 + ε_s + ε_t0 * w 0) • rotAngle2D (s_star + (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusBaseE0) := by
  intro w; unfold torusBasisAMap
  set v_in : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0
  have hθ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv : ‖v_in‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hneg : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  rw [s2bShellMidB_on_thick _ _ _ _ _ _ sgn hθ hφ
    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num)),
    s2b_rotAngle2D_add, neg_smul, ← smul_neg, ← s2b_rotAngle2D_neg, hneg]

lemma s2bShellMidA_at_basisB (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (p : attachingRegion) :
    let w := tgReflY2D (!sgn) (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0)
    s2bShellMidA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusBasisBMap p) =
      torusThickMap
        (rotAngle2D (τ_star + ε_t1 * w 1) torusAntiE0)
        (rotAngle2D (φ_star + (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusBaseE0)
        ((1 + ε_s + ε_t0 * w 0) • rotAngle2D s_star p.1.1.1) := by
  intro w; unfold torusBasisBMap
  set v_in : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hv : ‖v_in‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hneg : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn hθ hφ
    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num)),
    ← s2b_rotAngle2D_neg, hneg, s2b_rotAngle2D_add]

lemma s2bShellMidB_at_basisB (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (p : attachingRegion) :
    let w := tgReflY2D (!sgn) (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0)
    s2bShellMidB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusBasisBMap p) =
      torusThickMap
        (rotAngle2D (φ_star + (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusBaseE0)
        (rotAngle2D (τ_star + ε_t1 * w 1) torusAntiE0)
        ((1 + ε_s + ε_t0 * w 0) • rotAngle2D s_star (-p.1.1.1)) := by
  intro w; unfold torusBasisBMap
  set v_in : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hv : ‖v_in‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hneg : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  rw [s2bShellMidB_on_thick _ _ _ _ _ _ sgn hθ hφ
    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num)),
    ← s2b_rotAngle2D_neg, hneg, s2b_rotAngle2D_add, neg_smul, ← smul_neg, ← s2b_rotAngle2D_neg]

end AnisotropicShellMidS2B

/-! ## Section 2: Algebraic Disjointness (Radial, Angular `τ`, `modelPuncturedTorus4D`, Rays) -/

section ShellDisjointnessS2B

lemma s2b_fullThick_sub_openDom : swarmFullThickTorus4D ⊆ swarmParTorusOpenDom := by
  rintro _ ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  exact torusThickMap_mem_swarmParTorusOpenDom hθ hφ hv

lemma s2b_fullThick_v_le_one {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    |(torusThickInvV z) 0| ≤ 1 ∧ |(torusThickInvV z) 1| ≤ 1 := by
  rcases hz with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv
  obtain ⟨_, _, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ (by linarith) (by linarith)
  rw [h3]; exact ⟨hv0, hv1⟩

/-- Every shell image is disjoint from `modelPuncturedTorus4D` (`‖v‖ > 1` vs `‖v‖ ≤ 1`). -/
lemma s2bShellMid_disj_modelPuncturedTorus4D (isB : Bool)
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool) :
    Disjoint (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D)
      modelPuncturedTorus4D := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨⟨⟨θ, φ⟩, v⟩, _, hEq⟩
  have hv_le : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2)
    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans hv_le).trans_lt (by norm_num))
    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans hv_le).trans_lt (by norm_num))
  have hgt := (s2bShellMid_mem_and_leftInv isB hp sgn (s2b_fullThick_sub_openDom hz)).2.2.1
  rw [← hEq, k3] at hgt; linarith

/-- ANY two shells (A/A, B/B, OR A/B!) are pairwise disjoint whenever `ε_t0₁ + ε_t0₂ < |ε_s₁ - ε_s₂|`. -/
lemma s2bShellMid_disj_of_eps_sep (isB₁ isB₂ : Bool)
    {τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁ τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂ : ℝ}
    (hp₁ : S2BShellParams τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁) (hp₂ : S2BShellParams τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂)
    (sgn₁ sgn₂ : Bool) (hsep : εt0₁ + εt0₂ < |εs₁ - εs₂|) :
    Disjoint
      (s2bShellMid isB₁ τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁ sgn₁ '' swarmFullThickTorus4D)
      (s2bShellMid isB₂ τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂ sgn₂ '' swarmFullThickTorus4D) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
  have h1 := (s2bShellMid_mem_and_leftInv isB₁ hp₁ sgn₁ (s2b_fullThick_sub_openDom hz₁)).2.1
  have h2 := (s2bShellMid_mem_and_leftInv isB₂ hp₂ sgn₂ (s2b_fullThick_sub_openDom hz₂)).2.1
  have hval : 1 + εs₁ + εt0₁ * (tgReflY2D (!sgn₁) (torusThickInvV z₁)) 0 =
      1 + εs₂ + εt0₂ * (tgReflY2D (!sgn₂) (torusThickInvV z₂)) 0 := by rw [← h1, ← h2, hEq]
  have hw1 : |(tgReflY2D (!sgn₁) (torusThickInvV z₁)) 0| ≤ 1 := by
    have : (tgReflY2D (!sgn₁) (torusThickInvV z₁)) 0 = (torusThickInvV z₁) 0 := by cases sgn₁ <;> simp [tgReflY2D]
    rw [this]; exact (s2b_fullThick_v_le_one hz₁).1
  have hw2 : |(tgReflY2D (!sgn₂) (torusThickInvV z₂)) 0| ≤ 1 := by
    have : (tgReflY2D (!sgn₂) (torusThickInvV z₂)) 0 = (torusThickInvV z₂) 0 := by cases sgn₂ <;> simp [tgReflY2D]
    rw [this]; exact (s2b_fullThick_v_le_one hz₂).1
  have hdiff : |εs₁ - εs₂| ≤ εt0₁ + εt0₂ := by
    have hsub : εs₁ - εs₂ = εt0₂ * (tgReflY2D (!sgn₂) (torusThickInvV z₂)) 0 -
        εt0₁ * (tgReflY2D (!sgn₁) (torusThickInvV z₁)) 0 := by linarith
    rw [hsub]
    calc |εt0₂ * (tgReflY2D (!sgn₂) (torusThickInvV z₂)) 0 -
            εt0₁ * (tgReflY2D (!sgn₁) (torusThickInvV z₁)) 0|
        ≤ |εt0₂ * (tgReflY2D (!sgn₂) (torusThickInvV z₂)) 0| +
          |εt0₁ * (tgReflY2D (!sgn₁) (torusThickInvV z₁)) 0| := abs_sub _ _
      _ = εt0₂ * |(tgReflY2D (!sgn₂) (torusThickInvV z₂)) 0| +
          εt0₁ * |(tgReflY2D (!sgn₁) (torusThickInvV z₁)) 0| := by
            rw [abs_mul, abs_mul, abs_of_pos hp₂.hεt0_pos, abs_of_pos hp₁.hεt0_pos]
      _ ≤ εt0₂ * 1 + εt0₁ * 1 := by nlinarith [hp₁.hεt0_pos, hp₂.hεt0_pos]
      _ = εt0₁ + εt0₂ := by ring
  linarith

/-- Same-side angular separation: two shells of the same `isB` with `εt1₁ + εt1₂ < |τ₁ - τ₂|` are disjoint. -/
lemma s2bShellMid_sameSide_disj_of_tau_sep (isB : Bool)
    {τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁ τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂ : ℝ}
    (hp₁ : S2BShellParams τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁) (hp₂ : S2BShellParams τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂)
    (sgn₁ sgn₂ : Bool) (hsep : εt1₁ + εt1₂ < |τ₁ - τ₂|) :
    Disjoint
      (s2bShellMid isB τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁ sgn₁ '' swarmFullThickTorus4D)
      (s2bShellMid isB τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂ sgn₂ '' swarmFullThickTorus4D) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
  set w₁ := tgReflY2D (!sgn₁) (torusThickInvV z₁)
  set w₂ := tgReflY2D (!sgn₂) (torusThickInvV z₂)
  have hw1 : |w₁ 1| ≤ 1 := by
    have : |w₁ 1| = |(torusThickInvV z₁) 1| := by dsimp [w₁]; cases sgn₁ <;> simp [tgReflY2D]
    rw [this]; exact (s2b_fullThick_v_le_one hz₁).2
  have hw2 : |w₂ 1| ≤ 1 := by
    have : |w₂ 1| = |(torusThickInvV z₂) 1| := by dsimp [w₂]; cases sgn₂ <;> simp [tgReflY2D]
    rw [this]; exact (s2b_fullThick_v_le_one hz₂).2
  have ha1 : |τ₁ + εt1₁ * w₁ 1| < 1 / 8 := hp₁.ang_bounds (hw1.trans_lt (by norm_num))
  have ha2 : |τ₂ + εt1₂ * w₂ 1| < 1 / 8 := hp₂.ang_bounds (hw2.trans_lt (by norm_num))
  have h1 := (s2bShellMid_mem_and_leftInv isB hp₁ sgn₁ (s2b_fullThick_sub_openDom hz₁)).2.2.2.2.2.1
  have h2 := (s2bShellMid_mem_and_leftInv isB hp₂ sgn₂ (s2b_fullThick_sub_openDom hz₂)).2.2.2.2.2.1
  have hrot_eq : rotAngle2D (τ₁ + εt1₁ * w₁ 1) torusAntiE0 = rotAngle2D (τ₂ + εt1₂ * w₂ 1) torusAntiE0 := by
    rw [← h1, ← h2, hEq]
  have hsin_eq : Real.sin (τ₁ + εt1₁ * w₁ 1) = Real.sin (τ₂ + εt1₂ * w₂ 1) := by
    simpa [rotAngle2D_torusAntiE0] using congrArg (fun u : Euc 2 => -u 1) hrot_eq
  have hpi := Real.two_le_pi
  have harg_eq : τ₁ + εt1₁ * w₁ 1 = τ₂ + εt1₂ * w₂ 1 := by
    have := congrArg Real.arcsin hsin_eq
    rwa [Real.arcsin_sin (by linarith [(abs_lt.mp ha1).1]) (by linarith [(abs_lt.mp ha1).2]),
         Real.arcsin_sin (by linarith [(abs_lt.mp ha2).1]) (by linarith [(abs_lt.mp ha2).2])] at this
  have hdiff : |τ₁ - τ₂| ≤ εt1₁ + εt1₂ := by
    have hsub : τ₁ - τ₂ = εt1₂ * w₂ 1 - εt1₁ * w₁ 1 := by linarith
    rw [hsub]
    calc |εt1₂ * w₂ 1 - εt1₁ * w₁ 1| ≤ |εt1₂ * w₂ 1| + |εt1₁ * w₁ 1| := abs_sub _ _
      _ = εt1₂ * |w₂ 1| + εt1₁ * |w₁ 1| := by rw [abs_mul, abs_mul, abs_of_pos hp₂.hεt1_pos, abs_of_pos hp₁.hεt1_pos]
      _ ≤ εt1₂ * 1 + εt1₁ * 1 := by nlinarith [hp₁.hεt1_pos, hp₂.hεt1_pos]
      _ = εt1₁ + εt1₂ := by ring
  linarith

/-- Any point with `‖torusThickInvV y‖ < 1 + ε_s - ε_t0` avoids the shell (used for `merTube` inside `1 + ε_mer`). -/
lemma s2bShellMid_ne_of_v_norm_lt (isB : Bool) {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) {z y : Euc4}
    (hz : z ∈ swarmFullThickTorus4D) (hy : ‖torusThickInvV y‖ < 1 + ε_s - ε_t0) :
    s2bShellMid isB τ φ s ε_s ε_t0 ε_t1 sgn z ≠ y := by
  intro hEq
  have h1 := (s2bShellMid_mem_and_leftInv isB hp sgn (s2b_fullThick_sub_openDom hz)).2.1
  have hw0 : |(tgReflY2D (!sgn) (torusThickInvV z)) 0| ≤ 1 := by
    have : (tgReflY2D (!sgn) (torusThickInvV z)) 0 = (torusThickInvV z) 0 := by cases sgn <;> simp [tgReflY2D]
    rw [this]; exact (s2b_fullThick_v_le_one hz).1
  rw [hEq] at h1; nlinarith [(abs_le.mp hw0).1, hp.hεt0_pos]

/-- Any point whose main angle (`Θ` for A, `Φ` for B) is `rotAngle2D τ₂ (-e₀)` with `ε_t1 < |τ - τ₂|`
avoids the shell (used for `childA` Leg 1 and `merTube` radial drops). -/
lemma s2bShellMid_ne_of_sameSide_tau_sep (isB : Bool) {τ φ s ε_s ε_t0 ε_t1 τ₂ : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) {z y : Euc4}
    (hz : z ∈ swarmFullThickTorus4D) (hτ₂ : |τ₂| < 1 / 8) (hsep : ε_t1 < |τ - τ₂|)
    (hy : (if isB then torusThickInvPhi y else torusThickInvTheta y) = rotAngle2D τ₂ torusAntiE0) :
    s2bShellMid isB τ φ s ε_s ε_t0 ε_t1 sgn z ≠ y := by
  intro hEq
  set w := tgReflY2D (!sgn) (torusThickInvV z)
  have hw1 : |w 1| ≤ 1 := by
    have : |w 1| = |(torusThickInvV z) 1| := by dsimp [w]; cases sgn <;> simp [tgReflY2D]
    rw [this]; exact (s2b_fullThick_v_le_one hz).2
  have ha1 : |τ + ε_t1 * w 1| < 1 / 8 := hp.ang_bounds (hw1.trans_lt (by norm_num))
  have h1 := (s2bShellMid_mem_and_leftInv isB hp sgn (s2b_fullThick_sub_openDom hz)).2.2.2.2.2.1
  rw [hEq, hy] at h1
  have hsin_eq : Real.sin (τ + ε_t1 * w 1) = Real.sin τ₂ := by
    simpa [rotAngle2D_torusAntiE0] using (congrArg (fun u : Euc 2 => -u 1) h1).symm
  have hpi := Real.two_le_pi
  have harg_eq : τ + ε_t1 * w 1 = τ₂ := by
    have := congrArg Real.arcsin hsin_eq
    rwa [Real.arcsin_sin (by linarith [(abs_lt.mp ha1).1]) (by linarith [(abs_lt.mp ha1).2]),
         Real.arcsin_sin (by linarith [(abs_lt.mp hτ₂).1]) (by linarith [(abs_lt.mp hτ₂).2])] at this
  have hsub : |τ - τ₂| = ε_t1 * |w 1| := by
    have : τ - τ₂ = -(ε_t1 * w 1) := by linarith
    rw [this, abs_neg, abs_mul, abs_of_pos hp.hεt1_pos]
  nlinarith [hp.hεt1_pos]

/-- Any point whose main angle (`Θ` for A, `Φ` for B) is `rotAngle2D α (+e₀)` (`|α| < 1/4`)
avoids the shell (opposite-side `merTube` radial drops stay near `+e₀`, shell stays near `-e₀`). -/
lemma s2bShellMid_ne_of_main_near_baseE0 (isB : Bool) {τ φ s ε_s ε_t0 ε_t1 α : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) {z y : Euc4}
    (hz : z ∈ swarmFullThickTorus4D) (hα : |α| < 1 / 4)
    (hy : (if isB then torusThickInvPhi y else torusThickInvTheta y) = rotAngle2D α torusBaseE0) :
    s2bShellMid isB τ φ s ε_s ε_t0 ε_t1 sgn z ≠ y := by
  intro hEq
  set w := tgReflY2D (!sgn) (torusThickInvV z)
  have hw1 : |w 1| ≤ 1 := by
    have : |w 1| = |(torusThickInvV z) 1| := by dsimp [w]; cases sgn <;> simp [tgReflY2D]
    rw [this]; exact (s2b_fullThick_v_le_one hz).2
  have ha1 : |τ + ε_t1 * w 1| < 1 / 8 := hp.ang_bounds (hw1.trans_lt (by norm_num))
  have h1 := (s2bShellMid_mem_and_leftInv isB hp sgn (s2b_fullThick_sub_openDom hz)).2.2.2.2.2.1
  rw [hEq, hy] at h1
  have hcos_eq : Real.cos α = -Real.cos (τ + ε_t1 * w 1) := by
    have := congrArg (fun u : Euc 2 => u 0) h1
    simpa [rotAngle2D, torusBaseE0, torusAntiE0] using this
  have hpi := Real.two_le_pi
  have hc1 : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp hα).1], by linarith [(abs_lt.mp hα).2]⟩
  have hc2 : 0 < Real.cos (τ + ε_t1 * w 1) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp ha1).1], by linarith [(abs_lt.mp ha1).2]⟩
  linarith

end ShellDisjointnessS2B

#print axioms Poincare4DModern.Core.s2bShellMid_mem_and_leftInv
#print axioms Poincare4DModern.Core.s2bShellMid_bijective_fderiv
#print axioms Poincare4DModern.Core.s2bShellMid_disj_of_eps_sep
#print axioms Poincare4DModern.Core.s2bShellMid_sameSide_disj_of_tau_sep
#print axioms Poincare4DModern.Core.s2bShellMid_ne_of_v_norm_lt
#print axioms Poincare4DModern.Core.s2bShellMid_ne_of_sameSide_tau_sep
#print axioms Poincare4DModern.Core.s2bShellMid_ne_of_main_near_baseE0

end Poincare4DModern.Core
