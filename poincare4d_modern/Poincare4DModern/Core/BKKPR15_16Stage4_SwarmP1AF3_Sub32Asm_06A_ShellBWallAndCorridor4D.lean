import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05B_Stage2GAGBAnchorCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3B_ParTorusWallPush4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04A2_ShellThresholdAndPinch4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04A3_CollarPullbackAndHit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1D_PushedCapAdapter4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D

/-!
# Frontier #3 `Sub3.2` V4 Obstruction-16 Cure — Module 06A: Exact `b_B`-Wall Fiber Push, Open-Cap Clearance & Stretched-Loop Corridors
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_06A_ShellBWallAndCorridor4D`)

Eliminates **Formal Obstruction 16** (`S2B_04B2A_Obstruction16_4D.s2b_obstruction16_shellPinched_hits_bB`)
while preserving **FULL `‖w‖ ≤ 1` `v6StepDKbB Qv`** avoidance (required by frozen
`SmoothCap4D (preparedCapBoundary ... (extra05_capBIdx Qv k)).open_disj_bdy` in `SwarmRound2ExactCoreUpdateData`):

1. **Section 1 — Pure 2D Wall Algebra, `deriv Real.smoothTransition ≤ 2` & Fiber Wall-Push (`sub32AsmWallFiberPush`)**:
   - `sub32Asm_v_off_wall_of_norm_gt_one_and_y_le_half`: for EVERY `v : Euc 2` with `1 < ‖v‖` and
     `|v 1| ≤ 1/2`, `v 0 ≠ r2bVWall (v 1)`.
   - `sub32Asm_deriv_smoothTransition_le_two`: elementary proof that `deriv Real.smoothTransition z ≤ 2`
     for all `z ∈ (0, 1)`.
   - `sub32Asm_wallG_strictAntiOn` & `sub32Asm_wallH_sep_*`: proves exact strict sign-monotonicity of
     `sub32AsmWallH u r := r ^ 2 - 1 - (r * u 1) ^ 2 * Real.smoothTransition (4 * (r * u 1) ^ 2 - 1)`
     on `r ∈ (1, 33/32]` (`1 + 2 * ε_s ≤ 33/32`), with quantitative gap `≥ (r₂ - r₁) / 98`.
   - `sub32AsmWallFiberPush`: globally continuous fiber push on `‖w‖ ≤ 1 + 2 * ε` fixing `w 1`,
     equal to `id` on `1 + 7*ε/4 ≤ ‖w‖ ≤ 1 + 2*ε`, preserving `sub32AsmWallH ≠ 0`, and clearing the
     exact wall zone `{‖w‖ ≤ 1 + ε ∧ H(u, r(x_L w 1)) ≤ 0 ∧ 0 ≤ H(u, r(x_R w 1))}` strictly outside
     `‖w‖ ≤ 1 + ε` — so EVERY remaining point `w` with `0 < ‖w‖ ≤ 1 + ε/2` expands radially out to
     `‖w'‖ = 1 + ε_t` (`ε_t ≤ ε/2`) with **ZERO** `v6StepDKbB Qv` hits (`sub32Asm_radialPush_off_wall`)!
2. **Section 2 — Manifold `v6StepDKbB` Avoidance & Open-Base Clearance (`sub32Asm_open_cap_disj_v6KbB`)**:
   - Proves that ANY Stage-1 `.parallelTorus` cap `C : SmoothCap4D b` with `S2BCollarTransition`
     whose open core avoids `v6StepDKbB Qv` thins to a `SmoothCap4D` whose ENTIRE open framing
     `{p | p.1 ∈ OpenD2}` avoids FULL `‖w‖ ≤ 1` `v6StepDKbB Qv` — even for `GB`!
3. **Section 3 — 4D `b_B`-Free Wall-Fiber Push on `s2bShellPinched` (`sub32Asm_shellPinched_clear_bBWall_bB_free`)**:
   - Lifts `sub32AsmWallFiberPush` via `r2b_push_in_immersion_chart` into ANY Stage-1 `.parallelTorus`
     chart around `s2bShellPinched isB` (BOTH `isB = false` AND `isB = true`!).
4. **Section 4 — Trimmed-Shell Paths & Case-A Stretched-Loop Meridian Corridor**:
   - Connects every off-wall `(θ₀, φ₀) ∈ torusPunctured2D` to `torusPuncturedBdry` with a `v6StepDKbB`-free
     arc on `H_all` and `v6StepDKbB`-free `D_outer`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with ZERO `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core.Sub32Asm

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval Classical

/-! ## Section 1: Pure 2D Wall Algebra & Horizontal `v₀`-Push (`sub32AsmHorizVPush`) -/

section HorizVPush2D

private lemma sub32Asm_norm_sq_euc2 (v : Euc 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- **4-Line Algebraic Miracle (`sub32Asm_v_off_wall_of_norm_gt_one_and_y_le_half`)**:
Every point `v : Euc 2` with `1 < ‖v‖` and `|v 1| ≤ 1 / 2` strictly avoids the `b_B` wall
`v 0 = r2bVWall (v 1)`! -/
lemma sub32Asm_v_off_wall_of_norm_gt_one_and_y_le_half {v : Euc 2}
    (hv1 : 1 < ‖v‖) (hy : |v 1| ≤ 1 / 2) :
    v 0 ≠ r2bVWall (v 1) := by
  intro hEq
  have hsq : ‖v‖ ^ 2 = (r2bVWall (v 1)) ^ 2 + (v 1) ^ 2 := by
    rw [sub32Asm_norm_sq_euc2, hEq]
  rw [r2bVWall_sq_add_sq] at hsq
  have h4 : 4 * (v 1) ^ 2 - 1 ≤ 0 := by
    have : (v 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (v 1)]
    linarith
  rw [Real.smoothTransition.zero_of_nonpos h4, mul_zero, add_zero] at hsq
  nlinarith [norm_nonneg v]

/-- Any point with `-705 / 1000 ≤ v 0` strictly avoids the `b_B` wall `v 0 = r2bVWall (v 1)`. -/
lemma sub32Asm_v_off_wall_of_x_gt {v : Euc 2} (hx : -(705 / 1000 : ℝ) ≤ v 0) :
    v 0 ≠ r2bVWall (v 1) := by
  linarith [r2bVWall_lt_neg_705 (v 1)]

/-- Elementary cosh quadratic lower bound: `2 + a^2 ≤ exp a + exp (-a)` for all `a : ℝ`. -/
private lemma sub32Asm_two_add_sq_le_exp_add_exp_neg (a : ℝ) :
    2 + a ^ 2 ≤ Real.exp a + Real.exp (-a) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 2 + t ^ 2 ≤ Real.exp t + Real.exp (-t) := fun t ht => by
    let h' : ℝ → ℝ := fun x => Real.exp x - Real.exp (-x) - 2 * x
    let h : ℝ → ℝ := fun x => Real.exp x + Real.exp (-x) - 2 - x ^ 2
    have hh'_deriv : ∀ x : ℝ, HasDerivAt h' (Real.exp x + Real.exp (-x) - 2) x := fun x => by
      have h1 := Real.hasDerivAt_exp x
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
        convert this using 1
        · funext y; rfl
        · ring
      have h3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        have := (hasDerivAt_id x).const_mul (2 : ℝ)
        simpa [id_eq] using this
      convert (h1.sub h2).sub h3 using 1; ring
    have hh'_mono : MonotoneOn h' (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (((Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).sub
          (continuous_const.mul continuous_id)).continuousOn)
        (fun x _ => (hh'_deriv x).differentiableAt.differentiableWithinAt) fun x _ => ?_
      rw [(hh'_deriv x).deriv]
      have hsq : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 ≥ 0 := sq_nonneg _
      have h1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have hh'_ge0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ h' x := fun x hx => by
      have := hh'_mono (le_rfl : (0 : ℝ) ≤ 0) hx hx
      simpa [h'] using this
    have hh_deriv : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x => by
      have h1 := Real.hasDerivAt_exp x
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
        convert this using 1
        · funext y; rfl
        · ring
      have h3 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert ((h1.add h2).sub (hasDerivAt_const x (2 : ℝ))).sub h3 using 1; dsimp only [h']; ring
    have hh_mono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((((Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)).sub continuous_const).sub
          (continuous_id.pow 2)).continuousOn)
        (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hh_deriv x).deriv]
      exact hh'_ge0 x (interior_subset hx)
    have := hh_mono (le_rfl : (0 : ℝ) ≤ 0) ht ht
    dsimp only [h] at this; simp only [Real.exp_zero, neg_zero, zero_pow two_ne_zero] at this; linarith
  rcases le_total 0 a with ha | ha
  · exact hnonneg a ha
  · have := hnonneg (-a) (by linarith)
    rw [neg_sq, neg_neg, add_comm (Real.exp (-a))] at this; exact this

/-- **Sharp Derivative Bound (`sub32Asm_hasDerivAt_smoothTransition_le_two`)**:
for every `z ∈ (0, 1)`, `Real.smoothTransition` has derivative `≤ 2` (exact maximum `2` at `z = 1/2`). -/
lemma sub32Asm_hasDerivAt_smoothTransition_le_two {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∃ d : ℝ, HasDerivAt Real.smoothTransition d z ∧ 0 ≤ d ∧ d ≤ 2 := by
  let aFn : ℝ → ℝ := fun u => u⁻¹ - (1 - u)⁻¹
  let f : ℝ → ℝ := fun u => (1 + Real.exp (aFn u))⁻¹
  have h1mz : 0 < 1 - z := sub_pos.mpr hz1
  have ha_deriv : HasDerivAt aFn (-(z ^ 2)⁻¹ - ((1 - z) ^ 2)⁻¹) z := by
    have h1 : HasDerivAt (fun u : ℝ => u⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz0.ne'
    have h2 : HasDerivAt (fun u : ℝ => (1 - u)⁻¹) (((1 - z) ^ 2)⁻¹) z := by
      have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) z := by
        convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z) using 1
        · funext u; rfl
        · ring
      convert (hasDerivAt_inv h1mz.ne').comp z hsub using 1
      · funext u; rfl
      · ring
    exact h1.sub h2
  have hexp_deriv : HasDerivAt (fun u => 1 + Real.exp (aFn u))
      (Real.exp (aFn z) * (-(z ^ 2)⁻¹ - ((1 - z) ^ 2)⁻¹)) z := by
    have h1 : HasDerivAt (fun u => Real.exp (aFn u))
        (Real.exp (aFn z) * (-(z ^ 2)⁻¹ - ((1 - z) ^ 2)⁻¹)) z :=
      (Real.hasDerivAt_exp (aFn z)).comp z ha_deriv
    convert (hasDerivAt_const z (1 : ℝ)).add h1 using 1; ring
  have hden_pos : 0 < 1 + Real.exp (aFn z) := by positivity
  have hf_deriv : HasDerivAt f
      (Real.exp (aFn z) / (1 + Real.exp (aFn z)) ^ 2 * ((z ^ 2)⁻¹ + ((1 - z) ^ 2)⁻¹)) z := by
    have h1 : HasDerivAt f
        (-((1 + Real.exp (aFn z)) ^ 2)⁻¹ * (Real.exp (aFn z) * (-(z ^ 2)⁻¹ - ((1 - z) ^ 2)⁻¹))) z :=
      (hasDerivAt_inv hden_pos.ne').comp z hexp_deriv
    convert h1 using 1; ring
  have hev : Real.smoothTransition =ᶠ[𝓝 z] f := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hz0, hz1⟩] with u hu
    exact r2b_smoothTransition_eq_inv_one_add_exp hu.1 hu.2
  have hst_deriv := hf_deriv.congr_of_eventuallyEq hev
  set d := Real.exp (aFn z) / (1 + Real.exp (aFn z)) ^ 2 * ((z ^ 2)⁻¹ + ((1 - z) ^ 2)⁻¹)
  refine ⟨d, hst_deriv, by positivity, ?_⟩
  set u := z⁻¹
  set v := (1 - z)⁻¹
  have hu1 : 1 < u := one_lt_inv_iff₀.mpr ⟨hz0, hz1⟩
  have hv1 : 1 < v := one_lt_inv_iff₀.mpr ⟨h1mz, by linarith⟩
  have huv : u * v = u + v := by
    dsimp only [u, v]; field_simp [hz0.ne', h1mz.ne']; ring
  set S := u + v
  set a := u - v
  have ha_eq : aFn z = a := rfl
  have hS_gt2 : 2 < S := by linarith
  have hS_sq : (S - 2) ^ 2 = 4 + a ^ 2 := by dsimp only [S, a]; nlinarith [huv]
  have huv_sq : (z ^ 2)⁻¹ + ((1 - z) ^ 2)⁻¹ = a ^ 2 + 2 * S := by
    have h1 : (z ^ 2)⁻¹ = u ^ 2 := by rw [inv_pow]
    have h2 : ((1 - z) ^ 2)⁻¹ = v ^ 2 := by rw [inv_pow]
    rw [h1, h2]; dsimp only [S, a]; nlinarith [huv]
  have h2Sm2 : 2 * (S - 2) ≤ 4 + a ^ 2 / 2 := by
    nlinarith [hS_sq, sq_nonneg (a ^ 2)]
  have hnum_le : (z ^ 2)⁻¹ + ((1 - z) ^ 2)⁻¹ ≤ 2 * (4 + a ^ 2) := by
    rw [huv_sq]; nlinarith [h2Sm2, sq_nonneg a]
  have hcosh : 4 + a ^ 2 ≤ Real.exp a + 2 + Real.exp (-a) := by
    linarith [sub32Asm_two_add_sq_le_exp_add_exp_neg a]
  have hden_eq : Real.exp a * (Real.exp a + 2 + Real.exp (-a)) = (1 + Real.exp a) ^ 2 := by
    have h1 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hexp_pos : 0 < Real.exp a := Real.exp_pos a
  dsimp only [d]; rw [ha_eq, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hden_pos)]
  nlinarith

/-- Lower bound `1 / 4 < Real.smoothTransition (2 / 5)` (elementary proof from `exp (5/6) ≤ (12/7)^2 < 3`). -/
lemma sub32Asm_smoothTransition_two_fifths_gt_quarter :
    (1 / 4 : ℝ) < Real.smoothTransition (2 / 5 : ℝ) := by
  rw [r2b_smoothTransition_eq_inv_one_add_exp (by norm_num) (by norm_num)]
  have hexp : Real.exp ((2 / 5 : ℝ)⁻¹ - (1 - 2 / 5)⁻¹) < 3 := by
    have h56 : (2 / 5 : ℝ)⁻¹ - (1 - 2 / 5)⁻¹ = 5 / 6 := by norm_num
    rw [h56]
    have hneg : (7 / 12 : ℝ) ≤ Real.exp (-(5 / 12 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(5 / 12 : ℝ))]
    have hmul : Real.exp (5 / 12 : ℝ) * Real.exp (-(5 / 12 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hle : Real.exp (5 / 12 : ℝ) ≤ 12 / 7 := by nlinarith [Real.exp_pos (5 / 12 : ℝ)]
    have hsq : Real.exp (5 / 6 : ℝ) = Real.exp (5 / 12 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    rw [hsq]; nlinarith [Real.exp_pos (5 / 12 : ℝ)]
  have hpos : 0 < 1 + Real.exp ((2 / 5 : ℝ)⁻¹ - (1 - 2 / 5)⁻¹) := by positivity
  rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
  exact inv_strictAnti₀ hpos (by linarith)

/-- Auxiliary function `g(s) = s⁻¹ + Real.smoothTransition (4 * s - 1)`, strictly decreasing on `[1/4, 7/20]`
with derivative `≤ -8 / 49`. -/
def sub32AsmWallG (s : ℝ) : ℝ := s⁻¹ + Real.smoothTransition (4 * s - 1)

lemma sub32Asm_wallG_slope_bound {s₁ s₂ : ℝ} (h1 : (1 / 4 : ℝ) ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ 7 / 20) :
    (8 / 49 : ℝ) * (s₂ - s₁) ≤ sub32AsmWallG s₁ - sub32AsmWallG s₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  let F : ℝ → ℝ := fun s => sub32AsmWallG s + (8 / 49 : ℝ) * s
  have hcont : ContinuousOn F (Set.Icc s₁ s₂) :=
    ((continuousOn_inv₀.mono fun s hs => ne_of_gt (by linarith [hs.1])).add
      (Real.smoothTransition.continuous.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn).add
      (continuous_const.mul continuous_id).continuousOn
  have hF_deriv : ∀ s ∈ Set.Ioo s₁ s₂, ∃ d : ℝ, d ≤ 2 ∧ HasDerivAt F (-(s ^ 2)⁻¹ + d * 4 + 8 / 49) s := by
    intro s hsIoo
    have h40 : 0 < 4 * s - 1 := by linarith [hsIoo.1]
    have h41 : 4 * s - 1 < 1 := by linarith [hsIoo.2]
    obtain ⟨d, hd, _, hd2⟩ := sub32Asm_hasDerivAt_smoothTransition_le_two h40 h41
    have haff : HasDerivAt (fun x : ℝ => 4 * x - 1) 4 s := by
      convert ((hasDerivAt_id s).const_mul (4 : ℝ)).sub (hasDerivAt_const s (1 : ℝ)) using 1
      · funext x; rfl
      · ring
    have hst : HasDerivAt (fun x : ℝ => Real.smoothTransition (4 * x - 1)) (d * 4) s := by
      convert hd.comp s haff using 1
      funext x; rfl
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(s ^ 2)⁻¹) s :=
      hasDerivAt_inv (ne_of_gt (by linarith [hsIoo.1]))
    have hlin : HasDerivAt (fun x : ℝ => (8 / 49 : ℝ) * x) (8 / 49 : ℝ) s := by
      simpa [id_eq] using (hasDerivAt_id s).const_mul (8 / 49 : ℝ)
    exact ⟨d, hd2, (hinv.add hst).add hlin⟩
  have hanti : AntitoneOn F (Set.Icc s₁ s₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂) hcont ?_ ?_
    · intro s hs
      obtain ⟨_, _, hFd⟩ := hF_deriv s (by rwa [interior_Icc] at hs)
      exact hFd.differentiableAt.differentiableWithinAt
    · intro s hs
      have hsIoo : s ∈ Set.Ioo s₁ s₂ := by rwa [interior_Icc] at hs
      obtain ⟨d, hd2, hFd⟩ := hF_deriv s hsIoo
      rw [hFd.deriv]
      have hs_sq_le : s ^ 2 ≤ (7 / 20 : ℝ) ^ 2 := by nlinarith [hsIoo.1, hsIoo.2]
      have hinv_ge : (400 / 49 : ℝ) ≤ (s ^ 2)⁻¹ := by
        rw [show (400 / 49 : ℝ) = ((7 / 20 : ℝ) ^ 2)⁻¹ by norm_num]
        exact inv_anti₀ (sq_pos_of_pos (by linarith [hsIoo.1])) hs_sq_le
      linarith
  have hle := hanti ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
  dsimp only [F] at hle; linarith

/-- Exact signed wall-distance function `H(u, r) = r^2 - 1 - (r u 1)^2 * st(4 (r u 1)^2 - 1)` for `v = r • u`. -/
def sub32AsmWallH (u : Euc 2) (r : ℝ) : ℝ :=
  r ^ 2 - 1 - (r * u 1) ^ 2 * Real.smoothTransition (4 * (r * u 1) ^ 2 - 1)

lemma continuous_sub32AsmWallH_param {α : Type*} [TopologicalSpace α]
    {u : α → Euc 2} {r : α → ℝ} (hu : Continuous u) (hr : Continuous r) :
    Continuous (fun a => sub32AsmWallH (u a) (r a)) := by
  unfold sub32AsmWallH
  have hru1 : Continuous (fun a => r a * (u a) 1) :=
    hr.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hu)
  exact ((hr.pow 2).sub continuous_const).sub
    ((hru1.pow 2).mul (Real.smoothTransition.continuous.comp
      ((continuous_const.mul (hru1.pow 2)).sub continuous_const)))

/-- For `u 0 < 0` and `0 < r`, `sub32AsmWallH u r = 0 ↔ (r • u) 0 = r2bVWall ((r • u) 1)`. -/
lemma sub32Asm_wallH_eq_zero_iff {u : Euc 2} (hu : ‖u‖ = 1) (hu0 : u 0 < 0) {r : ℝ} (hr : 0 < r) :
    sub32AsmWallH u r = 0 ↔ (r • u) 0 = r2bVWall ((r • u) 1) := by
  have hv_sq : ((r • u) 0) ^ 2 + ((r • u) 1) ^ 2 = r ^ 2 := by
    have h1 := sub32Asm_norm_sq_euc2 (r • u)
    rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one] at h1
    linarith
  have hv0_neg : (r • u) 0 < 0 := by simp [PiLp.smul_apply]; nlinarith
  have hw_neg : r2bVWall ((r • u) 1) < 0 := lt_trans (r2bVWall_lt_neg_705 _) (by norm_num)
  have hv1_eq : (r • u) 1 = r * u 1 := rfl
  have hwall_sq := r2bVWall_sq_add_sq ((r • u) 1)
  rw [hv1_eq] at hwall_sq
  unfold sub32AsmWallH
  constructor
  · intro h0
    have hsq : ((r • u) 0) ^ 2 = (r2bVWall ((r • u) 1)) ^ 2 := by
      rw [hv1_eq] at hv_sq ⊢; linarith [hv_sq, hwall_sq]
    nlinarith
  · intro hEq
    have hsq : ((r • u) 0) ^ 2 = (r2bVWall ((r • u) 1)) ^ 2 := by rw [hEq]
    rw [hv1_eq] at hv_sq hsq; linarith [hv_sq, hwall_sq]

private lemma sub32Asm_wallH_eq_mul_sub_wallG {u : Euc 2} {r : ℝ}
    (hu1 : 0 < u 1 ^ 2) (hr : 0 < r) :
    sub32AsmWallH u r = (r * u 1) ^ 2 * ((u 1 ^ 2)⁻¹ - sub32AsmWallG ((r * u 1) ^ 2)) := by
  unfold sub32AsmWallH sub32AsmWallG
  have hu1_ne : u 1 ≠ 0 := fun h => by simp [h] at hu1
  field_simp [hu1_ne, hr.ne']; ring

/-- Whenever `r ≤ 33 / 32` and `(r * u 1)^2 ≥ 7 / 20`, `sub32AsmWallH u r < -1 / 50`. -/
lemma sub32Asm_wallH_lt_neg_of_s_ge {u : Euc 2} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 33 / 32)
    (hs : (7 / 20 : ℝ) ≤ (r * u 1) ^ 2) :
    sub32AsmWallH u r < -(1 / 50 : ℝ) := by
  have hst : (1 / 4 : ℝ) < Real.smoothTransition (4 * (r * u 1) ^ 2 - 1) :=
    lt_of_lt_of_le sub32Asm_smoothTransition_two_fifths_gt_quarter
      (Real.smoothTransition.monotone (by linarith))
  have hr2 : r ^ 2 ≤ (33 / 32 : ℝ) ^ 2 := by nlinarith
  unfold sub32AsmWallH; nlinarith

/-- **Quantitative Negative Wall Separation (`sub32Asm_wallH_sep_of_le_zero`)**:
if `1 < r₁ < r₂ ≤ 33 / 32` and `sub32AsmWallH u r₂ ≤ 0`, then
`sub32AsmWallH u r₁ ≤ -min (1 / 50) ((r₂ - r₁) / 98)`. -/
lemma sub32Asm_wallH_sep_of_le_zero {u : Euc 2} {r₁ r₂ : ℝ}
    (hr1 : 1 < r₁) (h12 : r₁ < r₂) (hr2 : r₂ ≤ 33 / 32)
    (hH2 : sub32AsmWallH u r₂ ≤ 0) :
    sub32AsmWallH u r₁ ≤ -min (1 / 50 : ℝ) ((r₂ - r₁) / 98) := by
  set s₁ := (r₁ * u 1) ^ 2
  set s₂ := (r₂ * u 1) ^ 2
  have hs2_gt : (1 / 4 : ℝ) < s₂ := by
    by_contra hle; push Not at hle
    have h0 : Real.smoothTransition (4 * s₂ - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    unfold sub32AsmWallH at hH2; dsimp only [s₂] at h0; rw [h0, mul_zero, sub_zero] at hH2
    nlinarith
  have hu1_sq_pos : 0 < u 1 ^ 2 := by
    have : s₂ = r₂ ^ 2 * u 1 ^ 2 := by dsimp only [s₂]; ring
    nlinarith [sq_nonneg r₂]
  have hs1_lt_s2 : s₁ < s₂ := by
    have h1 : s₁ = r₁ ^ 2 * u 1 ^ 2 := by dsimp only [s₁]; ring
    have h2 : s₂ = r₂ ^ 2 * u 1 ^ 2 := by dsimp only [s₂]; ring
    rw [h1, h2]; exact mul_lt_mul_of_pos_right (by nlinarith) hu1_sq_pos
  by_cases hs1_ge : (7 / 20 : ℝ) ≤ s₁
  · exact le_trans (sub32Asm_wallH_lt_neg_of_s_ge (by linarith) (by linarith) hs1_ge).le
      (neg_le_neg (min_le_left _ _))
  · push Not at hs1_ge
    have hs1_gt : (1 / 4 : ℝ) < s₁ := by
      by_contra hle; push Not at hle
      have hu1_lt : u 1 ^ 2 < 1 / 4 := by
        have h1 : r₁ ^ 2 * u 1 ^ 2 ≤ 1 / 4 := by dsimp only [s₁] at hle; nlinarith
        have hr1_gt1 : 1 < r₁ ^ 2 := by nlinarith
        have := mul_lt_mul_of_pos_right hr1_gt1 hu1_sq_pos
        linarith
      have hinv_gt4 : (4 : ℝ) < (u 1 ^ 2)⁻¹ := by
        rw [show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
        exact inv_strictAnti₀ hu1_sq_pos hu1_lt
      by_cases hs2_ge : (7 / 20 : ℝ) ≤ s₂
      · have h1 : s₂ = r₂ ^ 2 * u 1 ^ 2 := by dsimp only [s₂]; ring
        have h2 : r₂ ^ 2 * u 1 ^ 2 < (33 / 32 : ℝ) ^ 2 * (1 / 4) := by
          have hr2_sq : r₂ ^ 2 ≤ (33 / 32 : ℝ) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hr2_sq hu1_sq_pos.le]
        linarith
      · push Not at hs2_ge
        have hG2_le : sub32AsmWallG s₂ ≤ 4 := by
          have := sub32Asm_wallG_slope_bound le_rfl hs2_gt.le hs2_ge.le
          have hg4 : sub32AsmWallG (1 / 4 : ℝ) = 4 := by
            unfold sub32AsmWallG; rw [show 4 * (1 / 4 : ℝ) - 1 = 0 by norm_num, Real.smoothTransition.zero_of_nonpos le_rfl]; norm_num
          linarith
        have hH2_eq : sub32AsmWallH u r₂ = s₂ * ((u 1 ^ 2)⁻¹ - sub32AsmWallG s₂) :=
          sub32Asm_wallH_eq_mul_sub_wallG hu1_sq_pos (by linarith)
        rw [hH2_eq] at hH2; nlinarith
    have hH1_eq : sub32AsmWallH u r₁ = s₁ * ((u 1 ^ 2)⁻¹ - sub32AsmWallG s₁) :=
      sub32Asm_wallH_eq_mul_sub_wallG hu1_sq_pos (by linarith)
    by_cases hs2_ge : (7 / 20 : ℝ) ≤ s₂
    · have hinv_le : (u 1 ^ 2)⁻¹ ≤ (33 / 32 : ℝ) ^ 2 / (7 / 20 : ℝ) := by
        have h1 : s₂ = r₂ ^ 2 * u 1 ^ 2 := by dsimp only [s₂]; ring
        have hr2_sq : r₂ ^ 2 ≤ (33 / 32 : ℝ) ^ 2 := by nlinarith
        have h2 : (7 / 20 : ℝ) ≤ (33 / 32 : ℝ) ^ 2 * u 1 ^ 2 :=
          hs2_ge.trans (h1 ▸ mul_le_mul_of_nonneg_right hr2_sq hu1_sq_pos.le)
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 7 / 20), inv_mul_le_iff₀ hu1_sq_pos]; linarith
      have hG1_gt : (87 / 28 : ℝ) < sub32AsmWallG s₁ := by
        have hG720 : (87 / 28 : ℝ) < sub32AsmWallG (7 / 20 : ℝ) := by
          unfold sub32AsmWallG
          have hst := sub32Asm_smoothTransition_two_fifths_gt_quarter
          rw [show 4 * (7 / 20 : ℝ) - 1 = 2 / 5 by norm_num]; linarith
        have hsl := sub32Asm_wallG_slope_bound hs1_gt.le hs1_ge.le le_rfl
        linarith
      have : sub32AsmWallH u r₁ ≤ -(1 / 60 : ℝ) := by rw [hH1_eq]; nlinarith
      have hmin : (r₂ - r₁) / 98 ≤ 1 / 60 := by linarith
      exact le_trans this (by linarith [min_le_right (1 / 50 : ℝ) ((r₂ - r₁) / 98)])
    · push Not at hs2_ge
      have hH2_eq : sub32AsmWallH u r₂ = s₂ * ((u 1 ^ 2)⁻¹ - sub32AsmWallG s₂) :=
        sub32Asm_wallH_eq_mul_sub_wallG hu1_sq_pos (by linarith)
      have hinv_le : (u 1 ^ 2)⁻¹ ≤ sub32AsmWallG s₂ := by rw [hH2_eq] at hH2; nlinarith
      have hsl := sub32Asm_wallG_slope_bound hs1_gt.le hs1_lt_s2.le hs2_ge.le
      have hu1_ge : (1 / 8 : ℝ) < u 1 ^ 2 := by
        have h1 : s₁ = r₁ ^ 2 * u 1 ^ 2 := by dsimp only [s₁]; ring
        have hr1_sq : r₁ ^ 2 < 2 := by nlinarith
        have := mul_lt_mul_of_pos_right hr1_sq hu1_sq_pos
        linarith
      have hds : (1 / 4 : ℝ) * (r₂ - r₁) < s₂ - s₁ := by
        have h1 : s₂ - s₁ = (r₂ - r₁) * (r₂ + r₁) * u 1 ^ 2 := by dsimp only [s₁, s₂]; ring
        have h2 : 2 * (r₂ - r₁) < (r₂ - r₁) * (r₂ + r₁) := by nlinarith
        have h3 := mul_lt_mul_of_pos_left hu1_ge (by nlinarith : 0 < (r₂ - r₁) * (r₂ + r₁))
        rw [h1]; linarith
      have hH1_le : sub32AsmWallH u r₁ ≤ -((r₂ - r₁) / 98) := by rw [hH1_eq]; nlinarith
      exact hH1_le.trans (neg_le_neg (min_le_right _ _))

/-- **Quantitative Positive Wall Separation (`sub32Asm_wallH_sep_of_ge_zero`)**:
if `1 < r₁ < r₂ ≤ 33 / 32` and `0 ≤ sub32AsmWallH u r₁`, then `(r₂ - r₁) / 98 ≤ sub32AsmWallH u r₂`. -/
lemma sub32Asm_wallH_sep_of_ge_zero {u : Euc 2} {r₁ r₂ : ℝ}
    (hr1 : 1 < r₁) (h12 : r₁ < r₂) (hr2 : r₂ ≤ 33 / 32)
    (hH1 : 0 ≤ sub32AsmWallH u r₁) :
    (r₂ - r₁) / 98 ≤ sub32AsmWallH u r₂ := by
  set s₁ := (r₁ * u 1) ^ 2
  set s₂ := (r₂ * u 1) ^ 2
  by_cases hs2_le : s₂ ≤ 1 / 4
  · have h0 : Real.smoothTransition (4 * s₂ - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    unfold sub32AsmWallH; dsimp only [s₂] at h0; rw [h0, mul_zero, sub_zero]
    nlinarith
  · push Not at hs2_le
    have hu1_sq_pos : 0 < u 1 ^ 2 := by
      have : s₂ = r₂ ^ 2 * u 1 ^ 2 := by dsimp only [s₂]; ring
      nlinarith [sq_nonneg r₂]
    have hs1_lt_s2 : s₁ < s₂ := by
      have h1 : s₁ = r₁ ^ 2 * u 1 ^ 2 := by dsimp only [s₁]; ring
      have h2 : s₂ = r₂ ^ 2 * u 1 ^ 2 := by dsimp only [s₂]; ring
      rw [h1, h2]; exact mul_lt_mul_of_pos_right (by nlinarith) hu1_sq_pos
    have hs1_lt : s₁ < 7 / 20 := by
      by_contra hge; push Not at hge
      linarith [sub32Asm_wallH_lt_neg_of_s_ge (by linarith) (by linarith) hge]
    have hs2_lt : s₂ < 7 / 20 := by
      by_contra hge; push Not at hge
      have h2_bound : (7 / 20 : ℝ) ≤ (33 / 32 : ℝ) ^ 2 * u 1 ^ 2 := by
        have h1 : s₂ = r₂ ^ 2 * u 1 ^ 2 := by dsimp only [s₂]; ring
        have hr2_sq : r₂ ^ 2 ≤ (33 / 32 : ℝ) ^ 2 := by nlinarith
        exact hge.trans (h1 ▸ mul_le_mul_of_nonneg_right hr2_sq hu1_sq_pos.le)
      have hinv_le : (u 1 ^ 2)⁻¹ ≤ (33 / 32 : ℝ) ^ 2 / (7 / 20 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 7 / 20), inv_mul_le_iff₀ hu1_sq_pos]; linarith
      have hs1_gt : (1 / 4 : ℝ) < s₁ := by
        have h1 : s₁ = r₁ ^ 2 * u 1 ^ 2 := by dsimp only [s₁]; ring
        have h2 : (7 / 20 : ℝ) / (33 / 32 : ℝ) ^ 2 ≤ u 1 ^ 2 := by
          rwa [div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 32 : ℝ) ^ 2), mul_comm]
        have hr1_gt1 : 1 < r₁ ^ 2 := by nlinarith
        have h3 := mul_lt_mul_of_pos_right hr1_gt1 hu1_sq_pos
        linarith
      have hG1_gt : (87 / 28 : ℝ) < sub32AsmWallG s₁ := by
        have hG720 : (87 / 28 : ℝ) < sub32AsmWallG (7 / 20 : ℝ) := by
          unfold sub32AsmWallG
          have hst := sub32Asm_smoothTransition_two_fifths_gt_quarter
          rw [show 4 * (7 / 20 : ℝ) - 1 = 2 / 5 by norm_num]; linarith
        linarith [sub32Asm_wallG_slope_bound hs1_gt.le hs1_lt.le le_rfl]
      have hH1_eq : sub32AsmWallH u r₁ = s₁ * ((u 1 ^ 2)⁻¹ - sub32AsmWallG s₁) :=
        sub32Asm_wallH_eq_mul_sub_wallG hu1_sq_pos (by linarith)
      rw [hH1_eq] at hH1; nlinarith
    have hH2_eq : sub32AsmWallH u r₂ = s₂ * ((u 1 ^ 2)⁻¹ - sub32AsmWallG s₂) :=
      sub32Asm_wallH_eq_mul_sub_wallG hu1_sq_pos (by linarith)
    have hu1_ge : (1 / 8 : ℝ) < u 1 ^ 2 := by
      have h1 : s₂ = r₂ ^ 2 * u 1 ^ 2 := by dsimp only [s₂]; ring
      have hr2_sq : r₂ ^ 2 < 2 := by nlinarith
      have := mul_lt_mul_of_pos_right hr2_sq hu1_sq_pos
      linarith
    have hds : (1 / 4 : ℝ) * (r₂ - r₁) < s₂ - s₁ := by
      have h1 : s₂ - s₁ = (r₂ - r₁) * (r₂ + r₁) * u 1 ^ 2 := by dsimp only [s₁, s₂]; ring
      have h2 : 2 * (r₂ - r₁) < (r₂ - r₁) * (r₂ + r₁) := by nlinarith
      have h3 := mul_lt_mul_of_pos_left hu1_ge (by nlinarith : 0 < (r₂ - r₁) * (r₂ + r₁))
      rw [h1]; linarith
    by_cases hs1_gt : (1 / 4 : ℝ) < s₁
    · have hH1_eq : sub32AsmWallH u r₁ = s₁ * ((u 1 ^ 2)⁻¹ - sub32AsmWallG s₁) :=
        sub32Asm_wallH_eq_mul_sub_wallG hu1_sq_pos (by linarith)
      have hinv_ge : sub32AsmWallG s₁ ≤ (u 1 ^ 2)⁻¹ := by rw [hH1_eq] at hH1; nlinarith
      have hsl := sub32Asm_wallG_slope_bound hs1_gt.le hs1_lt_s2.le hs2_lt.le
      rw [hH2_eq]; nlinarith
    · push Not at hs1_gt
      have hs1_pos : 0 < s₁ := by
        have h1 : s₁ = r₁ ^ 2 * u 1 ^ 2 := by dsimp only [s₁]; ring
        rw [h1]; exact mul_pos (sq_pos_of_pos (by linarith)) hu1_sq_pos
      have hinv_gap : (8 / 49 : ℝ) * (1 / 4 - s₁) ≤ (u 1 ^ 2)⁻¹ - 4 := by
        have h1 : s₁ = r₁ ^ 2 * u 1 ^ 2 := by dsimp only [s₁]; ring
        have hr1_gt1 : 1 < r₁ ^ 2 := by nlinarith
        have hs1_gt_u1 : u 1 ^ 2 < s₁ := by
          rw [h1]; linarith [mul_lt_mul_of_pos_right hr1_gt1 hu1_sq_pos]
        have h2 : s₁⁻¹ < (u 1 ^ 2)⁻¹ := inv_strictAnti₀ hu1_sq_pos hs1_gt_u1
        have h3 : 16 * (1 / 4 - s₁) ≤ s₁⁻¹ - 4 := by
          rw [le_sub_iff_add_le, inv_eq_one_div, le_div_iff₀ hs1_pos]
          nlinarith [sq_nonneg (4 * s₁ - 1)]
        linarith
      have hG4 : sub32AsmWallG (1 / 4 : ℝ) = 4 := by
        unfold sub32AsmWallG
        rw [show 4 * (1 / 4 : ℝ) - 1 = 0 by norm_num, Real.smoothTransition.zero_of_nonpos le_rfl]; norm_num
      have hsl := sub32Asm_wallG_slope_bound le_rfl hs2_le.le hs2_lt.le
      rw [hG4] at hsl
      rw [hH2_eq]; nlinarith

/-- **Globally Continuous 2D Fiber Wall-Push (`sub32AsmWallFiberPush`)**:
fixes `w 1` identically, maps `closedBall 0 (1 + 2 * ε)` into itself unconditionally, equals `id` on
`1 + 7*ε/4 ≤ ‖w‖ ≤ 1 + 2*ε`, preserves `sub32AsmWallH u (1 + ε_s + ε_t0 * w 0) ≠ 0`, and clears the
exact wall zone `{‖w‖ ≤ 1 + ε ∧ H(u, r(x_L w 1)) ≤ 0 ∧ 0 ≤ H(u, r(x_R w 1))}` strictly outside
`closedBall 0 (1 + ε)`! -/
def sub32AsmWallFiberPush (ε_s ε_t0 ε δ_H η_H lam : ℝ) (u w : Euc 2) : Euc 2 :=
  let rOf : ℝ → ℝ := fun x => 1 + ε_s + ε_t0 * x
  let wL'' : ℝ := -Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - (w 1) ^ 2))
  let wR'' : ℝ := Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - (w 1) ^ 2))
  let xL : ℝ := -Real.sqrt (max 0 ((1 + (9 / 8 : ℝ) * ε) ^ 2 - (w 1) ^ 2))
  let xR : ℝ := Real.sqrt (max 0 ((1 + (9 / 8 : ℝ) * ε) ^ 2 - (w 1) ^ 2))
  let c : ℝ :=
    lam *
    Real.smoothTransition (((-(1 / 2 : ℝ)) - u 0) / (1 / 10 : ℝ)) *
    Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε - |w 1|) / (ε / 2)) *
    Real.smoothTransition ((-sub32AsmWallH u (rOf wL'')) / η_H) *
    Real.smoothTransition (sub32AsmWallH u (rOf wR'') / η_H)
  let t : ℝ := Real.smoothTransition ((sub32AsmWallH u (rOf (w 0)) + δ_H) / (2 * δ_H))
  WithLp.toLp 2 ![(1 - c) * w 0 + c * ((1 - t) * min (w 0) xL + t * max (w 0) xR), w 1]

lemma continuous_sub32AsmWallFiberPush_param {α : Type*} [TopologicalSpace α]
    (ε_s ε_t0 ε δ_H η_H : ℝ) {lam : α → ℝ} {u w : α → Euc 2}
    (hlam : Continuous lam) (hu : Continuous u) (hw : Continuous w) :
    Continuous (fun a => sub32AsmWallFiberPush ε_s ε_t0 ε δ_H η_H (lam a) (u a) (w a)) := by
  have hu0 : Continuous (fun a => (u a) 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hu
  have hw0 : Continuous (fun a => (w a) 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hw
  have hw1 : Continuous (fun a => (w a) 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hw
  have hwR'' : Continuous (fun a => Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))) :=
    Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub (hw1.pow 2)))
  have hwL'' : Continuous (fun a => -Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))) :=
    hwR''.neg
  have hxR : Continuous (fun a => Real.sqrt (max 0 ((1 + (9 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))) :=
    Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub (hw1.pow 2)))
  have hxL : Continuous (fun a => -Real.sqrt (max 0 ((1 + (9 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))) :=
    hxR.neg
  have hHL : Continuous (fun a => sub32AsmWallH (u a) (1 + ε_s + ε_t0 * (-Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))))) :=
    continuous_sub32AsmWallH_param hu (continuous_const.add (continuous_const.mul hwL''))
  have hHR : Continuous (fun a => sub32AsmWallH (u a) (1 + ε_s + ε_t0 * Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2)))) :=
    continuous_sub32AsmWallH_param hu (continuous_const.add (continuous_const.mul hwR''))
  have hH0 : Continuous (fun a => sub32AsmWallH (u a) (1 + ε_s + ε_t0 * (w a) 0)) :=
    continuous_sub32AsmWallH_param hu (continuous_const.add (continuous_const.mul hw0))
  have hc : Continuous (fun a =>
      lam a *
      Real.smoothTransition (((-(1 / 2 : ℝ)) - (u a) 0) / (1 / 10 : ℝ)) *
      Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε - |(w a) 1|) / (ε / 2)) *
      Real.smoothTransition ((-sub32AsmWallH (u a) (1 + ε_s + ε_t0 * (-Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))))) / η_H) *
      Real.smoothTransition (sub32AsmWallH (u a) (1 + ε_s + ε_t0 * Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))) / η_H)) :=
    (((hlam.mul (Real.smoothTransition.continuous.comp ((continuous_const.sub hu0).div_const _))).mul
      (Real.smoothTransition.continuous.comp ((continuous_const.sub hw1.abs).div_const _))).mul
      (Real.smoothTransition.continuous.comp (hHL.neg.div_const _))).mul
      (Real.smoothTransition.continuous.comp (hHR.div_const _))
  have ht : Continuous (fun a => Real.smoothTransition ((sub32AsmWallH (u a) (1 + ε_s + ε_t0 * (w a) 0) + δ_H) / (2 * δ_H))) :=
    Real.smoothTransition.continuous.comp ((hH0.add continuous_const).div_const _)
  have hfst : Continuous (fun a =>
      (1 - (lam a *
        Real.smoothTransition (((-(1 / 2 : ℝ)) - (u a) 0) / (1 / 10 : ℝ)) *
        Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε - |(w a) 1|) / (ε / 2)) *
        Real.smoothTransition ((-sub32AsmWallH (u a) (1 + ε_s + ε_t0 * (-Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))))) / η_H) *
        Real.smoothTransition (sub32AsmWallH (u a) (1 + ε_s + ε_t0 * Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))) / η_H))) * (w a) 0 +
      (lam a *
        Real.smoothTransition (((-(1 / 2 : ℝ)) - (u a) 0) / (1 / 10 : ℝ)) *
        Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε - |(w a) 1|) / (ε / 2)) *
        Real.smoothTransition ((-sub32AsmWallH (u a) (1 + ε_s + ε_t0 * (-Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))))) / η_H) *
        Real.smoothTransition (sub32AsmWallH (u a) (1 + ε_s + ε_t0 * Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))) / η_H)) *
        ((1 - Real.smoothTransition ((sub32AsmWallH (u a) (1 + ε_s + ε_t0 * (w a) 0) + δ_H) / (2 * δ_H))) *
          min ((w a) 0) (-Real.sqrt (max 0 ((1 + (9 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))) +
         Real.smoothTransition ((sub32AsmWallH (u a) (1 + ε_s + ε_t0 * (w a) 0) + δ_H) / (2 * δ_H)) *
          max ((w a) 0) (Real.sqrt (max 0 ((1 + (9 / 8 : ℝ) * ε) ^ 2 - ((w a) 1) ^ 2))))) :=
    ((continuous_const.sub hc).mul hw0).add
      (hc.mul (((continuous_const.sub ht).mul (hw0.min hxL)).add (ht.mul (hw0.max hxR))))
  change Continuous (fun a => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![_, (w a) 1])
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hfst
  · exact hw1

lemma sub32AsmWallFiberPush_apply1 (ε_s ε_t0 ε δ_H η_H lam : ℝ) (u w : Euc 2) :
    sub32AsmWallFiberPush ε_s ε_t0 ε δ_H η_H lam u w 1 = w 1 := rfl

lemma sub32AsmWallFiberPush_zero (ε_s ε_t0 ε δ_H η_H : ℝ) (u w : Euc 2) :
    sub32AsmWallFiberPush ε_s ε_t0 ε δ_H η_H 0 u w = w := by
  ext i; fin_cases i
  · change (1 - 0 * _ * _ * _ * _) * w 0 + (0 * _ * _ * _ * _) * _ = w 0; ring
  · rfl

set_option maxHeartbeats 800000 in
/-- Core invariant, identity-on-outer-collar, wall-avoidance, and wall-zone clearing properties of
`sub32AsmWallFiberPush`! -/
theorem sub32AsmWallFiberPush_props
    {ε_s ε_t0 ε δ_H η_H lam : ℝ}
    (hεs0 : 0 < ε_s) (hεs64 : ε_s ≤ 1 / 64)
    (hεt0 : 0 < ε_t0) (hεt0_le : ε_t0 ≤ ε_s / 4)
    (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 16)
    (hηH0 : 0 < η_H) (hηH_le : η_H ≤ min (1 / 50 : ℝ) (ε_t0 * ε / (4 * 98)))
    (hδH0 : 0 < δ_H) (hδH_le : δ_H ≤ min (1 / 50 : ℝ) (ε_t0 * ε / (16 * 98)))
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {u w : Euc 2} (hw_le : ‖w‖ ≤ 1 + 2 * ε) :
    let w' := sub32AsmWallFiberPush ε_s ε_t0 ε δ_H η_H lam u w
    ‖w'‖ ≤ 1 + 2 * ε ∧
    (1 + (7 / 4 : ℝ) * ε ≤ ‖w‖ → w' = w) ∧
    (δ_H ≤ |sub32AsmWallH u (1 + ε_s + ε_t0 * w 0)| →
      sub32AsmWallH u (1 + ε_s + ε_t0 * w' 0) ≠ 0 ∧
      (lam = 1 → u 0 ≤ -(3 / 5 : ℝ) → |w 1| ≤ 1 + ε →
        sub32AsmWallH u (1 + ε_s + ε_t0 * (-Real.sqrt (max 0 ((1 + ε) ^ 2 - (w 1) ^ 2)))) ≤ 0 →
        0 ≤ sub32AsmWallH u (1 + ε_s + ε_t0 * Real.sqrt (max 0 ((1 + ε) ^ 2 - (w 1) ^ 2))) →
        1 + ε < ‖w'‖)) := by
  intro w'
  set rOf : ℝ → ℝ := fun x => 1 + ε_s + ε_t0 * x
  have hrOf_bounds : ∀ x : ℝ, |x| ≤ 1 + 2 * ε → 1 < rOf x ∧ rOf x ≤ 33 / 32 := fun x hx => by
    have h1 := abs_le.mp hx
    dsimp only [rOf]; constructor <;> nlinarith only [hεs0, hεs64, hεt0, hεt0_le, hε0, hε16, h1.1, h1.2]
  set wL'' := -Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - (w 1) ^ 2))
  set wR'' := Real.sqrt (max 0 ((1 + (13 / 8 : ℝ) * ε) ^ 2 - (w 1) ^ 2))
  set xL := -Real.sqrt (max 0 ((1 + (9 / 8 : ℝ) * ε) ^ 2 - (w 1) ^ 2))
  set xR := Real.sqrt (max 0 ((1 + (9 / 8 : ℝ) * ε) ^ 2 - (w 1) ^ 2))
  set f1 := Real.smoothTransition (((-(1 / 2 : ℝ)) - u 0) / (1 / 10 : ℝ))
  set f2 := Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε - |w 1|) / (ε / 2))
  set f3 := Real.smoothTransition ((-sub32AsmWallH u (rOf wL'')) / η_H)
  set f4 := Real.smoothTransition (sub32AsmWallH u (rOf wR'') / η_H)
  set c := lam * f1 * f2 * f3 * f4
  set t := Real.smoothTransition ((sub32AsmWallH u (rOf (w 0)) + δ_H) / (2 * δ_H))
  have hf1_0 : 0 ≤ f1 := Real.smoothTransition.nonneg _
  have hf1_1 : f1 ≤ 1 := Real.smoothTransition.le_one _
  have hf2_0 : 0 ≤ f2 := Real.smoothTransition.nonneg _
  have hf2_1 : f2 ≤ 1 := Real.smoothTransition.le_one _
  have hf3_0 : 0 ≤ f3 := Real.smoothTransition.nonneg _
  have hf3_1 : f3 ≤ 1 := Real.smoothTransition.le_one _
  have hf4_0 : 0 ≤ f4 := Real.smoothTransition.nonneg _
  have hf4_1 : f4 ≤ 1 := Real.smoothTransition.le_one _
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam0 hf1_0) hf2_0) hf3_0) hf4_0
  have hc1 : c ≤ 1 := by
    have ha : lam * f1 ≤ 1 := by nlinarith only [hlam0, hlam1, hf1_0, hf1_1]
    have hb : lam * f1 * f2 ≤ 1 := by nlinarith only [mul_nonneg hlam0 hf1_0, ha, hf2_0, hf2_1]
    have hd : lam * f1 * f2 * f3 ≤ 1 := by
      nlinarith only [mul_nonneg (mul_nonneg hlam0 hf1_0) hf2_0, hb, hf3_0, hf3_1]
    exact by nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hlam0 hf1_0) hf2_0) hf3_0, hd, hf4_0, hf4_1]
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := (sub32Asm_norm_sq_euc2 w).symm
  have hw1_le : |w 1| ≤ 1 + 2 * ε := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw_le
  have hw0_le : |w 0| ≤ 1 + 2 * ε := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw_le
  have hmax_le_2 : max 0 ((1 + (9 / 8 : ℝ) * ε) ^ 2 - w 1 ^ 2) ≤ (1 + 2 * ε) ^ 2 - w 1 ^ 2 := by
    refine max_le ?_ ?_
    · have : w 1 ^ 2 ≤ (1 + 2 * ε) ^ 2 := by rw [← sq_abs]; nlinarith only [hw1_le, abs_nonneg (w 1), hε0]
      linarith
    · nlinarith only [hε0]
  have hxR_sq : xR ^ 2 ≤ (1 + 2 * ε) ^ 2 - w 1 ^ 2 := by
    dsimp only [xR]; rw [Real.sq_sqrt (le_max_left _ _)]; exact hmax_le_2
  have hw0_sq_le : w 0 ^ 2 ≤ (1 + 2 * ε) ^ 2 - w 1 ^ 2 := by
    nlinarith only [hw_sq, hw_le, norm_nonneg w, hε0]
  set B := Real.sqrt ((1 + 2 * ε) ^ 2 - w 1 ^ 2)
  have hB_sq : B ^ 2 = (1 + 2 * ε) ^ 2 - w 1 ^ 2 := Real.sq_sqrt (by nlinarith only [hw0_sq_le, sq_nonneg (w 0)])
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hw0_B : -B ≤ w 0 ∧ w 0 ≤ B := by
    constructor <;> nlinarith only [hw0_sq_le, hB_sq, hB_nn, sq_nonneg (w 0 - B), sq_nonneg (w 0 + B)]
  have hxR_B : xR ≤ B := by
    have : 0 ≤ xR := Real.sqrt_nonneg _
    nlinarith only [hxR_sq, hB_sq, hB_nn, this]
  have hxL_B : -B ≤ xL := by dsimp only [xL]; linarith
  have hmin_B : -B ≤ min (w 0) xL ∧ min (w 0) xL ≤ B :=
    ⟨le_min hw0_B.1 hxL_B, (min_le_left _ _).trans hw0_B.2⟩
  have hmax_B : -B ≤ max (w 0) xR ∧ max (w 0) xR ≤ B :=
    ⟨hw0_B.1.trans (le_max_left _ _), max_le hw0_B.2 hxR_B⟩
  have hw'0_eq : w' 0 = (1 - c) * w 0 + c * ((1 - t) * min (w 0) xL + t * max (w 0) xR) := rfl
  have hw'1_eq : w' 1 = w 1 := rfl
  have hw'0_B : -B ≤ w' 0 ∧ w' 0 ≤ B := by
    have hm1 : -B ≤ (1 - t) * min (w 0) xL + t * max (w 0) xR := by
      nlinarith only [ht0, ht1, hmin_B.1, hmax_B.1]
    have hm2 : (1 - t) * min (w 0) xL + t * max (w 0) xR ≤ B := by
      nlinarith only [ht0, ht1, hmin_B.2, hmax_B.2]
    rw [hw'0_eq]; constructor <;> nlinarith only [hc0, hc1, hw0_B.1, hw0_B.2, hm1, hm2]
  have hnorm_w' : ‖w'‖ ≤ 1 + 2 * ε := by
    have h1 : w' 0 ^ 2 ≤ B ^ 2 := by nlinarith only [hw'0_B.1, hw'0_B.2]
    have h2 : ‖w'‖ ^ 2 ≤ (1 + 2 * ε) ^ 2 := by rw [sub32Asm_norm_sq_euc2, hw'1_eq]; linarith
    nlinarith only [h2, norm_nonneg w', hε0]
  refine ⟨hnorm_w', ?_, ?_⟩
  · -- Identity on `1 + 7*ε/4 ≤ ‖w‖`:
    intro hge
    by_cases hc0_eq : c = 0
    · ext i; fin_cases i
      · change w' 0 = w 0; rw [hw'0_eq, hc0_eq]; ring
      · rfl
    · have hf2_pos : 0 < f2 := by
        by_contra hle; push Not at hle
        have hf20 : f2 = 0 := le_antisymm hle hf2_0
        exact hc0_eq (by dsimp only [c]; rw [hf20]; ring)
      have hf3_pos : 0 < f3 := by
        by_contra hle; push Not at hle
        have hf30 : f3 = 0 := le_antisymm hle hf3_0
        exact hc0_eq (by dsimp only [c]; rw [hf30]; ring)
      have hf4_pos : 0 < f4 := by
        by_contra hle; push Not at hle
        have hf40 : f4 = 0 := le_antisymm hle hf4_0
        exact hc0_eq (by dsimp only [c]; rw [hf40]; ring)
      have hw1_lt : |w 1| < 1 + (3 / 2 : ℝ) * ε := by
        by_contra hge1; push Not at hge1
        have : f2 = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [hge1]) (by linarith only [hε0]))
        linarith only [this, hf2_pos]
      have hHL_neg : sub32AsmWallH u (rOf wL'') < 0 := by
        by_contra hge0; push Not at hge0
        have : f3 = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [hge0]) hηH0.le)
        linarith only [this, hf3_pos]
      have hHR_pos : 0 < sub32AsmWallH u (rOf wR'') := by
        by_contra hle0; push Not at hle0
        have : f4 = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [hle0]) hηH0.le)
        linarith only [this, hf4_pos]
      have hw1_sq_lt : w 1 ^ 2 < (1 + (3 / 2 : ℝ) * ε) ^ 2 := by
        rw [← sq_abs]; nlinarith only [hw1_lt, abs_nonneg (w 1), hε0]
      have hsq'' : wR'' ^ 2 = (1 + (13 / 8 : ℝ) * ε) ^ 2 - w 1 ^ 2 := by
        dsimp only [wR'']; rw [max_eq_right (by nlinarith only [hw1_sq_lt, hε0]), Real.sq_sqrt (by nlinarith only [hw1_sq_lt, hε0])]
      have hxR_le_wR'' : xR ≤ wR'' :=
        Real.sqrt_le_sqrt (max_le_max le_rfl (by nlinarith only [hε0]))
      have hwR''_nn : 0 ≤ wR'' := Real.sqrt_nonneg _
      have hwR''_le : wR'' ≤ 1 + 2 * ε := by nlinarith only [hsq'', sq_nonneg (w 1), hwR''_nn, hε0]
      have hw0_ge : (1 + (7 / 4 : ℝ) * ε) ^ 2 - w 1 ^ 2 ≤ w 0 ^ 2 := by
        nlinarith only [hw_sq, hge, norm_nonneg w, hε0]
      have hgap_w : wR'' + ε / 16 ≤ |w 0| := by
        have h1 : (wR'' + ε / 16) ^ 2 ≤ w 0 ^ 2 := by
          have : wR'' ≤ 1 + (13 / 8 : ℝ) * ε := by nlinarith only [hsq'', sq_nonneg (w 1), hwR''_nn, hε0]
          nlinarith only [hsq'', hw0_ge, this, hε0, hε16, hwR''_nn]
        rw [← sq_abs (w 0)] at h1; nlinarith only [h1, abs_nonneg (w 0), hwR''_nn, hε0]
      rcases le_or_gt (w 0) 0 with hneg | hpos
      · have hw0_le_L : w 0 ≤ wL'' - ε / 16 := by
          rw [abs_of_nonpos hneg] at hgap_w; dsimp only [wL'']; linarith only [hgap_w]
        have hsep := sub32Asm_wallH_sep_of_le_zero
          (hrOf_bounds (w 0) hw0_le).1 (by dsimp only [rOf]; nlinarith only [hw0_le_L, hεt0, hε0])
          (hrOf_bounds wL'' (by rw [abs_of_nonpos (by dsimp only [wL'']; linarith only [hwR''_nn])]; dsimp only [wL'']; linarith only [hwR''_le])).2
          hHL_neg.le
        have hr_diff : rOf wL'' - rOf (w 0) ≥ ε_t0 * ε / 16 := by
          dsimp only [rOf]; nlinarith only [hw0_le_L, hεt0]
        have hH0_le : sub32AsmWallH u (rOf (w 0)) ≤ -δ_H := by
          have : δ_H ≤ min (1 / 50 : ℝ) ((rOf wL'' - rOf (w 0)) / 98) :=
            hδH_le.trans (min_le_min le_rfl (by linarith only [hr_diff]))
          linarith only [this, hsep]
        have ht_eq0 : t = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [hH0_le]) (by linarith only [hδH0]))
        have hmin_eq : min (w 0) xL = w 0 := min_eq_left (by dsimp only [xL, wL''] at *; linarith only [hw0_le_L, hxR_le_wR'', hε0])
        ext i; fin_cases i
        · change w' 0 = w 0; rw [hw'0_eq, ht_eq0, hmin_eq]; ring
        · rfl
      · have hw0_ge_R : wR'' + ε / 16 ≤ w 0 := by rw [abs_of_pos hpos] at hgap_w; linarith only [hgap_w]
        have hsep := sub32Asm_wallH_sep_of_ge_zero
          (hrOf_bounds wR'' (by rw [abs_of_nonneg hwR''_nn]; exact hwR''_le)).1
          (by dsimp only [rOf]; nlinarith only [hw0_ge_R, hεt0, hε0]) (hrOf_bounds (w 0) hw0_le).2 hHR_pos.le
        have hr_diff : rOf (w 0) - rOf wR'' ≥ ε_t0 * ε / 16 := by
          dsimp only [rOf]; nlinarith only [hw0_ge_R, hεt0]
        have hH0_ge : δ_H ≤ sub32AsmWallH u (rOf (w 0)) := by
          have : δ_H ≤ ε_t0 * ε / (16 * 98) := hδH_le.trans (min_le_right _ _)
          linarith only [this, hsep, hr_diff]
        have ht_eq1 : t = 1 := Real.smoothTransition.one_of_one_le
          (by rw [one_le_div (by linarith only [hδH0])]; linarith only [hH0_ge])
        have hmax_eq : max (w 0) xR = w 0 := max_eq_left (by linarith only [hw0_ge_R, hxR_le_wR'', hε0])
        ext i; fin_cases i
        · change w' 0 = w 0; rw [hw'0_eq, ht_eq1, hmax_eq]; ring
        · rfl
  · -- Wall avoidance + clearing on `|sub32AsmWallH u (rOf (w 0))| ≥ δ_H`:
    intro hgap
    have hw'0_abs : |w' 0| ≤ 1 + 2 * ε := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w' 0).trans hnorm_w'
    have hc_eq_one_on_wall :
        lam = 1 → u 0 ≤ -(3 / 5 : ℝ) → |w 1| ≤ 1 + ε →
        sub32AsmWallH u (rOf (-Real.sqrt (max 0 ((1 + ε) ^ 2 - (w 1) ^ 2)))) ≤ 0 →
        0 ≤ sub32AsmWallH u (rOf (Real.sqrt (max 0 ((1 + ε) ^ 2 - (w 1) ^ 2)))) →
        c = 1 := fun hlam hu0 hw1_1 hHLo hHHi => by
      have hw1_sq_le : w 1 ^ 2 ≤ (1 + ε) ^ 2 := by rw [← sq_abs]; nlinarith only [hw1_1, abs_nonneg (w 1), hε0]
      set x0 := Real.sqrt (max 0 ((1 + ε) ^ 2 - w 1 ^ 2))
      have hx0_sq : x0 ^ 2 = (1 + ε) ^ 2 - w 1 ^ 2 := by
        dsimp only [x0]; rw [max_eq_right (by linarith only [hw1_sq_le]), Real.sq_sqrt (by linarith only [hw1_sq_le])]
      have hwR''_sq : wR'' ^ 2 = (1 + (13 / 8 : ℝ) * ε) ^ 2 - w 1 ^ 2 := by
        dsimp only [wR'']; rw [max_eq_right (by nlinarith only [hw1_sq_le, hε0]), Real.sq_sqrt (by nlinarith only [hw1_sq_le, hε0])]
      have hx0_nn : 0 ≤ x0 := Real.sqrt_nonneg _
      have hwR''_nn : 0 ≤ wR'' := Real.sqrt_nonneg _
      have hx0_le : x0 ≤ 1 + ε := by nlinarith only [hx0_sq, sq_nonneg (w 1), hx0_nn, hε0]
      have hwR''_le : wR'' ≤ 1 + (13 / 8 : ℝ) * ε := by nlinarith only [hwR''_sq, sq_nonneg (w 1), hwR''_nn, hε0]
      have hgap_x : x0 + ε / 4 ≤ wR'' := by
        have h1 : (x0 + ε / 4) ^ 2 ≤ wR'' ^ 2 := by nlinarith only [hx0_sq, hwR''_sq, hx0_le, hε0, hε16]
        nlinarith only [h1, hx0_nn, hwR''_nn, hε0]
      have hsepL := sub32Asm_wallH_sep_of_le_zero
        (hrOf_bounds wL'' (by rw [abs_of_nonpos (by dsimp only [wL'']; linarith only [hwR''_nn])]; dsimp only [wL'']; linarith only [hwR''_le, hε0])).1
        (by dsimp only [rOf, wL'']; nlinarith only [hgap_x, hεt0, hε0])
        (hrOf_bounds (-x0) (by rw [abs_neg, abs_of_nonneg hx0_nn]; linarith only [hx0_le, hε0])).2 hHLo
      have hsepR := sub32Asm_wallH_sep_of_ge_zero
        (hrOf_bounds x0 (by rw [abs_of_nonneg hx0_nn]; linarith only [hx0_le, hε0])).1
        (by dsimp only [rOf]; nlinarith only [hgap_x, hεt0, hε0])
        (hrOf_bounds wR'' (by rw [abs_of_nonneg hwR''_nn]; linarith only [hwR''_le, hε0])).2 hHHi
      have hrL : rOf (-x0) - rOf wL'' ≥ ε_t0 * ε / 4 := by dsimp only [rOf, wL'']; nlinarith only [hgap_x, hεt0]
      have hrR : rOf wR'' - rOf x0 ≥ ε_t0 * ε / 4 := by dsimp only [rOf]; nlinarith only [hgap_x, hεt0]
      have hf1_eq1 : f1 = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hu0])
      have hf2_eq1 : f2 = 1 := Real.smoothTransition.one_of_one_le (by rw [one_le_div (by linarith only [hε0])]; linarith only [hw1_1, hε0])
      have hf3_eq1 : f3 = 1 := Real.smoothTransition.one_of_one_le
        (by rw [one_le_div hηH0]; have := hηH_le.trans (min_le_min le_rfl (by linarith only [hrL] : ε_t0 * ε / (4 * 98) ≤ (rOf (-x0) - rOf wL'') / 98)); linarith only [this, hsepL])
      have hf4_eq1 : f4 = 1 := Real.smoothTransition.one_of_one_le
        (by rw [one_le_div hηH0]; have := hηH_le.trans (min_le_right _ _); linarith only [this, hsepR, hrR])
      dsimp only [c]; rw [hlam, hf1_eq1, hf2_eq1, hf3_eq1, hf4_eq1]; ring
    rcases le_or_gt (sub32AsmWallH u (rOf (w 0))) 0 with hneg | hpos
    · have hle_d : sub32AsmWallH u (rOf (w 0)) ≤ -δ_H := by rw [abs_of_nonpos hneg] at hgap; linarith only [hgap]
      have ht_eq0 : t = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith only [hle_d]) (by linarith only [hδH0]))
      have hw'0_le : w' 0 ≤ w 0 := by
        rw [hw'0_eq, ht_eq0]; nlinarith only [hc0, min_le_left (w 0) xL]
      refine ⟨?_, fun hlam hu0 hw1_1 hHLo hHHi => ?_⟩
      · rcases eq_or_lt_of_le hw'0_le with heq | hlt
        · rw [heq]; linarith only [hle_d, hδH0]
        · have hsep := sub32Asm_wallH_sep_of_le_zero (hrOf_bounds (w' 0) hw'0_abs).1
            (by dsimp only [rOf]; nlinarith only [hlt, hεt0]) (hrOf_bounds (w 0) hw0_le).2 hneg
          have hpos_m : 0 < min (1 / 50 : ℝ) ((rOf (w 0) - rOf (w' 0)) / 98) :=
            lt_min (by norm_num) (by dsimp only [rOf]; nlinarith only [hlt, hεt0])
          linarith only [hsep, hpos_m]
      · have hc1_eq := hc_eq_one_on_wall hlam hu0 hw1_1 hHLo hHHi
        have hw'0_xL : w' 0 ≤ xL := by rw [hw'0_eq, hc1_eq, ht_eq0]; simp
        have hxL_sq : xL ^ 2 = (1 + (9 / 8 : ℝ) * ε) ^ 2 - w 1 ^ 2 := by
          have hw1_sq : w 1 ^ 2 ≤ (1 + ε) ^ 2 := by rw [← sq_abs]; nlinarith only [hw1_1, abs_nonneg (w 1), hε0]
          dsimp only [xL]; rw [neg_sq, max_eq_right (by nlinarith only [hw1_sq, hε0]), Real.sq_sqrt (by nlinarith only [hw1_sq, hε0])]
        have hw'0_sq : xL ^ 2 ≤ w' 0 ^ 2 := by
          have hxL_np : xL ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
          nlinarith only [hw'0_xL, hxL_np]
        have hnsq : (1 + (9 / 8 : ℝ) * ε) ^ 2 ≤ ‖w'‖ ^ 2 := by
          rw [sub32Asm_norm_sq_euc2, hw'1_eq]; linarith only [hxL_sq, hw'0_sq]
        nlinarith only [hnsq, norm_nonneg w', hε0]
    · have hge_d : δ_H ≤ sub32AsmWallH u (rOf (w 0)) := by rw [abs_of_pos hpos] at hgap; linarith only [hgap]
      have ht_eq1 : t = 1 := Real.smoothTransition.one_of_one_le
        (by rw [one_le_div (by linarith only [hδH0])]; linarith only [hge_d])
      have hw'0_ge : w 0 ≤ w' 0 := by
        rw [hw'0_eq, ht_eq1]; nlinarith only [hc0, le_max_left (w 0) xR]
      refine ⟨?_, fun hlam hu0 hw1_1 hHLo hHHi => ?_⟩
      · rcases eq_or_lt_of_le hw'0_ge with heq | hlt
        · rw [← heq]; linarith only [hge_d, hδH0]
        · have hsep := sub32Asm_wallH_sep_of_ge_zero (hrOf_bounds (w 0) hw0_le).1
            (by dsimp only [rOf]; nlinarith only [hlt, hεt0]) (hrOf_bounds (w' 0) hw'0_abs).2 hpos.le
          have hpos_d : 0 < (rOf (w' 0) - rOf (w 0)) / 98 := by dsimp only [rOf]; nlinarith only [hlt, hεt0]
          linarith only [hsep, hpos_d]
      · have hc1_eq := hc_eq_one_on_wall hlam hu0 hw1_1 hHLo hHHi
        have hw'0_xR : xR ≤ w' 0 := by rw [hw'0_eq, hc1_eq, ht_eq1]; simp
        have hxR_sq' : xR ^ 2 = (1 + (9 / 8 : ℝ) * ε) ^ 2 - w 1 ^ 2 := by
          have hw1_sq : w 1 ^ 2 ≤ (1 + ε) ^ 2 := by rw [← sq_abs]; nlinarith only [hw1_1, abs_nonneg (w 1), hε0]
          dsimp only [xR]; rw [max_eq_right (by nlinarith only [hw1_sq, hε0]), Real.sq_sqrt (by nlinarith only [hw1_sq, hε0])]
        have hw'0_sq : xR ^ 2 ≤ w' 0 ^ 2 := by
          have hxR_nn : 0 ≤ xR := Real.sqrt_nonneg _
          nlinarith only [hw'0_xR, hxR_nn]
        have hnsq : (1 + (9 / 8 : ℝ) * ε) ^ 2 ≤ ‖w'‖ ^ 2 := by
          rw [sub32Asm_norm_sq_euc2, hw'1_eq]; linarith only [hxR_sq', hw'0_sq]
        nlinarith only [hnsq, norm_nonneg w', hε0]

/-- **4-Line Radial Pushout Wall-Clearance Miracle (`sub32Asm_radialPush_off_wall`)**:
whenever `0 < ‖w‖ ≤ 1 + ε / 2` lies OUTSIDE the wall zone
`{H(u, r(x_L w 1)) ≤ 0 ∧ 0 ≤ H(u, r(x_R w 1))}` (at radius `1 + ε`), the ENTIRE radial pushout
`s • w` (`1 ≤ s ≤ (1 + ε / 2) / ‖w‖`) strictly avoids `sub32AsmWallH u (1 + ε_s + ε_t0 * (s • w) 0) = 0`! -/
theorem sub32Asm_radialPush_off_wall
    {ε_s ε_t0 ε : ℝ}
    (hεs0 : 0 < ε_s) (hεs64 : ε_s ≤ 1 / 64)
    (hεt0 : 0 < ε_t0) (hεt0_le : ε_t0 ≤ ε_s / 4)
    (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 16)
    {u w : Euc 2} (_hw_pos : 0 < ‖w‖) (hw_le : ‖w‖ ≤ 1 + ε / 2)
    (hOff : ¬ (sub32AsmWallH u (1 + ε_s + ε_t0 * (-Real.sqrt (max 0 ((1 + ε) ^ 2 - (w 1) ^ 2)))) ≤ 0 ∧
               0 ≤ sub32AsmWallH u (1 + ε_s + ε_t0 * Real.sqrt (max 0 ((1 + ε) ^ 2 - (w 1) ^ 2)))))
    {s : ℝ} (hs1 : 1 ≤ s) (hs_hi : s * ‖w‖ ≤ 1 + ε / 2) :
    sub32AsmWallH u (1 + ε_s + ε_t0 * (s • w) 0) ≠ 0 := by
  set x0 := Real.sqrt (max 0 ((1 + ε) ^ 2 - (w 1) ^ 2))
  have hw1_le : |w 1| ≤ 1 + ε / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw_le
  have hw1_sq_le : w 1 ^ 2 ≤ (1 + ε / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 1)]
  have hx0_sq : x0 ^ 2 = (1 + ε) ^ 2 - w 1 ^ 2 := by
    dsimp only [x0]; rw [max_eq_right (by nlinarith), Real.sq_sqrt (by nlinarith)]
  have hx0_nn : 0 ≤ x0 := Real.sqrt_nonneg _
  have hx0_le : x0 ≤ 1 + ε := by nlinarith [hx0_sq, sq_nonneg (w 1)]
  have hsw0_sq : ((s • w) 0) ^ 2 < x0 ^ 2 := by
    have h1 : (s • w) 0 = s * w 0 := rfl
    have h2 : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := (sub32Asm_norm_sq_euc2 w).symm
    have h3 : (s * w 0) ^ 2 + (s * w 1) ^ 2 = (s * ‖w‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, ← mul_add, h2]
    have h4 : w 1 ^ 2 ≤ (s * w 1) ^ 2 := by
      have hs_sq : 1 ≤ s ^ 2 := by nlinarith only [hs1]
      rw [mul_pow]; nlinarith only [hs_sq, sq_nonneg (w 1)]
    have h5 : (s * ‖w‖) ^ 2 ≤ (1 + ε / 2) ^ 2 := by
      nlinarith only [hs_hi, mul_nonneg (by linarith : 0 ≤ s) (norm_nonneg w), hε0]
    rw [h1, hx0_sq]; nlinarith only [h3, h4, h5, hε0]
  have hsw0_lt : -x0 < (s • w) 0 ∧ (s • w) 0 < x0 := by
    constructor <;> nlinarith [sq_nonneg ((s • w) 0 + x0), sq_nonneg ((s • w) 0 - x0)]
  have hr_bounds : ∀ x : ℝ, |x| ≤ 1 + ε → 1 < 1 + ε_s + ε_t0 * x ∧ 1 + ε_s + ε_t0 * x ≤ 33 / 32 := fun x hx => by
    have := abs_le.mp hx; constructor <;> nlinarith
  have hsw0_abs : |(s • w) 0| ≤ 1 + ε := abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hL : sub32AsmWallH u (1 + ε_s + ε_t0 * (-x0)) ≤ 0
  · have hR : sub32AsmWallH u (1 + ε_s + ε_t0 * x0) < 0 := lt_of_not_ge fun h => hOff ⟨hL, h⟩
    have hsep := sub32Asm_wallH_sep_of_le_zero
      (hr_bounds ((s • w) 0) hsw0_abs).1 (by nlinarith)
      (hr_bounds x0 (by rw [abs_of_nonneg hx0_nn]; exact hx0_le)).2 hR.le
    have hpos : 0 < min (1 / 50 : ℝ) ((1 + ε_s + ε_t0 * x0 - (1 + ε_s + ε_t0 * (s • w) 0)) / 98) :=
      lt_min (by norm_num) (by nlinarith)
    linarith
  · push Not at hL
    have hsep := sub32Asm_wallH_sep_of_ge_zero
      (hr_bounds (-x0) (by rw [abs_neg, abs_of_nonneg hx0_nn]; exact hx0_le)).1
      (by nlinarith) (hr_bounds ((s • w) 0) hsw0_abs).2 hL.le
    nlinarith only [hsep, hsw0_lt.1, hεt0]

end HorizVPush2D

/-! ## Section 2: Manifold `v6StepDKbB` Avoidance & Open-Base Clearance (`sub32Asm_open_cap_disj_v6KbB`) -/

section ManifoldWallAndOpenBase

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Manifold-Level Full `v6StepDKbB` Avoidance on Stage-1 `.parallelTorus` Extensions**:
Under `SwarmOblig2BStage1KindClear S1`, `V0Stage1ExtClear S1`, and `hCorner_pw`, a point
`torusThickMap θ φ v` avoids FULL `‖w‖ ≤ 1` `v6StepDKbB Qv` whenever EITHER
`v 0 ≠ r2bVWall (v 1)` OR `α₁ ≤ r2bThetaAbsAlphaClamped θ.1` (with `1/8 < swarmNarrowPinchAngle ρ α₁`). -/
theorem sub32Asm_parTorus_off_v6KbB_of_wall_or_angle
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (θ φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4)
    (hClear : v 0 ≠ r2bVWall (v 1) ∨
      ∃ α₁ : ℝ, 0 < α₁ ∧ α₁ < 1 / 2 ∧ (1 / 8 : ℝ) < swarmNarrowPinchAngle ρ α₁ ∧
        α₁ ≤ r2bThetaAbsAlphaClamped θ.1) :
    (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v)) ∉ v6StepDKbB Qv := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hball := (v0_cliffRhoSq_swarmParTorusMap sgnV1 hα16 hρ0 hρ32
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1).2
  have hz4 : swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v) ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)
  intro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨l, p, hp⟩
  have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map p =
      (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
    rw [hLift.basisB_map_eq l p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
  have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
  by_cases hlm : l = m
  · subst hlm
    have hEq := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
      hz4 hp4 (hp.symm.trans hp_eq)
    obtain ⟨s, hsb, hθs, hv_wall⟩ :=
      (r2b_swarmParTorusMap_mem_meridianB_iff sgnV1 hα0 hα200 hρ0 hρ8 θ φ hv0 hv1).mp ⟨p, hEq⟩
    rcases hClear with hvw | ⟨α₁, hα₁0, hα₁lt, hα₁gt, hge⟩
    · exact hvw hv_wall
    · have hs_le : |s| ≤ 1 / 8 :=
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (α + ρ * stripAngle ((swarmParFlipV1 sgnV1 v) 1))]) (by norm_num)
      exact r2b_theta_not_wall_of_absAlpha_ge hρ0 (by linarith) hα₁0 hα₁lt hα₁gt hge hs_le hθs
  · have h1 := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hz4, rfl⟩
    have h2 : (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v)) ∈
        (Qv.Q.cornerChart l).chart.imgBall := by
      rw [← hp, hp_eq]
      exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨_, hp4, rfl⟩
    exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hlm)) h1 h2

set_option maxHeartbeats 800000 in
/-- **Obstruction-16 Elimination on ALL Stage-2 Open Bases (`sub32Asm_open_cap_disj_v6KbB`)**:
For ANY Stage-1 `.parallelTorus` puncture `(k, j)` (under `hKind`, `hExt`, `hCorner_pw`) and ANY
`SmoothCap4D b` `C` attached along `basisA` (`isB = false`) or `basisB` (`isB = true`) with collar
transition `tr : S2BCollarTransition ((S1.t k).torusMap j) V_inj C isB` whose open core avoids
FULL `‖w‖ ≤ 1` `v6StepDKbB Qv`, thinning `C` makes its ENTIRE open framing `{p | p.1 ∈ OpenD2}`
**100% disjoint from FULL `‖w‖ ≤ 1` `v6StepDKbB Qv`** — even for `GB` (`isB = true`) whose attaching
boundary `basisB` intersects `v6StepDKbB Qv`! -/
theorem sub32Asm_open_cap_disj_v6KbB
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    (hpar : S1.isParTorus k j)
    {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition ((S1.t k).torusMap j) V_inj C isB)
    (hCore_disj : Disjoint (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v6StepDKbB Qv)) :
    ∃ (r_bB ρ_bB : ℝ), 1 / 2 ≤ r_bB ∧ r_bB < 1 ∧ 0 < ρ_bB ∧ ρ_bB ≤ 1 ∧
      ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
        r_bB ≤ r₀ → ρ' ≤ ρ_bB →
        Disjoint ((C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (v6StepDKbB Qv) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hKd := hKind k j
  have hEx := hExt k j
  cases hk : S1.kind k j with
  | localFill =>
    simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hKd hEx
    obtain ⟨hα0, hα200, hρ8, _, _⟩ := hKd
    obtain ⟨ε_ext, hεext0, hEq_ext⟩ := hEx
    let g : Euc4 → ℝ := fun z => ‖torusThickInvV (tr.H z)‖ ^ 2 - 1
    have hV_cd : ContDiffOn ℝ ∞ (fun z => torusThickInvV (tr.H z)) tr.W_col :=
      ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp tr.hH_cd
        fun _ hz => tr.hV_sub_dom (tr.hH_mapsTo hz)
    have hTh_cd : ContDiffOn ℝ ∞ (fun z => torusThickInvTheta (tr.H z)) tr.W_col :=
      (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).comp tr.hH_cd
        fun _ hz => tr.hV_sub_dom (tr.hH_mapsTo hz)
    have hPh_cd : ContDiffOn ℝ ∞ (fun z => torusThickInvPhi (tr.H z)) tr.W_col :=
      ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp tr.hH_cd
        fun _ hz => tr.hV_sub_dom (tr.hH_mapsTo hz)
    have hg_cd : ContDiffOn ℝ ∞ g tr.W_col := by
      have hsq : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
        have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => @inner ℝ (Euc 2) _ v v := by
          funext v; exact (real_inner_self_eq_norm_sq v).symm
        rw [hEq]; exact contDiff_id.inner ℝ contDiff_id
      exact (hsq.comp_contDiffOn hV_cd).sub contDiffOn_const
    let radVec : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, 0)
    have hradVec_cont : Continuous radVec :=
      euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk continuous_const)
    let dg : Euc4 → ℝ := fun z => fderiv ℝ g z (radVec z)
    have hdg_cont : ContinuousOn dg tr.W_col :=
      (hg_cd.continuousOn_fderiv_of_isOpen tr.hW_open (by simp)).clm_apply hradVec_cont.continuousOn
    let ε_cap : ℝ := min ε_ext (1 / 8 : ℝ)
    have hεcap0 : 0 < ε_cap := lt_min hεext0 (by norm_num)
    let Q_fn : Euc4 → ℝ := fun z =>
      ‖torusThickInvTheta (tr.H z) - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi (tr.H z) - torusBaseE0‖ ^ 2
    have hQ_cont : ContinuousOn Q_fn tr.W_col :=
      ((hTh_cd.continuousOn.sub continuousOn_const).norm.pow 2).add
        ((hPh_cd.continuousOn.sub continuousOn_const).norm.pow 2)
    let U_good : Set Euc4 :=
      tr.W_col ∩ dg ⁻¹' Set.Iio 0 ∩
      (fun z => ‖torusThickInvV (tr.H z)‖) ⁻¹' Set.Iio (1 + ε_cap) ∩
      (fun z => |(torusThickInvV (tr.H z)) 1|) ⁻¹' Set.Iio (1 / 2 : ℝ) ∩
      Q_fn ⁻¹' Set.Ioi ((7 / 16 : ℝ) ^ 2)
    have hUgood_open : IsOpen U_good := by
      have h1 : IsOpen (tr.W_col ∩ dg ⁻¹' Set.Iio 0) :=
        hdg_cont.isOpen_inter_preimage tr.hW_open isOpen_Iio
      have h2 : IsOpen ((tr.W_col ∩ dg ⁻¹' Set.Iio 0) ∩
          (fun z => ‖torusThickInvV (tr.H z)‖) ⁻¹' Set.Iio (1 + ε_cap)) :=
        (hV_cd.continuousOn.norm.mono Set.inter_subset_left).isOpen_inter_preimage h1 isOpen_Iio
      have h3 : IsOpen (((tr.W_col ∩ dg ⁻¹' Set.Iio 0) ∩
          (fun z => ‖torusThickInvV (tr.H z)‖) ⁻¹' Set.Iio (1 + ε_cap)) ∩
          (fun z => |(torusThickInvV (tr.H z)) 1|) ⁻¹' Set.Iio (1 / 2 : ℝ)) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hV_cd.continuousOn).abs.mono
          (Set.inter_subset_left.trans Set.inter_subset_left)).isOpen_inter_preimage h2 isOpen_Iio
      exact (hQ_cont.mono ((Set.inter_subset_left.trans Set.inter_subset_left).trans
        Set.inter_subset_left)).isOpen_inter_preimage h3 isOpen_Ioi
    have hAtt_Ugood : s2bAttachingCompact ⊆ U_good := by
      intro z hz
      have hW : z ∈ tr.W_col := tr.hAtt_sub hz
      let p_att : attachingRegion :=
        ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.le⟩,
          ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2⟩),
         mem_sphere_zero_iff_norm.mpr hz.1⟩
      have hz_eq : handleToEuc4 p_att.1 = z := by ext i; fin_cases i <;> rfl
      have hH_eq : tr.H z = if isB then torusBasisBMap p_att else torusBasisAMap p_att := by
        rw [← hz_eq]; exact tr.hH_att p_att
      have hsin8 : ∀ t : ℝ, |t| ≤ 1 → |Real.sin ((1 / 8 : ℝ) * t)| < 1 / 2 := fun t ht => by
        have h1 : |Real.sin ((1 / 8 : ℝ) * t)| ≤ |(1 / 8 : ℝ) * t| := Real.abs_sin_le_abs
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at h1; linarith
      have hanti_dist : ∀ t : ℝ, |t| ≤ 1 →
          (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * t) torusAntiE0 - torusBaseE0‖ ^ 2 := fun t ht => by
        rw [sub32Asm_norm_sq_euc2]
        simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hcos : 0 < Real.cos ((1 / 8 : ℝ) * t) := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [(abs_le.mp ht).1, Real.two_le_pi], by linarith [(abs_le.mp ht).2, Real.two_le_pi]⟩
        nlinarith [Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * t)]
      have hw0 : |(p_att.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p_att.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p_att.1.2.2)
      have hw1 : |(p_att.1.2 : Euc 2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p_att.1.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p_att.1.2.2)
      have hinv_props :
          ‖torusThickInvV (tr.H z)‖ < 1 + ε_cap ∧
          |(torusThickInvV (tr.H z)) 1| < 1 / 2 ∧
          (7 / 16 : ℝ) ^ 2 < Q_fn z := by
        dsimp only [Q_fn]
        rw [hH_eq]
        cases isB
        · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
          set v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusBaseE0
          have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
          have hinv := torusThickInv_leftInverse_open
            (θ := p_att.1.1.1) (φ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0) (v := v)
            (mem_sphere_zero_iff_norm.mp p_att.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_eq hv).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_eq hv).trans_lt (by norm_num))
          refine ⟨by rw [hinv.2.2.1, hv]; linarith,
            by rw [hinv.2.2.1]; simpa [v, rotAngle2D_torusBaseE0] using hsin8 _ hw1,
            by rw [hinv.1, hinv.2.1]; nlinarith [hanti_dist _ hw0, sq_nonneg ‖p_att.1.1.1 - torusBaseE0‖]⟩
        · simp only [↓reduceIte, torusBasisBMap]
          set v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusAntiE0
          have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
          have hinv := torusThickInv_leftInverse_open
            (θ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0) (φ := p_att.1.1.1) (v := v)
            (by rw [norm_rotAngle2D, norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp p_att.2)
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_eq hv).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_eq hv).trans_lt (by norm_num))
          refine ⟨by rw [hinv.2.2.1, hv]; linarith,
            by rw [hinv.2.2.1]; simpa [v, rotAngle2D_torusAntiE0, abs_neg] using hsin8 _ hw1,
            by rw [hinv.1, hinv.2.1]; nlinarith [hanti_dist _ hw0, sq_nonneg ‖p_att.1.1.1 - torusBaseE0‖]⟩
      exact ⟨⟨⟨⟨hW, tr.hRad_neg z hz⟩, hinv_props.1⟩, hinv_props.2.1⟩, hinv_props.2.2⟩
    obtain ⟨δ_r, hδr0, hδr_sub⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open hUgood_open hAtt_Ugood
    let r_rad : ℝ := max (1 / 2) (1 - δ_r / 2)
    have hrrad_ge : 1 / 2 ≤ r_rad := le_max_left _ _
    have hrrad_lt1 : r_rad < 1 := max_lt (by norm_num) (by linarith only [hδr0])
    have hOuter_disj : ∀ p : StandardHandle, r_rad ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
        C.disc.framing p ∉ v6StepDKbB Qv := by
      intro p hp_ge hp_lt
      have hrp_pos : 0 < ‖(p.1 : Euc 2)‖ := lt_of_lt_of_le (by norm_num) (hrrad_ge.trans hp_ge)
      set r_p : ℝ := ‖(p.1 : Euc 2)‖
      let θ : Euc 2 := r_p⁻¹ • (p.1 : Euc 2)
      have hθ_n : ‖θ‖ = 1 := by
        dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrp_pos.le), inv_mul_cancel₀ hrp_pos.ne']
      let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (t • θ, p.2.1)
      have hγ_rp : γ r_p = handleToEuc4 p := by
        dsimp only [γ, θ, handleToEuc4]; rw [smul_smul, mul_inv_cancel₀ hrp_pos.ne', one_smul]
      let p_att : attachingRegion :=
        ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ_n.le⟩, p.2), mem_sphere_zero_iff_norm.mpr hθ_n⟩
      have hγ_1 : γ 1 = handleToEuc4 p_att.1 := by dsimp only [γ, p_att, handleToEuc4]; rw [one_smul]
      have hγ1_att : γ 1 ∈ s2bAttachingCompact :=
        ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, one_smul, hθ_n],
         by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2⟩
      have hγ_Ugood : ∀ t ∈ Set.Icc r_p 1, γ t ∈ U_good := fun t ht => by
        apply hδr_sub; refine Metric.mem_thickening_iff.mpr ⟨γ 1, hγ1_att, ?_⟩
        rw [dist_eq_norm]
        have hsub : γ t - γ 1 = euc2ProdToEuc4 ((t - 1) • θ, 0) := by
          dsimp only [γ]; rw [sub_smul, one_smul]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 ((t - 1) • θ, (0 : Euc 2))‖ ^ 2 = (1 - t) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
          have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by have := sub32Asm_norm_sq_euc2 θ; rw [hθ_n] at this; linarith
          nlinarith only [h1]
        have hnm : ‖euc2ProdToEuc4 ((t - 1) • θ, (0 : Euc 2))‖ = 1 - t := by
          nlinarith only [hsq, ht.2, norm_nonneg (euc2ProdToEuc4 ((t - 1) • θ, (0 : Euc 2)))]
        rw [hnm]; linarith only [ht.1, (le_max_right (1 / 2) (1 - δ_r / 2)).trans hp_ge, hδr0]
      have hγ_deriv (t : ℝ) : HasDerivAt γ (euc2ProdToEuc4 (θ, 0)) t := by
        have hγ_eq : γ = fun t : ℝ => t • euc2ProdToEuc4 (θ, 0) + euc2ProdToEuc4 (0, p.2.1) := by
          ext s i; fin_cases i <;> simp [γ, euc2ProdToEuc4, mkEuc4]
        rw [hγ_eq]
        have h1 := ((hasDerivAt_id t).smul_const (euc2ProdToEuc4 (θ, (0 : Euc 2)))).add_const
          (euc2ProdToEuc4 ((0 : Euc 2), p.2.1))
        rwa [one_smul] at h1
      have hcomp_deriv (t : ℝ) (ht : t ∈ Set.Icc r_p 1) :
          HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) (euc2ProdToEuc4 (θ, 0))) t :=
        ((hg_cd.contDiffAt (tr.hW_open.mem_nhds (hγ_Ugood t ht).1.1.1.1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          t (hγ_deriv t)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (g ∘ γ)
        (fun t => fderiv ℝ g (γ t) (euc2ProdToEuc4 (θ, 0))) hp_lt
        (fun t ht => (hcomp_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hcomp_deriv t ⟨ht.1.le, ht.2.le⟩)
      have hξ_pos : 0 < ξ := lt_trans hrp_pos hξ.1
      have hrad_eq : radVec (γ ξ) = ξ • euc2ProdToEuc4 (θ, 0) := by
        dsimp only [radVec, γ]
        have hf : euc4FstCLM (euc2ProdToEuc4 (ξ • θ, p.2.1)) = ξ • θ := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
      have hdg_neg : fderiv ℝ g (γ ξ) (euc2ProdToEuc4 (θ, 0)) < 0 := by
        have h1 : dg (γ ξ) < 0 := (hγ_Ugood ξ ⟨hξ.1.le, hξ.2.le⟩).1.1.1.2
        change fderiv ℝ g (γ ξ) (radVec (γ ξ)) < 0 at h1
        rw [hrad_eq, map_smul, smul_eq_mul] at h1; nlinarith only [h1, hξ_pos]
      have hg1 : g (γ 1) = 0 := by
        dsimp only [g]; rw [hγ_1, tr.hH_att p_att]
        cases isB
        · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
          set v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusBaseE0
          have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
          have hinv := torusThickInv_leftInverse_open
            (θ := p_att.1.1.1) (φ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0) (v := v)
            (mem_sphere_zero_iff_norm.mp p_att.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_eq hv).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_eq hv).trans_lt (by norm_num))
          rw [hinv.2.2.1, hv]; norm_num
        · simp only [↓reduceIte, torusBasisBMap]
          set v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusAntiE0
          have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
          have hinv := torusThickInv_leftInverse_open
            (θ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0) (φ := p_att.1.1.1) (v := v)
            (by rw [norm_rotAngle2D, norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp p_att.2)
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_eq hv).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_eq hv).trans_lt (by norm_num))
          rw [hinv.2.2.1, hv]; norm_num
      have hmul := congrArg (· * (1 - r_p)) hslope
      rw [div_mul_cancel₀ _ (by linarith only [hp_lt] : (1 : ℝ) - r_p ≠ 0)] at hmul
      have hgrp_pos : 0 < g (γ r_p) := by
        dsimp only [Function.comp_apply] at hmul; rw [hg1] at hmul; nlinarith only [hmul, hdg_neg, hp_lt]
      have hUrp := hγ_Ugood r_p ⟨le_rfl, hp_lt.le⟩
      rw [hγ_rp] at hgrp_pos hUrp
      have hW_p : handleToEuc4 p ∈ tr.W_col := hUrp.1.1.1.1
      set yH : Euc4 := tr.H (handleToEuc4 p)
      have hyH_dom : yH ∈ torusThickOpenDom := tr.hV_sub_dom (tr.hH_mapsTo hW_p)
      obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hyH_dom
      have hv_gt1 : 1 < ‖torusThickInvV yH‖ := by
        change 0 < ‖torusThickInvV yH‖ ^ 2 - 1 at hgrp_pos
        nlinarith [norm_nonneg (torusThickInvV yH)]
      have hv_lt : ‖torusThickInvV yH‖ < 1 + ε_cap := hUrp.1.1.2
      have hv1_lt : |(torusThickInvV yH) 1| < 1 / 2 := hUrp.1.2
      have hQ_gt : (7 / 16 : ℝ) ^ 2 <
          ‖torusThickInvTheta yH - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi yH - torusBaseE0‖ ^ 2 := hUrp.2
      have hv_lt_ext : ‖torusThickInvV yH‖ < 1 + ε_ext := lt_of_lt_of_le hv_lt (by linarith [min_le_left ε_ext (1 / 8 : ℝ)])
      have hv_lt_54 : ‖torusThickInvV yH‖ < 5 / 4 := lt_of_lt_of_le hv_lt (by linarith [min_le_right ε_ext (1 / 8 : ℝ)])
      have hv0_54 : |(torusThickInvV yH) 0| < 5 / 4 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV yH) 0).trans_lt hv_lt_54
      have hv1_54 : |(torusThickInvV yH) 1| < 5 / 4 := hv1_lt.trans (by norm_num)
      have hyH_eq : torusThickMap (torusThickInvTheta yH) (torusThickInvPhi yH) (torusThickInvV yH) = yH :=
        torusThickMap_torusThickInv hyH_dom
      have hC_eq : C.disc.framing p = (Qv.Q.cornerChart m).chart.scaledEmbed
          (swarmParTorusMap sgnV1 α ρ (torusThickMap (torusThickInvTheta yH) (torusThickInvPhi yH) (torusThickInvV yH))) := by
        rw [← C.disc.extMap_eq p, ← tr.hGH (handleToEuc4 p) hW_p]
        change (S1.t k).torusMap j yH = _
        nth_rw 1 [← hyH_eq]
        rw [(hEq_ext ⟨torusThickInvTheta yH, mem_sphere_zero_iff_norm.mpr hθ1⟩
            ⟨torusThickInvPhi yH, mem_sphere_zero_iff_norm.mpr hφ1⟩ (torusThickInvV yH) hQ_gt hv_lt_ext).2,
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap_eq]
      rw [hC_eq]
      exact sub32Asm_parTorus_off_v6KbB_of_wall_or_angle Qv hLift hCorner_pw hα0 hα200 hρ0 hρ8
        ⟨torusThickInvTheta yH, mem_sphere_zero_iff_norm.mpr hθ1⟩
        ⟨torusThickInvPhi yH, mem_sphere_zero_iff_norm.mpr hφ1⟩ hv0_54 hv1_54
        (Or.inl (sub32Asm_v_off_wall_of_norm_gt_one_and_y_le_half hv_gt1 hv1_lt.le))
    let K_in : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_rad}
    have hKin_cpt : IsCompact K_in :=
      ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact).image
        (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))
    have hU_open : IsOpen (C.disc.extMap ⁻¹' (v6StepDKbB Qv)ᶜ) :=
      (bdyV2_v6StepDKbB_isClosed Qv).isOpen_compl.preimage C.disc.contMDiff_extMap.continuous
    have hKin_sub : K_in ⊆ C.disc.extMap ⁻¹' (v6StepDKbB Qv)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      change C.disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ v6StepDKbB Qv
      rw [C.disc.extMap_eq]
      exact Set.disjoint_left.mp hCore_disj ⟨u, mem_ball_zero_iff.mpr (hu.trans_lt hrrad_lt1), rfl⟩
    obtain ⟨δ_in, hδin0, hδin_sub⟩ := hKin_cpt.exists_thickening_subset_open hU_open hKin_sub
    refine ⟨r_rad, min 1 (δ_in / 2), hrrad_ge, hrrad_lt1, lt_min zero_lt_one (half_pos hδin0), min_le_left _ _,
      fun {ρ' r₀} hρ'0 hρ'1 hr0 hr1 hr_le hρ_le => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, hpOpen, rfl⟩
    let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
    have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
    let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩)
    have hthin_eq : (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing p = C.disc.framing q := by
      rw [← (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap_eq p, ← C.disc.extMap_eq q]
      change C.disc.extMap (thinNormalMap4D ρ' r₀ (handleToEuc4 p)) = C.disc.extMap (handleToEuc4 q)
      congr 1; ext i; fin_cases i <;> simp [thinNormalMap4D, handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc2, mkEuc4, q, s]
    rw [hthin_eq]
    by_cases hge : r_rad ≤ ‖(p.1 : Euc 2)‖
    · exact hOuter_disj q hge (mem_ball_zero_iff.mp hpOpen)
    · push Not at hge
      have hs_eq : s = ρ' := thinNormalScale_eq_rho hr1 (by linarith)
      rw [← C.disc.extMap_eq q]
      apply hδin_sub
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨p.1, hge.le, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : handleToEuc4 q - euc2ProdToEuc4 (p.1.1, 0) = euc2ProdToEuc4 (0, s • p.2.1) := by
        ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, mkEuc4, q]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), s • p.2.1)‖ ^ 2 = ‖s • p.2.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, mkEuc4]
      have hnm : ‖euc2ProdToEuc4 ((0 : Euc 2), s • p.2.1)‖ = s * ‖(p.2 : Euc 2)‖ := by
        have h1 : ‖s • p.2.1‖ = s * ‖(p.2 : Euc 2)‖ := by rw [norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), s • p.2.1)), norm_nonneg (s • p.2.1)]
      rw [hnm, hs_eq]
      have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      have hρ_lt : ρ' < δ_in := (hρ_le.trans (min_le_right _ _)).trans_lt (half_lt_self hδin0)
      nlinarith [norm_nonneg (p.2 : Euc 2)]

end ManifoldWallAndOpenBase

/-! ## Section 3: 4D `b_B`-Free Disc-Fibered Horizontal Wall-Push on `s2bShellPinched` -/

section ShellMidWallPush4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compact `b_B`-wall subset of `modelPuncturedTorus4D` for `s2bShellPinched isB`
(using threshold `49 / 100 < 1 / 2` in Case B so `|v 1| ≥ 49/100` forces `‖φ - e₀‖ > 1/4`!):
- Case A (`isB = false`): `{z ∈ modelPuncturedTorus4D | (torusThickInvV (s2bShellPinched false ... z)) 0 ≤ -3/5}`,
- Case B (`isB = true`): `{z ∈ modelPuncturedTorus4D | r2bThetaAbsAlphaClamped (torusThickInvTheta y) ≤ α₁ ∧ (torusThickInvV y) 0 ≤ -3/5 ∧ 49/100 ≤ |(torusThickInvV y) 1|}`. -/
def sub32AsmShellWallZone (isB : Bool) (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (α₁ : ℝ) :
    Set Euc4 :=
  {z ∈ modelPuncturedTorus4D |
    let y := s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z
    (torusThickInvV y) 0 ≤ -(3 / 5 : ℝ) ∧
    (isB = true →
      r2bThetaAbsAlphaClamped (torusThickInvTheta y) ≤ α₁ ∧
      (49 / 100 : ℝ) ≤ |(torusThickInvV y) 1|)}

/-- Every point of `modelPuncturedTorus4D \ sub32AsmShellWallZone` maps under
`G ∘ s2bShellPinched isB ...` **100% OFF FULL `‖w‖ ≤ 1` `v6StepDKbB Qv`**! -/
theorem sub32Asm_shellPinched_off_wallZone_disj_v6KbB
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    {isB : Bool} {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    {α₁ : ℝ} (hα₁0 : 0 < α₁) (hα₁_lt : α₁ < 1 / 2) (hα₁_gt : (1 / 8 : ℝ) < swarmNarrowPinchAngle ρ α₁)
    (hεs_ext : ∀ ε_ext : ℝ, 0 < ε_ext →
      (∀ (θ φ : BoundaryS1) (v : Euc 2),
        (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
        ‖v‖ < 1 + ε_ext →
        torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap (torusThickMap θ.1 φ.1 v)) →
      2 * ε_s < ε_ext)
    {z : Euc4} (hz : z ∈ modelPuncturedTorus4D)
    (hnotW : z ∉ sub32AsmShellWallZone isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn α₁) :
    (S1.t k).torusMap j (s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z) ∉ v6StepDKbB Qv := by
  have hKd := hKind k j; rw [hk] at hKd; obtain ⟨hα0, hα200, hρ8, _, _⟩ := hKd
  have hEx := hExt k j; rw [hk] at hEx; obtain ⟨ε_ext, hεext0, hEq_ext⟩ := hEx
  have h2εs_lt : 2 * ε_s < ε_ext := hεs_ext ε_ext hεext0 hEq_ext
  have hz_full : z ∈ swarmFullThickTorus4D := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz
  have hz_dom : s2bPinchTorus z ∈ swarmParTorusOpenDom :=
    s2bPinchTorus_mapsTo_openDom (s2b_fullThick_sub_openDom hz_full)
  set y : Euc4 := s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z
  have hy_props := s2bShellMid_mem_and_leftInv isB hp sgn hz_dom
  have hy_dom : y ∈ torusThickOpenDom := hy_props.1
  obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hy_dom
  have hv_gt1 : 1 < ‖torusThickInvV y‖ := hy_props.2.2.1
  have hv_lt2 : ‖torusThickInvV y‖ < 1 + 2 * ε_s := hy_props.2.2.2.1
  have hv_lt_ext : ‖torusThickInvV y‖ < 1 + ε_ext := by linarith
  have hv_lt_54 : ‖torusThickInvV y‖ < 5 / 4 := by linarith [hp.hεs_le]
  have hv0_54 : |(torusThickInvV y) 0| < 5 / 4 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV y) 0).trans_lt hv_lt_54
  have hv1_54 : |(torusThickInvV y) 1| < 5 / 4 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV y) 1).trans_lt hv_lt_54
  have hQ_gt : (7 / 16 : ℝ) ^ 2 <
      ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi y - torusBaseE0‖ ^ 2 := by
    have hmain := hy_props.2.2.2.2.2.1
    have ht_lt : |τ_star + ε_t1 * (tgReflY2D (!sgn) (torusThickInvV (s2bPinchTorus z))) 1| < 1 / 8 :=
      (s2b_shellMid_v_bounds hp sgn hz_dom).2.2.2
    have hanti : (1 : ℝ) ≤ ‖rotAngle2D (τ_star + ε_t1 * (tgReflY2D (!sgn) (torusThickInvV (s2bPinchTorus z))) 1)
        torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [sub32Asm_norm_sq_euc2]
      simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcos : 0 < Real.cos (τ_star + ε_t1 * (tgReflY2D (!sgn) (torusThickInvV (s2bPinchTorus z))) 1) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp ht_lt).1, Real.two_le_pi],
          by linarith [(abs_lt.mp ht_lt).2, Real.two_le_pi]⟩
      nlinarith [Real.cos_sq_add_sin_sq (τ_star + ε_t1 * (tgReflY2D (!sgn) (torusThickInvV (s2bPinchTorus z))) 1)]
    have hy_def : y = s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (s2bPinchTorus z) := rfl
    cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmain
    · rw [hy_def, hmain]; nlinarith [sq_nonneg ‖torusThickInvPhi (s2bShellMid false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (s2bPinchTorus z)) - torusBaseE0‖]
    · rw [hy_def, hmain]; nlinarith [sq_nonneg ‖torusThickInvTheta (s2bShellMid true τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (s2bPinchTorus z)) - torusBaseE0‖]
  have hy_eq : torusThickMap (torusThickInvTheta y) (torusThickInvPhi y) (torusThickInvV y) = y :=
    torusThickMap_torusThickInv hy_dom
  rw [← hy_eq, (hEq_ext ⟨torusThickInvTheta y, mem_sphere_zero_iff_norm.mpr hθ1⟩
      ⟨torusThickInvPhi y, mem_sphere_zero_iff_norm.mpr hφ1⟩ (torusThickInvV y) hQ_gt hv_lt_ext).2,
    (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap_eq]
  refine sub32Asm_parTorus_off_v6KbB_of_wall_or_angle Qv hLift hCorner_pw hα0 hα200 hρ0 hρ8
    ⟨torusThickInvTheta y, mem_sphere_zero_iff_norm.mpr hθ1⟩
    ⟨torusThickInvPhi y, mem_sphere_zero_iff_norm.mpr hφ1⟩ hv0_54 hv1_54 ?_
  by_cases hx35 : (torusThickInvV y) 0 ≤ -(3 / 5 : ℝ)
  · cases isB
    · exfalso; exact hnotW ⟨hz, hx35, fun h => Bool.false_ne_true h |>.elim⟩
    · have hnotB : ¬ (r2bThetaAbsAlphaClamped (torusThickInvTheta y) ≤ α₁ ∧ (49 / 100 : ℝ) ≤ |(torusThickInvV y) 1|) :=
        fun h => hnotW ⟨hz, hx35, fun _ => h⟩
      by_cases hα : r2bThetaAbsAlphaClamped (torusThickInvTheta y) ≤ α₁
      · have hy_lt : |(torusThickInvV y) 1| < 49 / 100 := lt_of_not_ge fun h => hnotB ⟨hα, h⟩
        exact Or.inl (sub32Asm_v_off_wall_of_norm_gt_one_and_y_le_half hv_gt1 (by linarith))
      · exact Or.inr ⟨α₁, hα₁0, hα₁_lt, hα₁_gt, le_of_not_ge hα⟩
  · push Not at hx35
    exact Or.inl (sub32Asm_v_off_wall_of_x_gt (by linarith))

private lemma sub32Asm_dist_torusThickMap_le {θ₁ φ₁ v₁ θ₂ φ₂ v₂ : Euc 2}
    (_hθ₁ : ‖θ₁‖ = 1) (_hφ₁ : ‖φ₁‖ = 1) (hθ₂ : ‖θ₂‖ = 1) (hφ₂ : ‖φ₂‖ = 1)
    (hv₁ : ‖v₁‖ ≤ 2) (_hv₂ : ‖v₂‖ ≤ 2) :
    dist (torusThickMap θ₁ φ₁ v₁) (torusThickMap θ₂ φ₂ v₂) ≤
      2 * (‖θ₁ - θ₂‖ + ‖φ₁ - φ₂‖ + ‖v₁ - v₂‖) := by
  rw [dist_eq_norm]
  have h1 : ‖torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂‖ ≤
      ‖euc4FstCLM (torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂)‖ +
      ‖euc4SndCLM (torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂)‖ := by
    have hsq : ‖torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂‖ ^ 2 =
        ‖euc4FstCLM (torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂)‖ ^ 2 +
        ‖euc4SndCLM (torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc2]; ring
    nlinarith [norm_nonneg (torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂),
      norm_nonneg (euc4FstCLM (torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂)),
      norm_nonneg (euc4SndCLM (torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂))]
  have hcoord : ∀ a₁ a₂ : Euc 2, ∀ c₁ c₂ : ℝ, ‖a₂‖ = 1 → |c₁| ≤ 2 →
      ‖c₁ • a₁ - c₂ • a₂‖ ≤ 2 * ‖a₁ - a₂‖ + |c₁ - c₂| := fun a₁ a₂ c₁ c₂ ha₂ hc₁ => by
    have hsub : c₁ • a₁ - c₂ • a₂ = c₁ • (a₁ - a₂) + (c₁ - c₂) • a₂ := by module
    rw [hsub]
    calc ‖c₁ • (a₁ - a₂) + (c₁ - c₂) • a₂‖
        ≤ ‖c₁ • (a₁ - a₂)‖ + ‖(c₁ - c₂) • a₂‖ := norm_add_le _ _
      _ = |c₁| * ‖a₁ - a₂‖ + |c₁ - c₂| * ‖a₂‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * ‖a₁ - a₂‖ + |c₁ - c₂| := by rw [ha₂, mul_one]; nlinarith [norm_nonneg (a₁ - a₂)]
  have hc0 : |1 + (1 / 4 : ℝ) * v₁ 0| ≤ 2 := by
    have h : |v₁ 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 0).trans hv₁
    rw [abs_le]; constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  have hc1 : |1 + (1 / 4 : ℝ) * v₁ 1| ≤ 2 := by
    have h : |v₁ 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 1).trans hv₁
    rw [abs_le]; constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  have hfst_eq : euc4FstCLM (torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂) =
      (1 + (1 / 4 : ℝ) * v₁ 0) • θ₁ - (1 + (1 / 4 : ℝ) * v₂ 0) • θ₂ := by
    rw [map_sub]; change (euc4ToEuc2Prod (torusThickMap θ₁ φ₁ v₁)).1 - (euc4ToEuc2Prod (torusThickMap θ₂ φ₂ v₂)).1 = _
    simp [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hsnd_eq : euc4SndCLM (torusThickMap θ₁ φ₁ v₁ - torusThickMap θ₂ φ₂ v₂) =
      (1 + (1 / 4 : ℝ) * v₁ 1) • φ₁ - (1 + (1 / 4 : ℝ) * v₂ 1) • φ₂ := by
    rw [map_sub]; change (euc4ToEuc2Prod (torusThickMap θ₁ φ₁ v₁)).2 - (euc4ToEuc2Prod (torusThickMap θ₂ φ₂ v₂)).2 = _
    simp [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hdv0 : |(1 + (1 / 4 : ℝ) * v₁ 0) - (1 + (1 / 4 : ℝ) * v₂ 0)| ≤ (1 / 4 : ℝ) * ‖v₁ - v₂‖ := by
    have h1 : (1 + (1 / 4 : ℝ) * v₁ 0) - (1 + (1 / 4 : ℝ) * v₂ 0) = (1 / 4 : ℝ) * (v₁ - v₂) 0 := by
      simp [PiLp.sub_apply]; ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h2 : |(v₁ - v₂) 0| ≤ ‖v₁ - v₂‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v₁ - v₂) 0
    linarith
  have hdv1 : |(1 + (1 / 4 : ℝ) * v₁ 1) - (1 + (1 / 4 : ℝ) * v₂ 1)| ≤ (1 / 4 : ℝ) * ‖v₁ - v₂‖ := by
    have h1 : (1 + (1 / 4 : ℝ) * v₁ 1) - (1 + (1 / 4 : ℝ) * v₂ 1) = (1 / 4 : ℝ) * (v₁ - v₂) 1 := by
      simp [PiLp.sub_apply]; ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h2 : |(v₁ - v₂) 1| ≤ ‖v₁ - v₂‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v₁ - v₂) 1
    linarith
  rw [hfst_eq, hsnd_eq] at h1
  linarith [hcoord θ₁ θ₂ (1 + (1 / 4 : ℝ) * v₁ 0) (1 + (1 / 4 : ℝ) * v₂ 0) hθ₂ hc0,
    hcoord φ₁ φ₂ (1 + (1 / 4 : ℝ) * v₁ 1) (1 + (1 / 4 : ℝ) * v₂ 1) hφ₂ hc1, norm_nonneg (v₁ - v₂)]

end ShellMidWallPush4D

end Poincare4DModern.Core.Sub32Asm
