import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2A1_TorusChartAndStaircase4D

/-!
# Frontier #3 `Sub2.5` `ChildB` — Module S31C_04B2A2: Stage-1 Torus Meridian-Tube Construction
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2A2_Stage1TorusTube4D`)

Builds the entire Stage-1 torus half (`5/4 - η_ov ≤ ‖u‖ ≤ 3/2`) of the embedded 4D framed
meridian tube for `P₂` (`S31CSub25MeridianTubePieceV2`):

1. **Shell-Exit Evaluation & Open-Box Membership (`s31c_s2bShellPinched_on_exit`,
   `s31c_mem_shellExitOpenSet_of_box`)**:
   Evaluates `s2bShellPinched` across `0 ≤ t_sh ≤ δ_exit ≤ 1/16` in `s31cMerTubeChart4D` coordinates
   and proves explicit box containment inside `s31cShellExitOpenSet`.
2. **Compact Model-Path Tube Radius (`s31c_exists_path_tube_radius`)**:
   Extracts a uniform `δ_path > 0` around the compact 4-leg model path + truncated radial seam drop
   `r ∈ [1 + ε_seam, r_seam]` inside any open `W_path`.
3. **4-Case Non-Degenerate Staircase Legs (`s31c_exists_staircase_legs`)**:
   Handles all 4 equality/strictness cases of `r_seam ≤ r_cross ≤ r_gap` uniformly into `n ∈ {4, 6, 8}`
   strictly positive alternating `-r`/`+α` legs ending with the `+α` seam push at `r = 1 + ε_seam`.
4. **Headline Theorem (`s31c_exists_stage1_torus_merTube4D`)**:
   Produces a single globally `C^∞` embedded 4D meridian annulus `Φ : Euc4 → Euc4` on an open
   neighborhood `U_4` of `{5/4 - η_ov ≤ ‖u‖ ≤ 3/2, ‖w‖ ≤ 1}` that:
   - matches `s2bShellPinched ... (torusBasisBMap q)` identically at `‖u‖ = 3/2`,
   - exits into `s31cShellExitOpenSet ∪ W_path ∪ PostSeamBox` for all `5/4 - η_ov ≤ ‖u‖ < 3/2`,
   - matches an exact flat vertical `+r` tail `(α_exit + s_sgn * δ_w * w 1, δ_w * w 0, r_end - c_tail * (‖u‖ - 5/4))`
     on `{5/4 - η_ov ≤ ‖u‖ ≤ 5/4 + η_ov, ‖w‖ ≤ 1}` ready for direct `C^∞` overlap gluing
     with the Stage-1 seam-crossing & base-slide tube in `S31C_04B2B`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Shell-Exit Evaluation & Open-Box Membership in `s31cShellExitOpenSet` -/

section ShellExitBox

/-- Sign factor `s_sgn(sgn) ∈ {+1, -1}` matching `tgReflY2D (!sgn)` on `w 1`. -/
def s31cSgnVal (sgn : Bool) : ℝ := if !sgn then 1 else -1

lemma s31cSgnVal_sq (sgn : Bool) : s31cSgnVal sgn ^ 2 = 1 := by
  cases sgn <;> norm_num [s31cSgnVal]

lemma s31cSgnVal_abs (sgn : Bool) : |s31cSgnVal sgn| = 1 := by
  cases sgn <;> norm_num [s31cSgnVal]

lemma s31cSgnVal_ne_zero (sgn : Bool) : s31cSgnVal sgn ≠ 0 := by
  cases sgn <;> norm_num [s31cSgnVal]

lemma s31c_sin_neg_sgn (sgn : Bool) (x : ℝ) :
    Real.sin (-(s31cSgnVal sgn) * x) = -(s31cSgnVal sgn) * Real.sin x := by
  cases sgn <;> simp [s31cSgnVal, Real.sin_neg]

lemma s31c_cos_neg_sgn (sgn : Bool) (x : ℝ) :
    Real.cos (-(s31cSgnVal sgn) * x) = Real.cos x := by
  cases sgn <;> simp [s31cSgnVal, Real.cos_neg]

lemma s31c_tgReflY2D_rotAnti (sgn : Bool) (r θ : ℝ) :
    (tgReflY2D (!sgn) (r • rotAngle2D θ torusAntiE0)) 0 = -r * Real.cos θ ∧
    (tgReflY2D (!sgn) (r • rotAngle2D θ torusAntiE0)) 1 = -(s31cSgnVal sgn) * r * Real.sin θ := by
  cases sgn <;> simp [tgReflY2D, s31cSgnVal, rotAngle2D_torusAntiE0] <;> ring

/-- Exact formula for `s2bShellPinched` on the shell-exit collar `0 ≤ t_sh ≤ 1/16` in
`s31cMerTubeChart4D` coordinates. -/
lemma s31c_s2bShellPinched_on_exit (isB : Bool) (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {u y : Euc 2} {t_sh : ℝ} (hu : ‖u‖ = 1) (ht0 : 0 ≤ t_sh) (ht1 : t_sh ≤ 1 / 16) :
    s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
      (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * y 0) torusAntiE0) u
        ((1 + t_sh) • rotAngle2D ((1 / 8 : ℝ) * y 1) torusAntiE0)) =
      s31cMerTubeChart4D isB (euc2ProdToEuc4
        (WithLp.toLp 2 ![τ_star - s31cSgnVal sgn * ε_t1 * (1 + t_sh) * Real.sin ((1 / 8 : ℝ) * y 1),
                         φ_star + (1 / 8 : ℝ) * y 0],
         (1 + ε_s - ε_t0 * (1 + t_sh) * Real.cos ((1 / 8 : ℝ) * y 1)) • s31cCircleIso isB s_star 1 u)) := by
  unfold s2bShellPinched
  set v_in : Euc 2 := (1 + t_sh) • rotAngle2D ((1 / 8 : ℝ) * y 1) torusAntiE0
  have hv_norm : ‖v_in‖ = 1 + t_sh := by
    dsimp only [v_in]
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
  have hv0 : |v_in 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans_eq hv_norm).trans_lt (by linarith)
  have hv1 : |v_in 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans_eq hv_norm).trans_lt (by linarith)
  rw [s2bPinchTorus_on_thick hv1]
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * y 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖s2bPinch2D u‖ = 1 := by rw [norm_s2bPinch2D, hu]
  have ⟨hw0, hw1⟩ := s31c_tgReflY2D_rotAnti sgn (1 + t_sh) ((1 / 8 : ℝ) * y 1)
  have hrot_neg : rotAngle2D φ_star (-rotAngle2D ((1 / 8 : ℝ) * y 0) torusAntiE0) =
      rotAngle2D (φ_star + (1 / 8 : ℝ) * y 0) torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_add, Real.sin_add]
  rw [s31cMerTubeChart4D_apply, s31cCircleIso_one]
  cases isB
  · change s2bShellMidA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn _ = _
    rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn hθ hφ hv0 hv1]
    simp only [s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte, hw0, hw1, hrot_neg]
    congr 1
    · congr 1; ring
    · congr 1; ring
  · change s2bShellMidB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn _ = _
    rw [s2bShellMidB_on_thick _ _ _ _ _ _ sgn hθ hφ hv0 hv1]
    simp only [s31cMerTubeTorusPt, ↓reduceIte, hw0, hw1, hrot_neg]
    congr 1
    · congr 1; ring
    · rw [show 1 + ε_s + ε_t0 * (-(1 + t_sh) * Real.cos (1 / 8 * y 1)) =
        1 + ε_s - ε_t0 * (1 + t_sh) * Real.cos (1 / 8 * y 1) by ring]
      ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

/-- Exact match at `t_sh = 0` with `s2bShellPinched ... (torusBasisBMap q)`. -/
lemma s31c_s2bShellPinched_at_basisB_chart (isB : Bool) (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    (q : attachingRegion) :
    s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusBasisBMap q) =
      s31cMerTubeChart4D isB (euc2ProdToEuc4
        (WithLp.toLp 2 ![τ_star - s31cSgnVal sgn * ε_t1 * Real.sin ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1),
                         φ_star + (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0],
         (1 + ε_s - ε_t0 * Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1)) • s31cCircleIso isB s_star 1 q.1.1.1)) := by
  have h := s31c_s2bShellPinched_on_exit isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
    (u := q.1.1.1) (y := q.1.2.1) (t_sh := 0) (mem_sphere_zero_iff_norm.mp q.2) le_rfl (by norm_num)
  simpa [torusBasisBMap] using h

/-- Surjectivity of `s31cCircleIso isB s_star 1` on `S¹`. -/
lemma s31cCircleIso_one_surj_sphere (isB : Bool) (s_star : ℝ) {v : Euc 2} (hv : ‖v‖ = 1) :
    ∃ u : Euc 2, ‖u‖ = 1 ∧ s31cCircleIso isB s_star 1 u = v := by
  set w : Euc 2 := if isB then -rotAngle2D (-s_star) v else rotAngle2D (-s_star) v
  have hw : ‖w‖ = 1 := by
    dsimp only [w]; split_ifs <;> simp [norm_rotAngle2D, hv]
  obtain ⟨u, hu, hpu⟩ := s2bPinch2D_surj_sphere hw
  refine ⟨u, hu, ?_⟩
  rw [s31cCircleIso_one, hpu]
  dsimp only [w]
  cases isB
  · simp [s2b_rotAngle2D_add, rotAngle2D_zero]
  · simp [s2b_rotAngle2D_add, rotAngle2D_zero]

/-- Explicit open-box membership in `s31cShellExitOpenSet`. -/
lemma s31c_mem_shellExitOpenSet_of_box (isB : Bool) {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    {δ_exit t_lo t_hi : ℝ} (hδ_le : δ_exit ≤ 1 / 16)
    (htlo : 0 < t_lo) (htlohi : t_lo ≤ t_hi) (hthi : t_hi < δ_exit) :
    ∃ δ_box : ℝ, 0 < δ_box ∧
      ∀ (α ψ r : ℝ) (v : Euc 2), ‖v‖ = 1 →
        |α - τ_star| ≤ δ_box → |ψ - φ_star| ≤ δ_box →
        1 + ε_s - (1 + t_hi) * ε_t0 ≤ r → r ≤ 1 + ε_s - (1 + t_lo) * ε_t0 →
        s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], r • v)) ∈
          s31cShellExitOpenSet isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn δ_exit := by
  have ht1 : 0 < ε_t1 := hp.hεt1_pos
  have ht0 : 0 < ε_t0 := hp.hεt0_pos
  let δ_box : ℝ := min (1 / 16 : ℝ) (min (ε_t1 * (δ_exit - t_hi)) (ε_t1 / 32))
  have hδ0 : 0 < δ_box := lt_min (by norm_num) (lt_min (mul_pos ht1 (by linarith)) (by positivity))
  refine ⟨δ_box, hδ0, fun α ψ r v hv hα hψ hr_lo hr_hi => ?_⟩
  have hδ_16 : δ_box ≤ 1 / 16 := min_le_left _ _
  have hδ_gap : δ_box ≤ ε_t1 * (δ_exit - t_hi) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_32 : δ_box ≤ ε_t1 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  let dx : ℝ := (1 + ε_s - r) / ε_t0
  let dy : ℝ := (τ_star - α) / ε_t1
  have hdx_lo : 1 + t_lo ≤ dx := (le_div_iff₀ ht0).mpr (by linarith)
  have hdx_hi : dx ≤ 1 + t_hi := (div_le_iff₀ ht0).mpr (by linarith)
  have hdy_abs : |dy| ≤ 1 / 32 := by
    dsimp only [dy]; rw [abs_div, abs_of_pos ht1, div_le_iff₀ ht1]
    have hα' : |τ_star - α| ≤ δ_box := by rwa [abs_sub_comm]
    linarith
  have hdy_gap : |dy| ≤ δ_exit - t_hi := by
    dsimp only [dy]; rw [abs_div, abs_of_pos ht1, div_le_iff₀ ht1]
    have hα' : |τ_star - α| ≤ δ_box := by rwa [abs_sub_comm]
    linarith
  let R : ℝ := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hR_ge : 1 + t_lo ≤ R := by
    have h1 : dx ^ 2 ≤ dx ^ 2 + dy ^ 2 := le_add_of_nonneg_right (sq_nonneg dy)
    have h2 : dx ≤ R := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by linarith : 0 ≤ dx)] at this
    linarith
  have hR_pos : 0 < R := by linarith
  have hR_le : R ≤ 1 + δ_exit := by
    have h1 : dx ^ 2 + dy ^ 2 ≤ (dx + |dy|) ^ 2 := by
      have hsq : |dy| ^ 2 = dy ^ 2 := sq_abs dy
      nlinarith [abs_nonneg dy]
    have h2 : R ≤ dx + |dy| := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by linarith [abs_nonneg dy] : 0 ≤ dx + |dy|)] at this
    linarith
  let t_sh : ℝ := R - 1
  have htsh_pos : 0 < t_sh := by linarith
  have htsh_le : t_sh ≤ δ_exit := by linarith
  let θ : ℝ := Real.arcsin (dy / R)
  have hdyR_abs : |dy / R| ≤ 1 / 32 := by
    rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
    have : 1 ≤ R := by linarith
    nlinarith [abs_nonneg dy]
  have hθ_sin : Real.sin θ = dy / R :=
    Real.sin_arcsin (by linarith [(abs_le.mp hdyR_abs).1]) (by linarith [(abs_le.mp hdyR_abs).2])
  have hθ_cos : Real.cos θ = dx / R := by
    rw [Real.cos_arcsin]
    have hsq : 1 - (dy / R) ^ 2 = (dx / R) ^ 2 := by
      have hR2 : R ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hR_pos.ne']; linarith
    rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) hR_pos.le)]
  have hθ_abs : |θ| ≤ 1 / 16 := by
    have hsin16 : (1 / 32 : ℝ) < Real.sin (1 / 16 : ℝ) := by
      have h := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 16 by norm_num) (by norm_num)
      linarith
    have harc_lt : Real.arcsin (1 / 32 : ℝ) < 1 / 16 := by
      rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 1 / 16)
        (by linarith [Real.pi_gt_three] : (1 / 16 : ℝ) ≤ Real.pi / 2)]
      exact Real.arcsin_lt_arcsin (by norm_num) hsin16 (Real.sin_le_one _)
    rw [abs_le]; constructor
    · have : -(1 / 16 : ℝ) < Real.arcsin (-(1 / 32 : ℝ)) := by rw [Real.arcsin_neg]; linarith
      exact this.le.trans (Real.arcsin_le_arcsin (abs_le.mp hdyR_abs).1)
    · exact (Real.arcsin_le_arcsin (abs_le.mp hdyR_abs).2).trans harc_lt.le
  let y : Euc 2 := WithLp.toLp 2 ![8 * (ψ - φ_star), 8 * s31cSgnVal sgn * θ]
  have hy_norm : ‖y‖ ≤ 1 := by
    have hsq : ‖y‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have h0 : |8 * (ψ - φ_star)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have h1 : |8 * s31cSgnVal sgn * θ| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), s31cSgnVal_abs, mul_one]; linarith
      have h0s : (8 * (ψ - φ_star)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [(abs_le.mp h0).1, (abs_le.mp h0).2]
      have h1s : (8 * s31cSgnVal sgn * θ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
      linarith
    nlinarith [norm_nonneg y]
  obtain ⟨u, hu, huv⟩ := s31cCircleIso_one_surj_sphere isB s_star hv
  refine ⟨torusThickMap (rotAngle2D ((1 / 8 : ℝ) * y 0) torusAntiE0) u
      ((1 + t_sh) • rotAngle2D ((1 / 8 : ℝ) * y 1) torusAntiE0),
    ⟨u, y, t_sh, hu, hy_norm, htsh_pos, htsh_le, rfl⟩, ?_⟩
  rw [s31c_s2bShellPinched_on_exit isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn hu htsh_pos.le (htsh_le.trans hδ_le), huv]
  congr 1; congr 1
  · ext i; fin_cases i
    · change τ_star - s31cSgnVal sgn * ε_t1 * (1 + t_sh) * Real.sin ((1 / 8 : ℝ) * (8 * s31cSgnVal sgn * θ)) = α
      have hang : (1 / 8 : ℝ) * (8 * s31cSgnVal sgn * θ) = s31cSgnVal sgn * θ := by ring
      rw [hang]
      have hsin_s : Real.sin (s31cSgnVal sgn * θ) = s31cSgnVal sgn * Real.sin θ := by
        cases sgn <;> simp [s31cSgnVal, Real.sin_neg]
      rw [hsin_s, hθ_sin, show 1 + t_sh = R by dsimp only [t_sh]; ring]
      have hsq := s31cSgnVal_sq sgn
      dsimp only [dy]; field_simp [hR_pos.ne', ht1.ne']; linear_combination -(ε_t1 * (τ_star - α)) * hsq
    · change φ_star + (1 / 8 : ℝ) * (8 * (ψ - φ_star)) = ψ; ring
  · congr 1
    change 1 + ε_s - ε_t0 * (1 + t_sh) * Real.cos ((1 / 8 : ℝ) * (8 * s31cSgnVal sgn * θ)) = r
    have hang : (1 / 8 : ℝ) * (8 * s31cSgnVal sgn * θ) = s31cSgnVal sgn * θ := by ring
    rw [hang]
    have hcos_s : Real.cos (s31cSgnVal sgn * θ) = Real.cos θ := by
      cases sgn <;> simp [s31cSgnVal, Real.cos_neg]
    rw [hcos_s, hθ_cos, show 1 + t_sh = R by dsimp only [t_sh]; ring]
    dsimp only [dx]; field_simp [hR_pos.ne', ht0.ne']; ring

end ShellExitBox

/-! ## Section 2: Compact Model-Path Tube Radius & Derivative Bounds -/

section ModelPathTubeRadius

/-- Compact 3D core of `s31cMerTubeModelPath ∪ {α = α_seam, ψ = 0, r ∈ [1 + ε_seam, r_seam]}`. -/
def s31cMerTubeCore3D (τ φ r_gap r_cross r_seam ε_seam : ℝ) : Set (Euc 3) :=
  {p : Euc 3 |
    (p 0 ∈ Set.Icc τ (7 / 64 : ℝ) ∧ p 1 ∈ Set.Icc (min φ 0) (max φ 0) ∧ p 2 = r_gap) ∨
    (p 0 = 7 / 64 ∧ p 1 = 0 ∧ p 2 ∈ Set.Icc r_cross r_gap) ∨
    (p 0 ∈ Set.Icc (7 / 64 : ℝ) (Real.pi / 2) ∧ p 1 = 0 ∧ p 2 = r_cross) ∨
    (p 0 = Real.pi / 2 ∧ p 1 = 0 ∧ p 2 ∈ Set.Icc r_seam r_cross) ∨
    (p 0 ∈ Set.Icc (Real.pi / 2) s31cMerTubeSeamAlpha ∧ p 1 = 0 ∧ p 2 = r_seam) ∨
    (p 0 = s31cMerTubeSeamAlpha ∧ p 1 = 0 ∧ p 2 ∈ Set.Icc (1 + ε_seam) r_seam)}

lemma s31cMerTubeCore3D_isCompact (τ φ r_gap r_cross r_seam ε_seam : ℝ) :
    IsCompact (s31cMerTubeCore3D τ φ r_gap r_cross r_seam ε_seam) := by
  let e3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hbox : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ),
      IsCompact {p : Euc 3 | p 0 ∈ Set.Icc a₁ b₁ ∧ p 1 ∈ Set.Icc a₂ b₂ ∧ p 2 ∈ Set.Icc a₃ b₃} := fun a₁ b₁ a₂ b₂ a₃ b₃ => by
    have hEq : {p : Euc 3 | p 0 ∈ Set.Icc a₁ b₁ ∧ p 1 ∈ Set.Icc a₂ b₂ ∧ p 2 ∈ Set.Icc a₃ b₃} =
        (fun t : (ℝ × ℝ) × ℝ => WithLp.toLp 2 ![t.1.1, t.1.2, t.2]) ''
          ((Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) ×ˢ Set.Icc a₃ b₃) := by
      ext p; constructor
      · intro hp; refine ⟨((p 0, p 1), p 2), ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩, ?_⟩
        ext i; fin_cases i <;> rfl
      · rintro ⟨⟨⟨x, y⟩, z⟩, ⟨⟨hx, hy⟩, hz⟩, rfl⟩; exact ⟨hx, hy, hz⟩
    rw [hEq]
    have hcont : Continuous (fun t : (ℝ × ℝ) × ℝ => (WithLp.toLp 2 ![t.1.1, t.1.2, t.2] : Euc 3)) := by
      have : (fun t : (ℝ × ℝ) × ℝ => (WithLp.toLp 2 ![t.1.1, t.1.2, t.2] : Euc 3)) =
          fun t => e3 (fun i : Fin 3 => match i with | ⟨0, _⟩ => t.1.1 | ⟨1, _⟩ => t.1.2 | ⟨2, _⟩ => t.2) := by
        funext t; ext i; fin_cases i <;> rfl
      rw [this]
      refine e3.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
    exact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image hcont
  have hEq : s31cMerTubeCore3D τ φ r_gap r_cross r_seam ε_seam =
      {p : Euc 3 | p 0 ∈ Set.Icc τ (7 / 64 : ℝ) ∧ p 1 ∈ Set.Icc (min φ 0) (max φ 0) ∧ p 2 ∈ Set.Icc r_gap r_gap} ∪
      {p : Euc 3 | p 0 ∈ Set.Icc (7 / 64 : ℝ) (7 / 64) ∧ p 1 ∈ Set.Icc (0 : ℝ) 0 ∧ p 2 ∈ Set.Icc r_cross r_gap} ∪
      {p : Euc 3 | p 0 ∈ Set.Icc (7 / 64 : ℝ) (Real.pi / 2) ∧ p 1 ∈ Set.Icc (0 : ℝ) 0 ∧ p 2 ∈ Set.Icc r_cross r_cross} ∪
      {p : Euc 3 | p 0 ∈ Set.Icc (Real.pi / 2) (Real.pi / 2) ∧ p 1 ∈ Set.Icc (0 : ℝ) 0 ∧ p 2 ∈ Set.Icc r_seam r_cross} ∪
      {p : Euc 3 | p 0 ∈ Set.Icc (Real.pi / 2) s31cMerTubeSeamAlpha ∧ p 1 ∈ Set.Icc (0 : ℝ) 0 ∧ p 2 ∈ Set.Icc r_seam r_seam} ∪
      {p : Euc 3 | p 0 ∈ Set.Icc s31cMerTubeSeamAlpha s31cMerTubeSeamAlpha ∧ p 1 ∈ Set.Icc (0 : ℝ) 0 ∧ p 2 ∈ Set.Icc (1 + ε_seam) r_seam} := by
    ext p; simp only [s31cMerTubeCore3D, mem_setOf_eq, mem_union, Set.Icc_self, mem_singleton_iff]
    tauto
  rw [hEq]
  exact (((((hbox _ _ _ _ _ _).union (hbox _ _ _ _ _ _)).union (hbox _ _ _ _ _ _)).union
    (hbox _ _ _ _ _ _)).union (hbox _ _ _ _ _ _)).union (hbox _ _ _ _ _ _)

/-- Uniform tube radius `δ_path > 0` around `s31cMerTubeCore3D` inside any open `W_path`. -/
lemma s31c_exists_path_tube_radius (isB : Bool) {τ φ r_gap r_cross r_seam ε_seam : ℝ}
    (hε0 : 0 < ε_seam) {W_path : Set Euc4} (hW_open : IsOpen W_path)
    (hPath_sub : s31cMerTubeModelPath isB τ φ r_gap r_cross r_seam ⊆ W_path)
    (hDrop_sub : s31cMerTubeSeamDropSet isB r_seam ⊆ W_path) :
    ∃ δ_path : ℝ, 0 < δ_path ∧ δ_path ≤ 1 / 64 ∧
      ∀ (p₀ p : Euc 3) (v : Euc 2), p₀ ∈ s31cMerTubeCore3D τ φ r_gap r_cross r_seam ε_seam →
        ‖v‖ = 1 → |p 0 - p₀ 0| ≤ δ_path → |p 1 - p₀ 1| ≤ δ_path → |p 2 - p₀ 2| ≤ δ_path →
        s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![p 0, p 1], (p 2) • v)) ∈ W_path := by
  let F : Euc 3 × Euc 2 → Euc4 := fun q =>
    s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![q.1 0, q.1 1], (q.1 2) • q.2))
  have hF_cont : Continuous F := by
    have hp0 : Continuous (fun q : Euc 3 × Euc 2 => q.1 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_fst
    have hp1 : Continuous (fun q : Euc 3 × Euc 2 => q.1 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_fst
    have hp2 : Continuous (fun q : Euc 3 × Euc 2 => q.1 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_fst
    have hpair : Continuous (fun q : Euc 3 × Euc 2 => (WithLp.toLp 2 ![q.1 0, q.1 1] : Euc 2)) := by
      have : (fun q : Euc 3 × Euc 2 => (WithLp.toLp 2 ![q.1 0, q.1 1] : Euc 2)) =
          fun q => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => match i with | ⟨0, _⟩ => q.1 0 | ⟨1, _⟩ => q.1 1) := by
        funext q; ext i; fin_cases i <;> rfl
      rw [this]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by fin_cases i; exact hp0; exact hp1)
    exact (s31cMerTubeChart4D_contDiff isB).continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (hpair.prodMk (hp2.smul continuous_snd)))
  let K : Set (Euc 3 × Euc 2) := s31cMerTubeCore3D τ φ r_gap r_cross r_seam ε_seam ×ˢ Metric.sphere (0 : Euc 2) 1
  have hK_cpt : IsCompact K := (s31cMerTubeCore3D_isCompact τ φ r_gap r_cross r_seam ε_seam).prod (isCompact_sphere 0 1)
  have hK_sub : K ⊆ F ⁻¹' W_path := by
    rintro ⟨p, v⟩ ⟨hp, hv⟩
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    change s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![p 0, p 1], (p 2) • v)) ∈ W_path
    rw [s31cMerTubeChart4D_apply]
    rcases hp with h1 | h2 | h3 | h4 | h5 | h6
    · exact hPath_sub ⟨p 0, p 1, p 2, v, hv1, rfl, Or.inl h1⟩
    · exact hPath_sub ⟨p 0, p 1, p 2, v, hv1, rfl, Or.inr (Or.inl h2)⟩
    · exact hPath_sub ⟨p 0, p 1, p 2, v, hv1, rfl, Or.inr (Or.inr (Or.inl h3))⟩
    · exact hPath_sub ⟨p 0, p 1, p 2, v, hv1, rfl, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
    · exact hPath_sub ⟨p 0, p 1, p 2, v, hv1, rfl, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
    · exact hDrop_sub ⟨p 2, v, hv1, by linarith [h6.2.2.1], h6.2.2.2, by rw [h6.1, h6.2.1]⟩
  obtain ⟨r₀, hr₀0, hr₀_sub⟩ := hK_cpt.exists_thickening_subset_open (hW_open.preimage hF_cont) hK_sub
  let δ_path : ℝ := min (1 / 64 : ℝ) (r₀ / 4)
  refine ⟨δ_path, lt_min (by norm_num) (by positivity), min_le_left _ _, fun p₀ p v hp₀ hv h0 h1 h2 => ?_⟩
  have hδ_le : δ_path ≤ r₀ / 4 := min_le_right _ _
  have hmem : (p, v) ∈ Metric.thickening r₀ K := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(p₀, v), ⟨hp₀, mem_sphere_zero_iff_norm.mpr hv⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    have hsq : ‖p - p₀‖ ^ 2 < r₀ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have s0 : (p 0 - p₀ 0) ^ 2 ≤ δ_path ^ 2 := by nlinarith [(abs_le.mp h0).1, (abs_le.mp h0).2]
      have s1 : (p 1 - p₀ 1) ^ 2 ≤ δ_path ^ 2 := by nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
      have s2 : (p 2 - p₀ 2) ^ 2 ≤ δ_path ^ 2 := by nlinarith [(abs_le.mp h2).1, (abs_le.mp h2).2]
      nlinarith
    nlinarith [norm_nonneg (p - p₀)]
  exact hr₀_sub hmem

/-- Global derivative bound for scaled `s31cSymTransition ((s - a) / L)`. -/
lemma s31c_exists_symTransition_deriv_bound (a : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s : ℝ, |deriv (fun t : ℝ => s31cSymTransition ((t - a) / L)) s| ≤ M := by
  let f : ℝ → ℝ := fun t => s31cSymTransition ((t - a) / L)
  have hf_cd : ContDiff ℝ ∞ f := s31cSymTransition_contDiff.comp ((contDiff_id.sub contDiff_const).div_const L)
  have hfd_cont : Continuous (fun t => |deriv f t|) := (hf_cd.continuous_deriv (by simp)).abs
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : a ≤ a + L))
    hfd_cont.continuousOn
  let M : ℝ := max 1 |deriv f t_max|
  refine ⟨M, le_max_left _ _, fun s => ?_⟩
  by_cases hmem : s ∈ Set.Icc a (a + L)
  · exact (ht_max hmem).trans (le_max_right _ _)
  · have h0 : deriv f s = 0 := by
      rcases not_and_or.mp hmem with hlt | hgt
      · push Not at hlt
        have hev : f =ᶠ[𝓝 s] fun _ => (0 : ℝ) := Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht =>
          s31cSymTransition_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
        rw [hev.deriv_eq, deriv_const]
      · push Not at hgt
        have hev : f =ᶠ[𝓝 s] fun _ => (1 : ℝ) := Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht =>
          s31cSymTransition_one_of_one_le ((one_le_div hL).mpr (by linarith))
        rw [hev.deriv_eq, deriv_const]
    rw [h0, abs_zero]; linarith [le_max_left (1 : ℝ) |deriv f t_max|]

end ModelPathTubeRadius

/-! ## Section 3: 4-Case Non-Degenerate Staircase Legs (`s31c_exists_staircase_legs`) -/

section StaircaseLegs

/-- Builds strictly positive alternating `-r`/`+α` leg lengths `L : Fin n → ℝ` (`n ∈ {4, 6, 8}`)
starting at `(τ, r_start)` and ending with the `+α` seam push `(α_seam → α_seam + L_push)` at
`r = 1 + ε_seam`, handling all 4 equality/strictness cases of `r_seam ≤ r_cross ≤ r_gap` uniformly! -/
lemma s31c_exists_staircase_legs
    {τ φ_star r_start r_gap r_cross r_seam ε_seam L_push : ℝ}
    (hτ0 : 0 < τ) (hτ16 : τ ≤ 1 / 16)
    (hε0 : 0 < ε_seam) (hr_seam : 1 + 4 * ε_seam < r_seam)
    (hr_sc : r_seam ≤ r_cross) (hr_cg : r_cross ≤ r_gap) (hr_gs : r_gap < r_start)
    (hLpush0 : 0 < L_push) :
    ∃ (n : ℕ) (L : Fin n → ℝ),
      4 ≤ n ∧ n % 2 = 0 ∧
      (∀ k : Fin n, 0 < L k) ∧
      L ⟨0, by omega⟩ = r_start - r_gap ∧
      (7 / 64 : ℝ) - τ ≤ L ⟨1, by omega⟩ ∧
      L ⟨n - 1, by omega⟩ = L_push ∧
      let A_v : ℕ → ℝ := fun k => τ + ∑ i ∈ Finset.range k, if h : i < n then (if i % 2 = 1 then L ⟨i, h⟩ else 0) else 0
      let R_v : ℕ → ℝ := fun k => r_start - ∑ i ∈ Finset.range k, if h : i < n then (if i % 2 = 0 then L ⟨i, h⟩ else 0) else 0
      R_v 1 = r_gap ∧ A_v (n - 1) = s31cMerTubeSeamAlpha ∧ A_v n = s31cMerTubeSeamAlpha + L_push ∧
      R_v (n - 1) = 1 + ε_seam ∧ R_v n = 1 + ε_seam ∧
      (∀ (k : Fin n), 1 ≤ k.1 → k.1 < n - 1 →
        (k.1 % 2 = 0 → ∀ r_v ∈ Set.Icc (R_v (k.1 + 1)) (R_v k.1),
          (WithLp.toLp 2 ![A_v k.1, (0 : ℝ), r_v] : Euc 3) ∈ s31cMerTubeCore3D τ φ_star r_gap r_cross r_seam ε_seam) ∧
        (k.1 % 2 = 1 → ∀ α_v ∈ Set.Icc (A_v k.1) (A_v (k.1 + 1)), ∀ ψ_v : ℝ,
          (k.1 = 1 ∧ α_v ≤ 7 / 64 → ψ_v ∈ Set.Icc (min φ_star 0) (max φ_star 0)) →
          (¬ (k.1 = 1 ∧ α_v ≤ 7 / 64) → ψ_v = 0) →
          (WithLp.toLp 2 ![α_v, ψ_v, R_v k.1] : Euc 3) ∈ s31cMerTubeCore3D τ φ_star r_gap r_cross r_seam ε_seam)) := by
  have hαs_gt : Real.pi / 2 < s31cMerTubeSeamAlpha := by
    unfold s31cMerTubeSeamAlpha; linarith [s31cMerTubeSeamAngle_bounds.2, Real.pi_pos]
  have hpi2_gt : (7 / 64 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  by_cases hcg : r_cross < r_gap
  · by_cases hsc : r_seam < r_cross
    · -- Case 1: `n = 8`:
      let L : Fin 8 → ℝ := ![r_start - r_gap, 7 / 64 - τ, r_gap - r_cross, Real.pi / 2 - 7 / 64,
        r_cross - r_seam, s31cMerTubeSeamAlpha - Real.pi / 2, r_seam - (1 + ε_seam), L_push]
      refine ⟨8, L, by omega, by omega, ?_, rfl, le_rfl, rfl, ?_⟩
      · intro k; fin_cases k <;> simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.tail_cons, Matrix.cons_val_fin_one] <;> linarith
      · refine ⟨by simp [L, Finset.sum_range_succ], by simp [L, Finset.sum_range_succ]; ring,
          by simp [L, Finset.sum_range_succ]; ring, by simp [L, Finset.sum_range_succ]; ring,
          by simp [L, Finset.sum_range_succ]; ring, ?_⟩
        intro k hk1 hkn
        fin_cases k
        all_goals try omega
        · refine ⟨fun h => by omega, fun _ α hα ψ hψ1 _ => ?_⟩
          have hA1 : τ + ∑ i ∈ Finset.range 1, (if h : i < 8 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = τ := by
            simp [L, Finset.sum_range_succ]
          have hA2 : τ + ∑ i ∈ Finset.range 2, (if h : i < 8 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = 7 / 64 := by
            simp [L, Finset.sum_range_succ]
          have hR1 : r_start - ∑ i ∈ Finset.range 1, (if h : i < 8 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_gap := by
            simp [L, Finset.sum_range_succ]
          rw [hA1, hA2] at hα; rw [hR1]
          exact Or.inl ⟨hα, hψ1 ⟨rfl, hα.2⟩, rfl⟩
        · refine ⟨fun _ r_v hr => ?_, fun h => by omega⟩
          have hA2 : τ + ∑ i ∈ Finset.range 2, (if h : i < 8 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = 7 / 64 := by
            simp [L, Finset.sum_range_succ]
          have hR2 : r_start - ∑ i ∈ Finset.range 2, (if h : i < 8 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_gap := by
            simp [L, Finset.sum_range_succ]
          have hR3 : r_start - ∑ i ∈ Finset.range 3, (if h : i < 8 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_cross := by
            simp [L, Finset.sum_range_succ]
          rw [hR2, hR3] at hr; rw [hA2]
          exact Or.inr (Or.inl ⟨rfl, rfl, hr⟩)
        · refine ⟨fun h => by omega, fun _ α hα ψ _ hψ0 => ?_⟩
          have hA3 : τ + ∑ i ∈ Finset.range 3, (if h : i < 8 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = 7 / 64 := by
            simp [L, Finset.sum_range_succ]
          have hA4 : τ + ∑ i ∈ Finset.range 4, (if h : i < 8 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = Real.pi / 2 := by
            simp [L, Finset.sum_range_succ]
          have hR3 : r_start - ∑ i ∈ Finset.range 3, (if h : i < 8 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_cross := by
            simp [L, Finset.sum_range_succ]
          rw [hA3, hA4] at hα; rw [hR3]
          exact Or.inr (Or.inr (Or.inl ⟨hα, hψ0 (by intro ⟨h, _⟩; omega), rfl⟩))
        · refine ⟨fun _ r_v hr => ?_, fun h => by omega⟩
          have hA4 : τ + ∑ i ∈ Finset.range 4, (if h : i < 8 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = Real.pi / 2 := by
            simp [L, Finset.sum_range_succ]
          have hR4 : r_start - ∑ i ∈ Finset.range 4, (if h : i < 8 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_cross := by
            simp [L, Finset.sum_range_succ]
          have hR5 : r_start - ∑ i ∈ Finset.range 5, (if h : i < 8 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_seam := by
            simp [L, Finset.sum_range_succ]
          rw [hR4, hR5] at hr; rw [hA4]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hr⟩)))
        · refine ⟨fun h => by omega, fun _ α hα ψ _ hψ0 => ?_⟩
          have hA5 : τ + ∑ i ∈ Finset.range 5, (if h : i < 8 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = Real.pi / 2 := by
            simp [L, Finset.sum_range_succ]
          have hA6 : τ + ∑ i ∈ Finset.range 6, (if h : i < 8 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = s31cMerTubeSeamAlpha := by
            simp [L, Finset.sum_range_succ]
          have hR5 : r_start - ∑ i ∈ Finset.range 5, (if h : i < 8 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_seam := by
            simp [L, Finset.sum_range_succ]
          rw [hA5, hA6] at hα; rw [hR5]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hα, hψ0 (by intro ⟨h, _⟩; omega), rfl⟩))))
        · refine ⟨fun _ r_v hr => ?_, fun h => by omega⟩
          have hA6 : τ + ∑ i ∈ Finset.range 6, (if h : i < 8 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = s31cMerTubeSeamAlpha := by
            simp [L, Finset.sum_range_succ]
          have hR6 : r_start - ∑ i ∈ Finset.range 6, (if h : i < 8 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_seam := by
            simp [L, Finset.sum_range_succ]
          have hR7 : r_start - ∑ i ∈ Finset.range 7, (if h : i < 8 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = 1 + ε_seam := by
            simp [L, Finset.sum_range_succ]
          rw [hR6, hR7] at hr; rw [hA6]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hr⟩))))
    · -- Case 2: `r_cross < r_gap` and `r_seam = r_cross`, `n = 6`:
      have hsc_eq : r_seam = r_cross := le_antisymm hr_sc (le_of_not_gt hsc)
      let L : Fin 6 → ℝ := ![r_start - r_gap, 7 / 64 - τ, r_gap - r_cross, s31cMerTubeSeamAlpha - 7 / 64,
        r_seam - (1 + ε_seam), L_push]
      refine ⟨6, L, by omega, by omega, ?_, rfl, le_rfl, rfl, ?_⟩
      · intro k; fin_cases k <;> simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.tail_cons, Matrix.cons_val_fin_one] <;> linarith
      · refine ⟨by simp [L, Finset.sum_range_succ], by simp [L, Finset.sum_range_succ]; ring,
          by simp [L, Finset.sum_range_succ]; ring, by simp [L, Finset.sum_range_succ, hsc_eq]; ring,
          by simp [L, Finset.sum_range_succ, hsc_eq]; ring, ?_⟩
        intro k hk1 hkn
        fin_cases k
        all_goals try omega
        · refine ⟨fun h => by omega, fun _ α hα ψ hψ1 _ => ?_⟩
          have hA1 : τ + ∑ i ∈ Finset.range 1, (if h : i < 6 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = τ := by
            simp [L, Finset.sum_range_succ]
          have hA2 : τ + ∑ i ∈ Finset.range 2, (if h : i < 6 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = 7 / 64 := by
            simp [L, Finset.sum_range_succ]
          have hR1 : r_start - ∑ i ∈ Finset.range 1, (if h : i < 6 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_gap := by
            simp [L, Finset.sum_range_succ]
          rw [hA1, hA2] at hα; rw [hR1]
          exact Or.inl ⟨hα, hψ1 ⟨rfl, hα.2⟩, rfl⟩
        · refine ⟨fun _ r_v hr => ?_, fun h => by omega⟩
          have hA2 : τ + ∑ i ∈ Finset.range 2, (if h : i < 6 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = 7 / 64 := by
            simp [L, Finset.sum_range_succ]
          have hR2 : r_start - ∑ i ∈ Finset.range 2, (if h : i < 6 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_gap := by
            simp [L, Finset.sum_range_succ]
          have hR3 : r_start - ∑ i ∈ Finset.range 3, (if h : i < 6 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_cross := by
            simp [L, Finset.sum_range_succ]
          rw [hR2, hR3] at hr; rw [hA2]
          exact Or.inr (Or.inl ⟨rfl, rfl, hr⟩)
        · refine ⟨fun h => by omega, fun _ α hα ψ _ hψ0 => ?_⟩
          have hA3 : τ + ∑ i ∈ Finset.range 3, (if h : i < 6 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = 7 / 64 := by
            simp [L, Finset.sum_range_succ]
          have hA4 : τ + ∑ i ∈ Finset.range 4, (if h : i < 6 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = s31cMerTubeSeamAlpha := by
            simp [L, Finset.sum_range_succ]
          have hR3 : r_start - ∑ i ∈ Finset.range 3, (if h : i < 6 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_cross := by
            simp [L, Finset.sum_range_succ]
          rw [hA3, hA4] at hα; rw [hR3]
          have hψ : ψ = 0 := hψ0 (by intro ⟨h, _⟩; omega)
          rcases le_total α (Real.pi / 2) with hle | hge
          · exact Or.inr (Or.inr (Or.inl ⟨⟨hα.1, hle⟩, hψ, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hge, hα.2⟩, hψ, hsc_eq.symm⟩))))
        · refine ⟨fun _ r_v hr => ?_, fun h => by omega⟩
          have hA4 : τ + ∑ i ∈ Finset.range 4, (if h : i < 6 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = s31cMerTubeSeamAlpha := by
            simp [L, Finset.sum_range_succ]
          have hR4 : r_start - ∑ i ∈ Finset.range 4, (if h : i < 6 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_seam := by
            simp [L, Finset.sum_range_succ, hsc_eq]
          have hR5 : r_start - ∑ i ∈ Finset.range 5, (if h : i < 6 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = 1 + ε_seam := by
            simp [L, Finset.sum_range_succ, hsc_eq]; ring
          rw [hR4, hR5] at hr; rw [hA4]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hr⟩))))
  · have hcg_eq : r_cross = r_gap := le_antisymm hr_cg (le_of_not_gt hcg)
    by_cases hsc : r_seam < r_cross
    · -- Case 3: `r_cross = r_gap`, `r_seam < r_cross`, `n = 6`:
      let L : Fin 6 → ℝ := ![r_start - r_gap, Real.pi / 2 - τ, r_gap - r_seam, s31cMerTubeSeamAlpha - Real.pi / 2,
        r_seam - (1 + ε_seam), L_push]
      refine ⟨6, L, by omega, by omega, ?_, rfl, by simp [L]; linarith, rfl, ?_⟩
      · intro k; fin_cases k <;> simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.tail_cons, Matrix.cons_val_fin_one] <;> linarith
      · refine ⟨by simp [L, Finset.sum_range_succ], by simp [L, Finset.sum_range_succ]; ring,
          by simp [L, Finset.sum_range_succ]; ring, by simp [L, Finset.sum_range_succ]; ring,
          by simp [L, Finset.sum_range_succ]; ring, ?_⟩
        intro k hk1 hkn
        fin_cases k
        all_goals try omega
        · refine ⟨fun h => by omega, fun _ α hα ψ hψ1 hψ0 => ?_⟩
          have hA1 : τ + ∑ i ∈ Finset.range 1, (if h : i < 6 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = τ := by
            simp [L, Finset.sum_range_succ]
          have hA2 : τ + ∑ i ∈ Finset.range 2, (if h : i < 6 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = Real.pi / 2 := by
            simp [L, Finset.sum_range_succ]
          have hR1 : r_start - ∑ i ∈ Finset.range 1, (if h : i < 6 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_gap := by
            simp [L, Finset.sum_range_succ]
          rw [hA1, hA2] at hα; rw [hR1]
          by_cases hle : α ≤ 7 / 64
          · exact Or.inl ⟨⟨hα.1, hle⟩, hψ1 ⟨rfl, hle⟩, rfl⟩
          · push Not at hle
            exact Or.inr (Or.inr (Or.inl ⟨⟨hle.le, hα.2⟩, hψ0 (by intro ⟨_, h⟩; linarith), hcg_eq.symm⟩))
        · refine ⟨fun _ r_v hr => ?_, fun h => by omega⟩
          have hA2 : τ + ∑ i ∈ Finset.range 2, (if h : i < 6 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = Real.pi / 2 := by
            simp [L, Finset.sum_range_succ]
          have hR2 : r_start - ∑ i ∈ Finset.range 2, (if h : i < 6 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_cross := by
            simp [L, Finset.sum_range_succ, hcg_eq]
          have hR3 : r_start - ∑ i ∈ Finset.range 3, (if h : i < 6 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_seam := by
            simp [L, Finset.sum_range_succ]
          rw [hR2, hR3] at hr; rw [hA2]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hr⟩)))
        · refine ⟨fun h => by omega, fun _ α hα ψ _ hψ0 => ?_⟩
          have hA3 : τ + ∑ i ∈ Finset.range 3, (if h : i < 6 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = Real.pi / 2 := by
            simp [L, Finset.sum_range_succ]
          have hA4 : τ + ∑ i ∈ Finset.range 4, (if h : i < 6 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = s31cMerTubeSeamAlpha := by
            simp [L, Finset.sum_range_succ]
          have hR3 : r_start - ∑ i ∈ Finset.range 3, (if h : i < 6 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_seam := by
            simp [L, Finset.sum_range_succ]
          rw [hA3, hA4] at hα; rw [hR3]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hα, hψ0 (by intro ⟨h, _⟩; omega), rfl⟩))))
        · refine ⟨fun _ r_v hr => ?_, fun h => by omega⟩
          have hA4 : τ + ∑ i ∈ Finset.range 4, (if h : i < 6 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = s31cMerTubeSeamAlpha := by
            simp [L, Finset.sum_range_succ]
          have hR4 : r_start - ∑ i ∈ Finset.range 4, (if h : i < 6 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_seam := by
            simp [L, Finset.sum_range_succ]
          have hR5 : r_start - ∑ i ∈ Finset.range 5, (if h : i < 6 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = 1 + ε_seam := by
            simp [L, Finset.sum_range_succ]
          rw [hR4, hR5] at hr; rw [hA4]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hr⟩))))
    · -- Case 4: `r_seam = r_cross = r_gap`, `n = 4`:
      have hsc_eq : r_seam = r_cross := le_antisymm hr_sc (le_of_not_gt hsc)
      have hsg_eq : r_seam = r_gap := hsc_eq.trans hcg_eq
      let L : Fin 4 → ℝ := ![r_start - r_gap, s31cMerTubeSeamAlpha - τ, r_seam - (1 + ε_seam), L_push]
      refine ⟨4, L, by omega, by omega, ?_, rfl, by simp [L]; linarith, rfl, ?_⟩
      · intro k; fin_cases k <;> simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.tail_cons, Matrix.cons_val_fin_one] <;> linarith
      · refine ⟨by simp [L, Finset.sum_range_succ], by simp [L, Finset.sum_range_succ]; ring,
          by simp [L, Finset.sum_range_succ]; ring, by simp [L, Finset.sum_range_succ, hsg_eq]; ring,
          by simp [L, Finset.sum_range_succ, hsg_eq]; ring, ?_⟩
        intro k hk1 hkn
        fin_cases k
        all_goals try omega
        · refine ⟨fun h => by omega, fun _ α hα ψ hψ1 hψ0 => ?_⟩
          have hA1 : τ + ∑ i ∈ Finset.range 1, (if h : i < 4 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = τ := by
            simp [L, Finset.sum_range_succ]
          have hA2 : τ + ∑ i ∈ Finset.range 2, (if h : i < 4 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = s31cMerTubeSeamAlpha := by
            simp [L, Finset.sum_range_succ]
          have hR1 : r_start - ∑ i ∈ Finset.range 1, (if h : i < 4 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_gap := by
            simp [L, Finset.sum_range_succ]
          rw [hA1, hA2] at hα; rw [hR1]
          by_cases hle : α ≤ 7 / 64
          · exact Or.inl ⟨⟨hα.1, hle⟩, hψ1 ⟨rfl, hle⟩, rfl⟩
          · push Not at hle
            have hψ : ψ = 0 := hψ0 (by intro ⟨_, h⟩; linarith)
            rcases le_total α (Real.pi / 2) with hle2 | hge2
            · exact Or.inr (Or.inr (Or.inl ⟨⟨hle.le, hle2⟩, hψ, hcg_eq.symm⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hge2, hα.2⟩, hψ, hsg_eq.symm⟩))))
        · refine ⟨fun _ r_v hr => ?_, fun h => by omega⟩
          have hA2 : τ + ∑ i ∈ Finset.range 2, (if h : i < 4 then if i % 2 = 1 then L ⟨i, h⟩ else 0 else 0) = s31cMerTubeSeamAlpha := by
            simp [L, Finset.sum_range_succ]
          have hR2 : r_start - ∑ i ∈ Finset.range 2, (if h : i < 4 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = r_seam := by
            simp [L, Finset.sum_range_succ, hsg_eq]
          have hR3 : r_start - ∑ i ∈ Finset.range 3, (if h : i < 4 then if i % 2 = 0 then L ⟨i, h⟩ else 0 else 0) = 1 + ε_seam := by
            simp [L, Finset.sum_range_succ, hsg_eq]; ring
          rw [hR2, hR3] at hr; rw [hA2]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hr⟩))))

end StaircaseLegs

/-! ## Section 4: 3D Block-Triangular `fderiv` Bijectivity & Local 2D Band Helpers -/

section Block3DHelpers

/-- Block-triangular 3D derivative criterion: factors out the affine `w₀` coordinate once and for all. -/
lemma s31c_fderiv3_bij_of_block {G : Euc 3 → Euc 3} {F₂ : Euc 2 → Euc 2} {ψ_c a_ψ : ℝ → ℝ} {p : Euc 3}
    (hG_diff : DifferentiableAt ℝ G p)
    (hF₂_diff : DifferentiableAt ℝ F₂ (WithLp.toLp 2 ![p 0, p 2]))
    (hF₂_bij : Function.Bijective (fderiv ℝ F₂ (WithLp.toLp 2 ![p 0, p 2])))
    (ha_ne : a_ψ (p 0) ≠ 0)
    (hev : G =ᶠ[𝓝 p] fun q =>
      WithLp.toLp 2 ![(F₂ (WithLp.toLp 2 ![q 0, q 2])) 0,
                      ψ_c (q 0) + a_ψ (q 0) * q 1,
                      (F₂ (WithLp.toLp 2 ![q 0, q 2])) 1]) :
    Function.Bijective (fderiv ℝ G p) := by
  suffices hinj : Function.Injective (fderiv ℝ G p) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul ℝ v)
  have hGγ : HasDerivAt (fun t : ℝ => G (p + t • v)) 0 0 := by
    have h1 : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) := by simpa using hG_diff.hasFDerivAt
    have h2 := h1.comp_hasDerivAt 0 hline
    rwa [hv] at h2
  have hev_t : (fun t : ℝ => G (p + t • v)) =ᶠ[𝓝 (0 : ℝ)] fun t =>
      WithLp.toLp 2 ![(F₂ (WithLp.toLp 2 ![p 0 + t * v 0, p 2 + t * v 2])) 0,
                      ψ_c (p 0 + t * v 0) + a_ψ (p 0 + t * v 0) * (p 1 + t * v 1),
                      (F₂ (WithLp.toLp 2 ![p 0 + t * v 0, p 2 + t * v 2])) 1] := by
    have hcont : Continuous (fun t : ℝ => p + t • v) := continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (by simpa using hev)] with t ht
    simpa using ht
  have hGγ' : HasDerivAt (fun t : ℝ =>
      WithLp.toLp 2 ![(F₂ (WithLp.toLp 2 ![p 0 + t * v 0, p 2 + t * v 2])) 0,
                      ψ_c (p 0 + t * v 0) + a_ψ (p 0 + t * v 0) * (p 1 + t * v 1),
                      (F₂ (WithLp.toLp 2 ![p 0 + t * v 0, p 2 + t * v 2])) 1]) 0 0 :=
    hGγ.congr_of_eventuallyEq hev_t.symm
  let p₂ : Euc 2 := WithLp.toLp 2 ![p 0, p 2]
  let v₂ : Euc 2 := WithLp.toLp 2 ![v 0, v 2]
  have hline₂ : HasDerivAt (fun t : ℝ => p₂ + t • v₂) v₂ 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v₂).const_add p₂).congr_deriv (one_smul ℝ v₂)
  have hF₂γ : HasDerivAt (fun t : ℝ => F₂ (p₂ + t • v₂)) (fderiv ℝ F₂ p₂ v₂) 0 := by
    have h1 : HasFDerivAt F₂ (fderiv ℝ F₂ p₂) (p₂ + (0 : ℝ) • v₂) := by simpa using hF₂_diff.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hline₂
  have hEq₂ : ∀ t : ℝ, p₂ + t • v₂ = WithLp.toLp 2 ![p 0 + t * v 0, p 2 + t * v 2] := fun t => by
    ext i; fin_cases i <;> simp [p₂, v₂]
  have hf0 : (fderiv ℝ F₂ p₂ v₂) 0 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (F₂ (p₂ + t • v₂)) 0) ((fderiv ℝ F₂ p₂ v₂) 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hF₂γ
    have h2 : HasDerivAt (fun t : ℝ => (F₂ (p₂ + t • v₂)) 0) 0 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hGγ').congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [hEq₂ t])
    exact h1.unique h2
  have hf1 : (fderiv ℝ F₂ p₂ v₂) 1 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (F₂ (p₂ + t • v₂)) 1) ((fderiv ℝ F₂ p₂ v₂) 1) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hF₂γ
    have h2 : HasDerivAt (fun t : ℝ => (F₂ (p₂ + t • v₂)) 1) 0 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hGγ').congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [hEq₂ t])
    exact h1.unique h2
  have hv₂0 : v₂ = 0 := (injective_iff_map_eq_zero _).mp hF₂_bij.1 v₂ (by ext i; fin_cases i; exact hf0; exact hf1)
  have hv0 : v 0 = 0 := by simpa [v₂] using congrArg (fun x : Euc 2 => x 0) hv₂0
  have hv2 : v 2 = 0 := by simpa [v₂] using congrArg (fun x : Euc 2 => x 1) hv₂0
  have hv1 : v 1 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ψ_c (p 0) + a_ψ (p 0) * (p 1 + t * v 1)) (a_ψ (p 0) * v 1) 0 :=
      (((((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv (one_mul _)).const_mul (a_ψ (p 0))).const_add (ψ_c (p 0))
    have h2 : HasDerivAt (fun t : ℝ => ψ_c (p 0) + a_ψ (p 0) * (p 1 + t * v 1)) 0 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hGγ').congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [hv0])
    exact (mul_eq_zero.mp (h1.unique h2)).resolve_left ha_ne
  ext i; fin_cases i; exact hv0; exact hv1; exact hv2

/-- Generic 2D `fderiv` bijectivity helper from explicit partial derivatives `a, b, c, d` with `a * d - b * c ≠ 0`. -/
lemma s31c_fderiv2_bij_of_det {F₂ : Euc 2 → Euc 2} {p : Euc 2} {a b c d : ℝ}
    (hdiff : DifferentiableAt ℝ F₂ p)
    (hdet : a * d - b * c ≠ 0)
    (h0 : ∀ v : Euc 2, HasDerivAt (fun t : ℝ => (F₂ (p + t • v)) 0) (a * v 0 + b * v 1) 0)
    (h1 : ∀ v : Euc 2, HasDerivAt (fun t : ℝ => (F₂ (p + t • v)) 1) (c * v 0 + d * v 1) 0) :
    Function.Bijective (fderiv ℝ F₂ p) := by
  suffices hinj : Function.Injective (fderiv ℝ F₂ p) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul ℝ v)
  have hFγ : HasDerivAt (fun t : ℝ => F₂ (p + t • v)) 0 0 := by
    have hf1 : HasFDerivAt F₂ (fderiv ℝ F₂ p) (p + (0 : ℝ) • v) := by simpa using hdiff.hasFDerivAt
    have hf2 := hf1.comp_hasDerivAt 0 hline
    rwa [hv] at hf2
  have heq0 : a * v 0 + b * v 1 = 0 :=
    (h0 v).unique ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hFγ)
  have heq1 : c * v 0 + d * v 1 = 0 :=
    (h1 v).unique ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hFγ)
  have hv0 : v 0 = 0 := by
    have h : (a * d - b * c) * v 0 = 0 := by linear_combination d * heq0 - b * heq1
    exact (mul_eq_zero.mp h).resolve_left hdet
  have hv1 : v 1 = 0 := by
    have h : (a * d - b * c) * v 1 = 0 := by linear_combination -c * heq0 + a * heq1
    exact (mul_eq_zero.mp h).resolve_left hdet
  ext i; fin_cases i; exact hv0; exact hv1

/-- Band 1 (Polar shell exit) 2D `fderiv` bijectivity & global injectivity:
`λ'(s)` cancels identically in the determinant via `sin² + cos² = 1`! -/
private lemma s31c_band1_polar_props {τ_star ε_s ε_t0 ε_t1 : ℝ} (hεt0 : 0 < ε_t0) (hεt1 : 0 < ε_t1)
    (sgn : Bool) {lam : ℝ → ℝ} (hlam_cd : ContDiff ℝ ∞ lam) (hlam_pos : ∀ s, 0 < lam s) (hlam_le : ∀ s, lam s ≤ 1) :
    let s_u : ℝ → ℝ := fun w₁ => -(s31cSgnVal sgn) * w₁
    let F₁ : Euc 2 → Euc 2 := fun p =>
      WithLp.toLp 2 ![τ_star + ε_t1 * (1 + p 0) * Real.sin ((1 / 8 : ℝ) * lam (p 0) * s_u (p 1)),
                      1 + ε_s - ε_t0 * (1 + p 0) * Real.cos ((1 / 8 : ℝ) * lam (p 0) * s_u (p 1))]
    ContDiff ℝ ∞ F₁ ∧
    (∀ p : Euc 2, -(1 / 2 : ℝ) < p 0 → Function.Bijective (fderiv ℝ F₁ p)) ∧
    Set.InjOn F₁ {p : Euc 2 | -(1 / 2 : ℝ) < p 0 ∧ |p 1| ≤ 1} := by
  intro s_u F₁
  have hF₁_cd : ContDiff ℝ ∞ F₁ := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hang : ContDiff ℝ ∞ (fun p : Euc 2 => (1 / 8 : ℝ) * lam (p 0) * s_u (p 1)) :=
      (contDiff_const.mul (hlam_cd.comp hp0)).mul (contDiff_const.mul hp1)
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add ((contDiff_const.mul (contDiff_const.add hp0)).mul (Real.contDiff_sin.comp hang))
    · exact contDiff_const.sub ((contDiff_const.mul (contDiff_const.add hp0)).mul (Real.contDiff_cos.comp hang))
  refine ⟨hF₁_cd, ?_, ?_⟩
  · intro p hp0
    set θ : ℝ := (1 / 8 : ℝ) * lam (p 0) * s_u (p 1)
    set dθ_ds : ℝ := (1 / 8 : ℝ) * deriv lam (p 0) * s_u (p 1)
    set dθ_dw : ℝ := -(s31cSgnVal sgn) * ((1 / 8 : ℝ) * lam (p 0))
    set a : ℝ := ε_t1 * Real.sin θ + ε_t1 * (1 + p 0) * Real.cos θ * dθ_ds
    set b : ℝ := ε_t1 * (1 + p 0) * Real.cos θ * dθ_dw
    set c : ℝ := -(ε_t0 * Real.cos θ) + ε_t0 * (1 + p 0) * Real.sin θ * dθ_ds
    set d : ℝ := ε_t0 * (1 + p 0) * Real.sin θ * dθ_dw
    have hdet : a * d - b * c ≠ 0 := by
      have hcs := Real.cos_sq_add_sin_sq θ
      have hEq : a * d - b * c = ε_t0 * ε_t1 * (1 + p 0) * dθ_dw := by
        dsimp only [a, b, c, d]
        linear_combination (ε_t0 * ε_t1 * (1 + p 0) * dθ_dw) * hcs
      rw [hEq]
      have hdθw_ne : dθ_dw ≠ 0 := by
        dsimp only [dθ_dw]
        exact mul_ne_zero (neg_ne_zero.mpr (s31cSgnVal_ne_zero sgn)) (mul_ne_zero (by norm_num) (hlam_pos (p 0)).ne')
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hεt0.ne' hεt1.ne') (by linarith)) hdθw_ne
    refine s31c_fderiv2_bij_of_det (hF₁_cd.differentiable (by simp) p) hdet ?_ ?_
    · intro v
      have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
      have h1d : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv (one_mul _)
      have hlam_at : HasDerivAt lam (deriv lam (p 0)) (p 0 + (0 : ℝ) * v 0) := by
        simpa using (hlam_cd.differentiable (by simp) (p 0)).hasDerivAt
      have hlam_d : HasDerivAt (fun t : ℝ => lam (p 0 + t * v 0)) (deriv lam (p 0) * v 0) 0 :=
        HasDerivAt.comp (h₂ := lam) 0 hlam_at h0d
      have hsu_d : HasDerivAt (fun t : ℝ => s_u (p 1 + t * v 1)) (-(s31cSgnVal sgn) * v 1) 0 :=
        h1d.const_mul (-(s31cSgnVal sgn))
      have hang_d : HasDerivAt (fun t : ℝ => (1 / 8 : ℝ) * lam (p 0 + t * v 0) * s_u (p 1 + t * v 1))
          (dθ_ds * v 0 + dθ_dw * v 1) 0 :=
        ((hlam_d.const_mul (1 / 8 : ℝ)).mul hsu_d).congr_deriv (by dsimp only [dθ_ds, dθ_dw, s_u]; simp; ring)
      have htot := (((h0d.const_add 1).const_mul ε_t1).mul hang_d.sin).const_add τ_star
      refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [F₁, s_u])).congr_deriv ?_
      dsimp only [a, b, θ, dθ_ds, dθ_dw, s_u]; simp; ring
    · intro v
      have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
      have h1d : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv (one_mul _)
      have hlam_at : HasDerivAt lam (deriv lam (p 0)) (p 0 + (0 : ℝ) * v 0) := by
        simpa using (hlam_cd.differentiable (by simp) (p 0)).hasDerivAt
      have hlam_d : HasDerivAt (fun t : ℝ => lam (p 0 + t * v 0)) (deriv lam (p 0) * v 0) 0 :=
        HasDerivAt.comp (h₂ := lam) 0 hlam_at h0d
      have hsu_d : HasDerivAt (fun t : ℝ => s_u (p 1 + t * v 1)) (-(s31cSgnVal sgn) * v 1) 0 :=
        h1d.const_mul (-(s31cSgnVal sgn))
      have hang_d : HasDerivAt (fun t : ℝ => (1 / 8 : ℝ) * lam (p 0 + t * v 0) * s_u (p 1 + t * v 1))
          (dθ_ds * v 0 + dθ_dw * v 1) 0 :=
        ((hlam_d.const_mul (1 / 8 : ℝ)).mul hsu_d).congr_deriv (by dsimp only [dθ_ds, dθ_dw, s_u]; simp; ring)
      have htot := ((((h0d.const_add 1).const_mul ε_t0).mul hang_d.cos).neg).const_add (1 + ε_s)
      refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [F₁, s_u, sub_eq_add_neg])).congr_deriv ?_
      dsimp only [c, d, θ, dθ_ds, dθ_dw, s_u]; simp; ring
  · -- Global injectivity on `{-1/2 < p 0, |p 1| ≤ 1}`:
    intro p₁ hp₁ p₂ hp₂ hEq
    have h0 := congrArg (fun v : Euc 2 => v 0) hEq
    have h1 := congrArg (fun v : Euc 2 => v 1) hEq
    simp only [F₁, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hs_sin : (1 + p₁ 0) * Real.sin ((1 / 8 : ℝ) * lam (p₁ 0) * s_u (p₁ 1)) =
        (1 + p₂ 0) * Real.sin ((1 / 8 : ℝ) * lam (p₂ 0) * s_u (p₂ 1)) := by
      have : ε_t1 * ((1 + p₁ 0) * Real.sin ((1 / 8 : ℝ) * lam (p₁ 0) * s_u (p₁ 1))) =
          ε_t1 * ((1 + p₂ 0) * Real.sin ((1 / 8 : ℝ) * lam (p₂ 0) * s_u (p₂ 1))) := by linarith
      exact mul_left_cancel₀ hεt1.ne' this
    have hs_cos : (1 + p₁ 0) * Real.cos ((1 / 8 : ℝ) * lam (p₁ 0) * s_u (p₁ 1)) =
        (1 + p₂ 0) * Real.cos ((1 / 8 : ℝ) * lam (p₂ 0) * s_u (p₂ 1)) := by
      have : ε_t0 * ((1 + p₁ 0) * Real.cos ((1 / 8 : ℝ) * lam (p₁ 0) * s_u (p₁ 1))) =
          ε_t0 * ((1 + p₂ 0) * Real.cos ((1 / 8 : ℝ) * lam (p₂ 0) * s_u (p₂ 1))) := by linarith
      exact mul_left_cancel₀ hεt0.ne' this
    have hp0_eq : p₁ 0 = p₂ 0 := by
      have hsq1 : (1 + p₁ 0) ^ 2 = ((1 + p₁ 0) * Real.sin ((1 / 8 : ℝ) * lam (p₁ 0) * s_u (p₁ 1))) ^ 2 +
          ((1 + p₁ 0) * Real.cos ((1 / 8 : ℝ) * lam (p₁ 0) * s_u (p₁ 1))) ^ 2 := by
        linear_combination -(1 + p₁ 0) ^ 2 * Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * lam (p₁ 0) * s_u (p₁ 1))
      have hsq2 : (1 + p₂ 0) ^ 2 = ((1 + p₂ 0) * Real.sin ((1 / 8 : ℝ) * lam (p₂ 0) * s_u (p₂ 1))) ^ 2 +
          ((1 + p₂ 0) * Real.cos ((1 / 8 : ℝ) * lam (p₂ 0) * s_u (p₂ 1))) ^ 2 := by
        linear_combination -(1 + p₂ 0) ^ 2 * Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * lam (p₂ 0) * s_u (p₂ 1))
      rw [hs_sin, hs_cos] at hsq1
      have hsq_eq : (1 + p₁ 0) ^ 2 = (1 + p₂ 0) ^ 2 := hsq1.trans hsq2.symm
      nlinarith [hp₁.1, hp₂.1]
    rw [hp0_eq] at hs_sin
    have hsin_eq : Real.sin ((1 / 8 : ℝ) * lam (p₂ 0) * s_u (p₁ 1)) =
        Real.sin ((1 / 8 : ℝ) * lam (p₂ 0) * s_u (p₂ 1)) :=
      mul_left_cancel₀ (by linarith [hp₂.1] : 1 + p₂ 0 ≠ 0) hs_sin
    have hmem_Icc : ∀ u : ℝ, |u| ≤ 1 → (1 / 8 : ℝ) * lam (p₂ 0) * s_u u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun u hu => by
      have habs : |(1 / 8 : ℝ) * lam (p₂ 0) * s_u u| ≤ 1 / 8 := by
        dsimp only [s_u]
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
          abs_of_pos (hlam_pos (p₂ 0)), s31cSgnVal_abs, one_mul]
        nlinarith [hlam_le (p₂ 0), abs_nonneg u]
      exact ⟨by linarith [(abs_le.mp habs).1, Real.pi_gt_three], by linarith [(abs_le.mp habs).2, Real.pi_gt_three]⟩
    have hang_eq : (1 / 8 : ℝ) * lam (p₂ 0) * s_u (p₁ 1) = (1 / 8 : ℝ) * lam (p₂ 0) * s_u (p₂ 1) :=
      Real.injOn_sin (hmem_Icc _ hp₁.2) (hmem_Icc _ hp₂.2) hsin_eq
    have hp1_eq : p₁ 1 = p₂ 1 := by
      have hsu_eq := mul_left_cancel₀ (mul_ne_zero (by norm_num) (hlam_pos (p₂ 0)).ne') hang_eq
      exact mul_left_cancel₀ (neg_ne_zero.mpr (s31cSgnVal_ne_zero sgn)) hsu_eq
    ext i; fin_cases i; exact hp0_eq; exact hp1_eq

/-- Band 2 (Polar-to-affine linearization) 2D `fderiv` bijectivity & global injectivity! -/
private lemma s31c_band2_lin_props {τ_star ε_s ε_t0 ε_t1 δ_sh M_μ1 : ℝ}
    (hεt0 : 0 < ε_t0) (hεt1 : 0 < ε_t1) (hδsh0 : 0 < δ_sh) (hM1 : 1 ≤ M_μ1)
    (hδsh_bd : δ_sh ≤ 1 / (16 * M_μ1))
    (sgn : Bool) {μ₁ : ℝ → ℝ} (hμ₁_cd : ContDiff ℝ ∞ μ₁)
    (hμ₁_bd : ∀ s, 0 ≤ μ₁ s ∧ μ₁ s ≤ 1) (hμ₁_d : ∀ s, |deriv μ₁ s| ≤ M_μ1) :
    let s_u : ℝ → ℝ := fun w₁ => -(s31cSgnVal sgn) * w₁
    let F₂ : Euc 2 → Euc 2 := fun p =>
      let θ := (1 / 8 : ℝ) * δ_sh * s_u (p 1)
      WithLp.toLp 2 ![τ_star + ε_t1 * (1 + p 0) * (θ + μ₁ (p 0) * (Real.sin θ - θ)),
                      1 + ε_s - ε_t0 * (1 + p 0) + μ₁ (p 0) * ε_t0 * (1 + p 0) * (1 - Real.cos θ)]
    ContDiff ℝ ∞ F₂ ∧
    (∀ p : Euc 2, 0 ≤ p 0 → p 0 ≤ 1 / 2 → |p 1| ≤ 3 / 2 → Function.Bijective (fderiv ℝ F₂ p)) ∧
    Set.InjOn F₂ {p : Euc 2 | 0 ≤ p 0 ∧ p 0 ≤ 1 / 2 ∧ |p 1| ≤ 1} := by
  intro s_u F₂
  have hδsh_16 : δ_sh ≤ 1 / 16 := hδsh_bd.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hδsh_M : δ_sh * M_μ1 ≤ 1 / 16 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * M_μ1)).mp hδsh_bd |> fun h => by linarith
  have hF₂_cd : ContDiff ℝ ∞ F₂ := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hθ : ContDiff ℝ ∞ (fun p : Euc 2 => (1 / 8 : ℝ) * δ_sh * s_u (p 1)) :=
      contDiff_const.mul (contDiff_const.mul hp1)
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add ((contDiff_const.mul (contDiff_const.add hp0)).mul
        (hθ.add ((hμ₁_cd.comp hp0).mul ((Real.contDiff_sin.comp hθ).sub hθ))))
    · exact (contDiff_const.sub (contDiff_const.mul (contDiff_const.add hp0))).add
        ((((hμ₁_cd.comp hp0).mul contDiff_const).mul (contDiff_const.add hp0)).mul
          (contDiff_const.sub (Real.contDiff_cos.comp hθ)))
  -- Elementary trig inequalities for `|θ| ≤ (3/16) * δ_sh ≤ 1/64`:
  have h1sub_cos : ∀ x : ℝ, 0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x ^ 2 / 2 := fun x => by
    constructor
    · linarith [Real.cos_le_one x]
    · have := Real.one_sub_sq_div_two_le_cos (x := x); linarith
  have hsin_sub : ∀ x : ℝ, |x| ≤ 1 → |Real.sin x - x| ≤ |x| ^ 2 := fun x hx => by
    -- By MVT on `g(t) = sin t - t`, `|g'(t)| = |cos t - 1| ≤ t^2 / 2 ≤ |x|`:
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => Real.sin t - t)
      (s := Set.Icc (-|x|) |x|) (C := |x|)
      (fun t _ => ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).differentiableAt)
      (fun t ht => by
        rw [((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).deriv, Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (h1sub_cos t).1]
        have ht_le : |t| ≤ |x| := abs_le.mpr ht
        have ht2 : t ^ 2 ≤ |x| ^ 2 := by nlinarith [sq_abs t, abs_nonneg t, abs_nonneg x]
        nlinarith [(h1sub_cos t).2, abs_nonneg x])
      (convex_Icc _ _) (⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩) ⟨neg_abs_le x, le_abs_self x⟩
    simpa [Real.sin_zero, Real.norm_eq_abs, sq] using hlip
  -- Partial derivative formulas & bounds on `0 ≤ s ≤ 1/2, |w₁| ≤ 3/2`:
  have h_part : ∀ (s w₁ : ℝ), 0 ≤ s → s ≤ 1 / 2 → |w₁| ≤ 3 / 2 →
      let θ := (1 / 8 : ℝ) * δ_sh * s_u w₁
      let a := ε_t1 * (θ + μ₁ s * (Real.sin θ - θ)) + ε_t1 * (1 + s) * deriv μ₁ s * (Real.sin θ - θ)
      let b := -(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh * ε_t1 * (1 + s) * (1 + μ₁ s * (Real.cos θ - 1))
      let c := -ε_t0 + (deriv μ₁ s * (1 + s) + μ₁ s) * ε_t0 * (1 - Real.cos θ)
      let d := -(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh * μ₁ s * ε_t0 * (1 + s) * Real.sin θ
      |a| ≤ ε_t1 * δ_sh ∧ (1 / 16 : ℝ) * ε_t1 * δ_sh ≤ |b| ∧
      c ≤ -(3 / 4 : ℝ) * ε_t0 ∧ |d| ≤ ε_t0 * δ_sh ^ 2 := fun s w₁ hs0 hs1 hw => by
    intro θ a b c d
    have hθ_abs : |θ| ≤ (3 / 16 : ℝ) * δ_sh := by
      dsimp only [θ, s_u]; rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
        abs_of_pos hδsh0, s31cSgnVal_abs, one_mul]; linarith
    have hθ_1 : |θ| ≤ 1 := by linarith
    have hθ2 : θ ^ 2 ≤ δ_sh ^ 2 := by
      have : |θ| ^ 2 ≤ ((3 / 16 : ℝ) * δ_sh) ^ 2 := by nlinarith [abs_nonneg θ]
      rw [sq_abs] at this; nlinarith
    have h1mc : 0 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ δ_sh ^ 2 / 2 :=
      ⟨(h1sub_cos θ).1, (h1sub_cos θ).2.trans (by linarith)⟩
    have hst : |Real.sin θ - θ| ≤ δ_sh ^ 2 := (hsin_sub θ hθ_1).trans (by rw [sq_abs]; exact hθ2)
    have ha_le : |a| ≤ ε_t1 * δ_sh := by
      dsimp only [a]
      have h1 : |θ + μ₁ s * (Real.sin θ - θ)| ≤ |θ| + |μ₁ s| * |Real.sin θ - θ| :=
        (abs_add_le _ _).trans (by rw [abs_mul])
      have h2 : |μ₁ s| ≤ 1 := abs_le.mpr ⟨by linarith [(hμ₁_bd s).1], (hμ₁_bd s).2⟩
      have h3 : |θ + μ₁ s * (Real.sin θ - θ)| ≤ (3 / 16 : ℝ) * δ_sh + δ_sh ^ 2 := by
        nlinarith [h1, h2, hθ_abs, hst, abs_nonneg (Real.sin θ - θ)]
      have h4 : |deriv μ₁ s * (Real.sin θ - θ)| ≤ M_μ1 * δ_sh ^ 2 := by
        rw [abs_mul]; exact mul_le_mul (hμ₁_d s) hst (abs_nonneg _) (by linarith)
      have h5 : |a| ≤ ε_t1 * |θ + μ₁ s * (Real.sin θ - θ)| + ε_t1 * (1 + s) * |deriv μ₁ s * (Real.sin θ - θ)| := by
        dsimp only [a]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hεt1, show ε_t1 * (1 + s) * deriv μ₁ s * (Real.sin θ - θ) =
          (ε_t1 * (1 + s)) * (deriv μ₁ s * (Real.sin θ - θ)) by ring, abs_mul, abs_of_pos (by nlinarith)]
      have h6 : M_μ1 * δ_sh ^ 2 ≤ (1 / 16 : ℝ) * δ_sh := by nlinarith [hδsh_M, hδsh0]
      nlinarith [h3, h4, h5, h6, hεt1, hδsh0, hδsh_16]
    have hb_ge : (1 / 16 : ℝ) * ε_t1 * δ_sh ≤ |b| := by
      dsimp only [b]
      have hfac : 1 / 2 ≤ 1 + μ₁ s * (Real.cos θ - 1) := by
        have : μ₁ s * (1 - Real.cos θ) ≤ δ_sh ^ 2 / 2 := by nlinarith [(hμ₁_bd s).1, (hμ₁_bd s).2, h1mc.1, h1mc.2]
        nlinarith [hδsh0, hδsh_16]
      have hb_abs : |b| = (1 / 8 : ℝ) * δ_sh * ε_t1 * (1 + s) * (1 + μ₁ s * (Real.cos θ - 1)) := by
        dsimp only [b]
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, s31cSgnVal_abs, one_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hδsh0, abs_of_pos hεt1,
          abs_of_pos (by linarith), abs_of_pos (by linarith)]
      rw [hb_abs]; nlinarith [hεt1, hδsh0]
    have hc_le : c ≤ -(3 / 4 : ℝ) * ε_t0 := by
      dsimp only [c]
      have hcoef : deriv μ₁ s * (1 + s) + μ₁ s ≤ 2 * M_μ1 + 1 := by
        have := (abs_le.mp (hμ₁_d s)).2
        nlinarith [(hμ₁_bd s).2]
      have hprod : (deriv μ₁ s * (1 + s) + μ₁ s) * (1 - Real.cos θ) ≤ (2 * M_μ1 + 1) * (δ_sh ^ 2 / 2) := by
        nlinarith [h1mc.1, h1mc.2, hcoef]
      have hsmall : (2 * M_μ1 + 1) * (δ_sh ^ 2 / 2) ≤ 1 / 4 := by nlinarith [hδsh_M, hδsh0, hδsh_16, hM1]
      nlinarith [hprod, hsmall, hεt0]
    have hd_le : |d| ≤ ε_t0 * δ_sh ^ 2 := by
      dsimp only [d]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, s31cSgnVal_abs, one_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hδsh0, abs_of_nonneg (hμ₁_bd s).1,
        abs_of_pos hεt0, abs_of_pos (by linarith)]
      have hsin_le : |Real.sin θ| ≤ (3 / 16 : ℝ) * δ_sh := Real.abs_sin_le_abs.trans hθ_abs
      nlinarith [(hμ₁_bd s).1, (hμ₁_bd s).2, hsin_le, abs_nonneg (Real.sin θ), hεt0, hδsh0]
    exact ⟨ha_le, hb_ge, hc_le, hd_le⟩
  refine ⟨hF₂_cd, ?_, ?_⟩
  · intro p hp0 hp1 hpw
    set θ := (1 / 8 : ℝ) * δ_sh * s_u (p 1)
    set a := ε_t1 * (θ + μ₁ (p 0) * (Real.sin θ - θ)) + ε_t1 * (1 + p 0) * deriv μ₁ (p 0) * (Real.sin θ - θ)
    set b := -(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh * ε_t1 * (1 + p 0) * (1 + μ₁ (p 0) * (Real.cos θ - 1))
    set c := -ε_t0 + (deriv μ₁ (p 0) * (1 + p 0) + μ₁ (p 0)) * ε_t0 * (1 - Real.cos θ)
    set d := -(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh * μ₁ (p 0) * ε_t0 * (1 + p 0) * Real.sin θ
    obtain ⟨ha_le, hb_ge, hc_le, hd_le⟩ := h_part (p 0) (p 1) hp0 hp1 hpw
    have hdet : a * d - b * c ≠ 0 := by
      have h1 : |a * d| ≤ ε_t0 * ε_t1 * δ_sh ^ 3 := by
        rw [abs_mul]
        calc |a| * |d| ≤ (ε_t1 * δ_sh) * (ε_t0 * δ_sh ^ 2) := mul_le_mul ha_le hd_le (abs_nonneg _) (by positivity)
          _ = ε_t0 * ε_t1 * δ_sh ^ 3 := by ring
      have h2 : (3 / 64 : ℝ) * ε_t0 * ε_t1 * δ_sh ≤ |b * c| := by
        rw [abs_mul]
        have hc_abs : (3 / 4 : ℝ) * ε_t0 ≤ |c| := by rw [abs_of_neg (by linarith)]; linarith
        calc (3 / 64 : ℝ) * ε_t0 * ε_t1 * δ_sh = ((1 / 16 : ℝ) * ε_t1 * δ_sh) * ((3 / 4 : ℝ) * ε_t0) := by ring
          _ ≤ |b| * |c| := mul_le_mul hb_ge hc_abs (by positivity) (abs_nonneg _)
      have hlt : |a * d| < |b * c| := by
        have : δ_sh ^ 2 ≤ 1 / 256 := by nlinarith [hδsh0, hδsh_16]
        have : ε_t0 * ε_t1 * δ_sh ^ 3 < (3 / 64 : ℝ) * ε_t0 * ε_t1 * δ_sh := by nlinarith [hεt0, hεt1, hδsh0]
        linarith
      intro hzero; have : |a * d| = |b * c| := by rw [sub_eq_zero.mp hzero]
      linarith
    refine s31c_fderiv2_bij_of_det (hF₂_cd.differentiable (by simp) p) hdet ?_ ?_
    · intro v
      have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
      have h1d : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv (one_mul _)
      have hμ_at : HasDerivAt μ₁ (deriv μ₁ (p 0)) (p 0 + (0 : ℝ) * v 0) := by
        simpa using (hμ₁_cd.differentiable (by simp) (p 0)).hasDerivAt
      have hμ_d : HasDerivAt (fun t : ℝ => μ₁ (p 0 + t * v 0)) (deriv μ₁ (p 0) * v 0) 0 :=
        HasDerivAt.comp (h₂ := μ₁) 0 hμ_at h0d
      have hθ_d : HasDerivAt (fun t : ℝ => (1 / 8 : ℝ) * δ_sh * s_u (p 1 + t * v 1))
          (-(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh * v 1) 0 :=
        ((h1d.const_mul (-(s31cSgnVal sgn))).const_mul ((1 / 8 : ℝ) * δ_sh)).congr_deriv (by ring)
      have htot := (((h0d.const_add 1).const_mul ε_t1).mul (hθ_d.add (hμ_d.mul (hθ_d.sin.sub hθ_d)))).const_add τ_star
      refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [F₂, s_u])).congr_deriv ?_
      dsimp only [a, b, θ, s_u]; simp; ring
    · intro v
      have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
      have h1d : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv (one_mul _)
      have hμ_at : HasDerivAt μ₁ (deriv μ₁ (p 0)) (p 0 + (0 : ℝ) * v 0) := by
        simpa using (hμ₁_cd.differentiable (by simp) (p 0)).hasDerivAt
      have hμ_d : HasDerivAt (fun t : ℝ => μ₁ (p 0 + t * v 0)) (deriv μ₁ (p 0) * v 0) 0 :=
        HasDerivAt.comp (h₂ := μ₁) 0 hμ_at h0d
      have hθ_d : HasDerivAt (fun t : ℝ => (1 / 8 : ℝ) * δ_sh * s_u (p 1 + t * v 1))
          (-(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh * v 1) 0 :=
        ((h1d.const_mul (-(s31cSgnVal sgn))).const_mul ((1 / 8 : ℝ) * δ_sh)).congr_deriv (by ring)
      have h1_d := (((h0d.const_add 1).const_mul ε_t0).neg).const_add (1 + ε_s)
      have h2_d := ((hμ_d.mul_const ε_t0).mul (h0d.const_add 1)).mul (hθ_d.cos.neg.const_add 1)
      have htot := h1_d.add h2_d
      refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [F₂, s_u, sub_eq_add_neg])).congr_deriv ?_
      dsimp only [c, d, θ, s_u]; simp; ring
  · -- Global injectivity on `{0 ≤ p 0 ≤ 1/2, |p 1| ≤ 1}` via 1D MVT in `s` and `w₁`!
    intro p₁ hp₁ p₂ hp₂ hEq
    have h0 := congrArg (fun v : Euc 2 => v 0) hEq
    have h1 := congrArg (fun v : Euc 2 => v 1) hEq
    simp only [F₂, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    -- Bound `|p₁ 0 - p₂ 0| ≤ 2 * δ_sh ^ 2 * |p₁ 1 - p₂ 1|` from `r`:
    have hr_lip_w : |(F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 1 - (F₂ (WithLp.toLp 2 ![p₂ 0, p₂ 1])) 1| ≤
        (ε_t0 * δ_sh ^ 2) * |p₁ 1 - p₂ 1| := by
      let g : ℝ → ℝ := fun w => (F₂ (WithLp.toLp 2 ![p₂ 0, w])) 1
      have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Set.Icc (-1 : ℝ) 1) (C := ε_t0 * δ_sh ^ 2)
        (fun w _ => by
          have hd : HasDerivAt g (-(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh * μ₁ (p₂ 0) * ε_t0 * (1 + p₂ 0) *
              Real.sin ((1 / 8 : ℝ) * δ_sh * s_u w)) w := by
            have hθ : HasDerivAt (fun x : ℝ => (1 / 8 : ℝ) * δ_sh * s_u x) (-(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh) w :=
              (((hasDerivAt_id w).const_mul (-(s31cSgnVal sgn))).const_mul ((1 / 8 : ℝ) * δ_sh)).congr_deriv (by ring)
            have h := ((hθ.cos.neg.const_add 1).const_mul (μ₁ (p₂ 0) * ε_t0 * (1 + p₂ 0))).const_add
              (1 + ε_s - ε_t0 * (1 + p₂ 0))
            exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [g, F₂, sub_eq_add_neg])).congr_deriv (by ring)
          exact hd.differentiableAt)
        (fun w hw => by
          have hθ : HasDerivAt (fun x : ℝ => (1 / 8 : ℝ) * δ_sh * s_u x) (-(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh) w :=
            (((hasDerivAt_id w).const_mul (-(s31cSgnVal sgn))).const_mul ((1 / 8 : ℝ) * δ_sh)).congr_deriv (by ring)
          have hd : HasDerivAt g (-(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh * μ₁ (p₂ 0) * ε_t0 * (1 + p₂ 0) *
              Real.sin ((1 / 8 : ℝ) * δ_sh * s_u w)) w := by
            have h := ((hθ.cos.neg.const_add 1).const_mul (μ₁ (p₂ 0) * ε_t0 * (1 + p₂ 0))).const_add
              (1 + ε_s - ε_t0 * (1 + p₂ 0))
            exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [g, F₂, sub_eq_add_neg])).congr_deriv (by ring)
          rw [hd.deriv, Real.norm_eq_abs]
          exact (h_part (p₂ 0) w hp₂.1 hp₂.2.1 (by linarith [abs_le.mpr hw])).2.2.2)
        (convex_Icc _ _) (abs_le.mp hp₂.2.2) (abs_le.mp hp₁.2.2)
      simpa [g, Real.norm_eq_abs] using hlip
    have hr_mono_s : (3 / 4 : ℝ) * ε_t0 * |p₁ 0 - p₂ 0| ≤
        |(F₂ (WithLp.toLp 2 ![p₁ 0, p₁ 1])) 1 - (F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 1| := by
      let g : ℝ → ℝ := fun s => (F₂ (WithLp.toLp 2 ![s, p₁ 1])) 1 + (3 / 4 : ℝ) * ε_t0 * s
      have hg_anti : AntitoneOn g (Set.Icc 0 (1 / 2)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (hF₂_cd.continuous.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
              (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const)))).continuousOn.add
            (continuous_const.mul continuous_id).continuousOn
        · intro s hs
          have hμ := (hμ₁_cd.differentiable (by simp) s).hasDerivAt
          have hd : HasDerivAt g (-ε_t0 + (deriv μ₁ s * (1 + s) + μ₁ s) * ε_t0 *
              (1 - Real.cos ((1 / 8 : ℝ) * δ_sh * s_u (p₁ 1))) + (3 / 4 : ℝ) * ε_t0) s := by
            have h1 := ((((hasDerivAt_id s).const_add 1).const_mul ε_t0).neg).const_add (1 + ε_s)
            have h2 := ((hμ.mul_const ε_t0).mul ((hasDerivAt_id s).const_add 1)).mul_const
              (1 - Real.cos ((1 / 8 : ℝ) * δ_sh * s_u (p₁ 1)))
            have h3 := (hasDerivAt_id s).const_mul ((3 / 4 : ℝ) * ε_t0)
            exact ((h1.add h2).add h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
              simp [g, F₂, sub_eq_add_neg]) |>.congr_deriv (by ring)
          exact hd.differentiableAt.differentiableWithinAt
        · intro s hs
          have hμ := (hμ₁_cd.differentiable (by simp) s).hasDerivAt
          have hd : HasDerivAt g (-ε_t0 + (deriv μ₁ s * (1 + s) + μ₁ s) * ε_t0 *
              (1 - Real.cos ((1 / 8 : ℝ) * δ_sh * s_u (p₁ 1))) + (3 / 4 : ℝ) * ε_t0) s := by
            have h1 := ((((hasDerivAt_id s).const_add 1).const_mul ε_t0).neg).const_add (1 + ε_s)
            have h2 := ((hμ.mul_const ε_t0).mul ((hasDerivAt_id s).const_add 1)).mul_const
              (1 - Real.cos ((1 / 8 : ℝ) * δ_sh * s_u (p₁ 1)))
            have h3 := (hasDerivAt_id s).const_mul ((3 / 4 : ℝ) * ε_t0)
            exact ((h1.add h2).add h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
              simp [g, F₂, sub_eq_add_neg]) |>.congr_deriv (by ring)
          rw [hd.deriv]
          have hmem : s ∈ Set.Icc 0 (1 / 2) := interior_subset hs
          linarith [(h_part s (p₁ 1) hmem.1 hmem.2 (by linarith [hp₁.2.2])).2.2.1]
      rcases le_total (p₁ 0) (p₂ 0) with hle | hge
      · have := hg_anti ⟨hp₁.1, hp₁.2.1⟩ ⟨hp₂.1, hp₂.2.1⟩ hle
        dsimp only [g] at this
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        have hpos : (3 / 4 : ℝ) * ε_t0 * (p₂ 0 - p₁ 0) ≤
            (F₂ (WithLp.toLp 2 ![p₁ 0, p₁ 1])) 1 - (F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 1 := by linarith
        linarith [le_abs_self ((F₂ (WithLp.toLp 2 ![p₁ 0, p₁ 1])) 1 - (F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 1)]
      · have := hg_anti ⟨hp₂.1, hp₂.2.1⟩ ⟨hp₁.1, hp₁.2.1⟩ hge
        dsimp only [g] at this
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        have hpos : (3 / 4 : ℝ) * ε_t0 * (p₁ 0 - p₂ 0) ≤
            (F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 1 - (F₂ (WithLp.toLp 2 ![p₁ 0, p₁ 1])) 1 := by linarith
        have := neg_le_abs ((F₂ (WithLp.toLp 2 ![p₁ 0, p₁ 1])) 1 - (F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 1)
        linarith
    have hds_le : |p₁ 0 - p₂ 0| ≤ 2 * δ_sh ^ 2 * |p₁ 1 - p₂ 1| := by
      have hEq_r : (F₂ (WithLp.toLp 2 ![p₁ 0, p₁ 1])) 1 = (F₂ (WithLp.toLp 2 ![p₂ 0, p₂ 1])) 1 := by
        simpa [F₂] using h1
      rw [hEq_r] at hr_mono_s
      rw [abs_sub_comm] at hr_mono_s
      nlinarith [hr_mono_s, hr_lip_w, hεt0]
    -- Bound `|p₁ 1 - p₂ 1| ≤ 16 * |p₁ 0 - p₂ 0|` from `α`:
    have hα_lip_s : |(F₂ (WithLp.toLp 2 ![p₁ 0, p₁ 1])) 0 - (F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 0| ≤
        (ε_t1 * δ_sh) * |p₁ 0 - p₂ 0| := by
      let g : ℝ → ℝ := fun s => (F₂ (WithLp.toLp 2 ![s, p₁ 1])) 0
      set θ₁ := (1 / 8 : ℝ) * δ_sh * s_u (p₁ 1)
      have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Set.Icc (0 : ℝ) (1 / 2)) (C := ε_t1 * δ_sh)
        (fun s _ => by
          have hμ := (hμ₁_cd.differentiable (by simp) s).hasDerivAt
          have hd : HasDerivAt g (ε_t1 * (θ₁ + μ₁ s * (Real.sin θ₁ - θ₁)) + ε_t1 * (1 + s) * deriv μ₁ s * (Real.sin θ₁ - θ₁)) s := by
            have h := ((((hasDerivAt_id s).const_add 1).const_mul ε_t1).mul ((hμ.mul_const (Real.sin θ₁ - θ₁)).const_add θ₁)).const_add τ_star
            exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [g, F₂, θ₁])).congr_deriv (by ring)
          exact hd.differentiableAt)
        (fun s hs => by
          have hμ := (hμ₁_cd.differentiable (by simp) s).hasDerivAt
          have hd : HasDerivAt g (ε_t1 * (θ₁ + μ₁ s * (Real.sin θ₁ - θ₁)) + ε_t1 * (1 + s) * deriv μ₁ s * (Real.sin θ₁ - θ₁)) s := by
            have h := ((((hasDerivAt_id s).const_add 1).const_mul ε_t1).mul ((hμ.mul_const (Real.sin θ₁ - θ₁)).const_add θ₁)).const_add τ_star
            exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [g, F₂, θ₁])).congr_deriv (by ring)
          rw [hd.deriv, Real.norm_eq_abs]
          exact (h_part s (p₁ 1) hs.1 hs.2 (by linarith [hp₁.2.2])).1)
        (convex_Icc _ _) ⟨hp₂.1, hp₂.2.1⟩ ⟨hp₁.1, hp₁.2.1⟩
      simpa [g, Real.norm_eq_abs] using hlip
    have hα_mono_w : (1 / 16 : ℝ) * ε_t1 * δ_sh * |p₁ 1 - p₂ 1| ≤
        |(F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 0 - (F₂ (WithLp.toLp 2 ![p₂ 0, p₂ 1])) 0| := by
      -- Notice `s_u w = -(s31cSgnVal sgn) * w`, so `-(s31cSgnVal sgn) * (F₂ (p₂ 0, w)) 0` has derivative `≥ (1/16) * ε_t1 * δ_sh`!
      let g : ℝ → ℝ := fun w => -(s31cSgnVal sgn) * (F₂ (WithLp.toLp 2 ![p₂ 0, w])) 0 - (1 / 16 : ℝ) * ε_t1 * δ_sh * w
      have hg_mono : MonotoneOn g (Set.Icc (-1 : ℝ) 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · exact (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            (hF₂_cd.continuous.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
              (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_id))))).continuousOn.sub
            (continuous_const.mul continuous_id).continuousOn
        · intro w _
          have hθ : HasDerivAt (fun x : ℝ => (1 / 8 : ℝ) * δ_sh * s_u x) (-(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh) w :=
            (((hasDerivAt_id w).const_mul (-(s31cSgnVal sgn))).const_mul ((1 / 8 : ℝ) * δ_sh)).congr_deriv (by ring)
          have hF0 := ((hθ.add ((hθ.sin.sub hθ).const_mul (μ₁ (p₂ 0)))).const_mul (ε_t1 * (1 + p₂ 0))).const_add τ_star
          have hd := (hF0.const_mul (-(s31cSgnVal sgn))).sub ((hasDerivAt_id w).const_mul ((1 / 16 : ℝ) * ε_t1 * δ_sh))
          exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [g, F₂])).differentiableAt.differentiableWithinAt
        · intro w hw
          have hθ : HasDerivAt (fun x : ℝ => (1 / 8 : ℝ) * δ_sh * s_u x) (-(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh) w :=
            (((hasDerivAt_id w).const_mul (-(s31cSgnVal sgn))).const_mul ((1 / 8 : ℝ) * δ_sh)).congr_deriv (by ring)
          have hF0 := ((hθ.add ((hθ.sin.sub hθ).const_mul (μ₁ (p₂ 0)))).const_mul (ε_t1 * (1 + p₂ 0))).const_add τ_star
          have hd := (hF0.const_mul (-(s31cSgnVal sgn))).sub ((hasDerivAt_id w).const_mul ((1 / 16 : ℝ) * ε_t1 * δ_sh))
          have hd' := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [g, F₂])
          rw [hd'.deriv]
          have hmem : w ∈ Set.Icc (-1 : ℝ) 1 := interior_subset hw
          have hb_ge := (h_part (p₂ 0) w hp₂.1 hp₂.2.1 (by linarith [abs_le.mpr hmem])).2.1
          have hsq := s31cSgnVal_sq sgn
          have hfac_pos : 0 < 1 + μ₁ (p₂ 0) * (Real.cos ((1 / 8 : ℝ) * δ_sh * s_u w) - 1) := by
            have hθa : |(1 / 8 : ℝ) * δ_sh * s_u w| ≤ 1 := by
              dsimp only [s_u]; rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
                abs_of_pos hδsh0, s31cSgnVal_abs, one_mul]; nlinarith [abs_le.mpr hmem, hδsh_16]
            have h1mc := (h1sub_cos ((1 / 8 : ℝ) * δ_sh * s_u w)).2
            have hsqt : ((1 / 8 : ℝ) * δ_sh * s_u w) ^ 2 ≤ 1 / 2 := by nlinarith [sq_abs ((1 / 8 : ℝ) * δ_sh * s_u w), abs_nonneg ((1 / 8 : ℝ) * δ_sh * s_u w)]
            nlinarith [(hμ₁_bd (p₂ 0)).1, (hμ₁_bd (p₂ 0)).2, (h1sub_cos ((1 / 8 : ℝ) * δ_sh * s_u w)).1]
          have hb_eq : |-(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh * ε_t1 * (1 + p₂ 0) *
              (1 + μ₁ (p₂ 0) * (Real.cos ((1 / 8 : ℝ) * δ_sh * s_u w) - 1))| =
              (1 / 8 : ℝ) * δ_sh * ε_t1 * (1 + p₂ 0) * (1 + μ₁ (p₂ 0) * (Real.cos ((1 / 8 : ℝ) * δ_sh * s_u w) - 1)) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, s31cSgnVal_abs, one_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hδsh0, abs_of_pos hεt1,
              abs_of_pos (by linarith [hp₂.1]), abs_of_pos hfac_pos]
          rw [hb_eq] at hb_ge
          have hderiv_eq : -(s31cSgnVal sgn) * (ε_t1 * (1 + p₂ 0) * (-(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh +
              μ₁ (p₂ 0) * (Real.cos ((1 / 8 : ℝ) * δ_sh * s_u w) * (-(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh) -
              -(s31cSgnVal sgn) * (1 / 8 : ℝ) * δ_sh))) =
              (1 / 8 : ℝ) * δ_sh * ε_t1 * (1 + p₂ 0) * (1 + μ₁ (p₂ 0) * (Real.cos ((1 / 8 : ℝ) * δ_sh * s_u w) - 1)) := by
            linear_combination ((1 / 8 : ℝ) * δ_sh * ε_t1 * (1 + p₂ 0) *
              (1 + μ₁ (p₂ 0) * (Real.cos ((1 / 8 : ℝ) * δ_sh * s_u w) - 1))) * hsq
          simp only [mul_one, add_zero] at *; linarith
      have habs_sgn : |-(s31cSgnVal sgn) * ((F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 0 - (F₂ (WithLp.toLp 2 ![p₂ 0, p₂ 1])) 0)| =
          |(F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 0 - (F₂ (WithLp.toLp 2 ![p₂ 0, p₂ 1])) 0| := by
        rw [abs_mul, abs_neg, s31cSgnVal_abs, one_mul]
      rw [← habs_sgn]
      rcases le_total (p₁ 1) (p₂ 1) with hle | hge
      · have := hg_mono (abs_le.mp hp₁.2.2) (abs_le.mp hp₂.2.2) hle
        dsimp only [g] at this
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        have hpos : (1 / 16 : ℝ) * ε_t1 * δ_sh * (p₂ 1 - p₁ 1) ≤
            -(s31cSgnVal sgn) * (F₂ (WithLp.toLp 2 ![p₂ 0, p₂ 1])) 0 - -(s31cSgnVal sgn) * (F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 0 := by linarith
        have := neg_le_abs (-(s31cSgnVal sgn) * ((F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 0 - (F₂ (WithLp.toLp 2 ![p₂ 0, p₂ 1])) 0))
        linarith
      · have := hg_mono (abs_le.mp hp₂.2.2) (abs_le.mp hp₁.2.2) hge
        dsimp only [g] at this
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        have hpos : (1 / 16 : ℝ) * ε_t1 * δ_sh * (p₁ 1 - p₂ 1) ≤
            -(s31cSgnVal sgn) * (F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 0 - -(s31cSgnVal sgn) * (F₂ (WithLp.toLp 2 ![p₂ 0, p₂ 1])) 0 := by linarith
        have := le_abs_self (-(s31cSgnVal sgn) * ((F₂ (WithLp.toLp 2 ![p₂ 0, p₁ 1])) 0 - (F₂ (WithLp.toLp 2 ![p₂ 0, p₂ 1])) 0))
        linarith
    have hdw_le : |p₁ 1 - p₂ 1| ≤ 16 * |p₁ 0 - p₂ 0| := by
      have hEq_α : (F₂ (WithLp.toLp 2 ![p₁ 0, p₁ 1])) 0 = (F₂ (WithLp.toLp 2 ![p₂ 0, p₂ 1])) 0 := by
        simpa [F₂] using h0
      rw [hEq_α, abs_sub_comm] at hα_lip_s
      nlinarith [hα_mono_w, hα_lip_s, hεt1, hδsh0]
    have hdw0 : |p₁ 1 - p₂ 1| = 0 := by
      have : 32 * δ_sh ^ 2 ≤ 1 / 8 := by nlinarith [hδsh0, hδsh_16]
      nlinarith [hds_le, hdw_le, abs_nonneg (p₁ 1 - p₂ 1)]
    have hds0 : |p₁ 0 - p₂ 0| = 0 := by nlinarith [hds_le, hdw0, abs_nonneg (p₁ 0 - p₂ 0)]
    ext i; fin_cases i
    · linarith [abs_eq_zero.mp hds0]
    · linarith [abs_eq_zero.mp hdw0]

end Block3DHelpers

/-! ## Section 5: Headline Stage-1 Torus Meridian-Tube Construction (`s31c_exists_stage1_torus_merTube4D`) -/

section Stage1TorusTube

set_option maxHeartbeats 1600000 in
/-- **Stage-1 Torus Meridian Tube (`s31c_exists_stage1_torus_merTube4D`)**:
Constructs the entire Stage-1 torus half (`5/4 - η_ov ≤ ‖u‖ ≤ 3/2`) of the embedded 4D framed
meridian annulus `Φ : Euc4 → Euc4`, exiting `s2bShellPinched ... (torusBasisBMap q)` at `‖u‖ = 3/2`,
traveling through `s31cShellExitOpenSet ∪ W_path`, pushing past `s31cMerTubeSeamAlpha` at
`r = 1 + ε_seam`, turning smoothly to `+r` via `s31c_quarter_turn_2d`, and terminating in an exact
flat vertical `+r` tail across `{5/4 - η_ov ≤ ‖u‖ ≤ 5/4 + η_ov, ‖w‖ ≤ 1}`! -/
theorem s31c_exists_stage1_torus_merTube4D
    (isB : Bool) {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (hτ_pos : 0 < τ_star) (sgn : Bool)
    {δ_exit r_gap r_cross r_seam : ℝ}
    (hRadii : 0 < δ_exit ∧ δ_exit ≤ 1 / 16 ∧
      1 < r_seam ∧ r_seam ≤ r_cross ∧ r_cross ≤ r_gap ∧
      r_gap < 1 + ε_s - ε_t0 ∧ 1 + ε_s - (1 + δ_exit) * ε_t0 < r_gap)
    {W_path : Set Euc4} (hW_open : IsOpen W_path)
    (hPath_sub : s31cMerTubeModelPath isB τ_star φ_star r_gap r_cross r_seam ⊆ W_path)
    (hDrop_sub : s31cMerTubeSeamDropSet isB r_seam ⊆ W_path)
    {ε_seam L_push δ_w_max : ℝ}
    (hεs_pos : 0 < ε_seam) (hεs_hi : 1 + 4 * ε_seam < r_seam) (hεs_16 : ε_seam ≤ 1 / 16)
    (hLp_pos : 0 < L_push) (hLp_ang : L_push ≤ s31cMerTubeSeamAngle / 4) (hLp_eps : L_push ≤ ε_seam / 2)
    (hδwmax_pos : 0 < δ_w_max) :
    ∃ (α_exit r_end c_tail δ_w η_ov : ℝ) (U_4 : Set Euc4) (Φ : Euc4 → Euc4),
      s31cMerTubeSeamAlpha + (3 / 4 : ℝ) * L_push ≤ α_exit ∧
      α_exit ≤ s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push ∧
      1 + (3 / 2 : ℝ) * ε_seam ≤ r_end ∧ r_end ≤ 1 + 2 * ε_seam ∧
      0 < c_tail ∧ 0 < δ_w ∧ δ_w ≤ min δ_w_max (min (L_push / 16) (ε_seam / 8)) ∧
      0 < η_ov ∧ η_ov ≤ 1 / 64 ∧ c_tail * η_ov ≤ ε_seam / 4 ∧
      IsOpen U_4 ∧
      {z : Euc4 | 5 / 4 - η_ov ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_4 ∧
      ContDiffOn ℝ ∞ Φ U_4 ∧
      (∀ z ∈ U_4, Function.Bijective (fderiv ℝ Φ z)) ∧
      Set.InjOn Φ {z : Euc4 | 5 / 4 - η_ov ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∧
      -- Exact outer boundary match at `‖u‖ = 3/2`:
      (∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusBasisBMap q)) ∧
      -- Exact flat vertical `+r` tail across `{5/4 - η_ov ≤ ‖u‖ ≤ 5/4 + η_ov, ‖w‖ ≤ 1}`:
      (∀ z : Euc4, 5 / 4 - η_ov ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 + η_ov →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        let u := (euc4ToEuc2Prod z).1
        let w := (euc4ToEuc2Prod z).2
        Φ z = s31cMerTubeChart4D isB (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_exit + s31cSgnVal sgn * δ_w * w 1, δ_w * w 0],
           (r_end - c_tail * (‖u‖ - 5 / 4)) • (‖u‖⁻¹ • u)))) ∧
      -- Global range containment for `{5/4 - η_ov ≤ ‖u‖ < 3/2, ‖w‖ ≤ 1}`:
      (∀ z : Euc4, 5 / 4 - η_ov ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        Φ z ∈ s31cShellExitOpenSet isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn δ_exit ∪ W_path ∪
          s31cMerTubeChart4D isB '' {q : Euc4 |
            s31cMerTubeSeamAlpha - L_push / 4 ≤ q 0 ∧ q 0 ≤ s31cMerTubeSeamAlpha + 2 * L_push ∧
            |q 1| ≤ δ_w ∧ 1 + ε_seam / 2 ≤ ‖euc4SndCLM q‖ ∧ ‖euc4SndCLM q‖ ≤ 1 + (5 / 2 : ℝ) * ε_seam}) := by
  classical
  have hεt0 : 0 < ε_t0 := hp.hεt0_pos
  have hεt1 : 0 < ε_t1 := hp.hεt1_pos
  have hτ_le : τ_star ≤ 1 / 16 := (abs_le.mp hp.hτ_abs).2
  have hφ_abs : |φ_star| ≤ 1 / 16 := hp.hφ_abs
  have hsgn_sq : s31cSgnVal sgn ^ 2 = 1 := s31cSgnVal_sq sgn
  have hsgn_abs : |s31cSgnVal sgn| = 1 := s31cSgnVal_abs sgn
  have hsgn_ne : s31cSgnVal sgn ≠ 0 := s31cSgnVal_ne_zero sgn
  -- 1. Shell-exit timing parameters `t_gap, t_0, h, s_st0, r_start`:
  let t_gap : ℝ := (1 + ε_s - r_gap) / ε_t0 - 1
  have htgap_pos : 0 < t_gap := by
    dsimp only [t_gap]; rw [sub_pos, one_lt_div hεt0]; linarith [hRadii.2.2.2.2.2.1]
  have htgap_lt : t_gap < δ_exit := by
    dsimp only [t_gap]; rw [sub_lt_iff_lt_add, div_lt_iff₀ hεt0]; linarith [hRadii.2.2.2.2.2.2]
  have htgap_16 : t_gap < 1 / 16 := htgap_lt.trans_le hRadii.2.1
  let t_0 : ℝ := t_gap / 2
  let h : ℝ := t_gap / 2
  let s_st0 : ℝ := t_0 + (7 / 8 : ℝ) * h
  let r_c : ℝ → ℝ := fun s => 1 + ε_s - ε_t0 * (1 + s)
  let r_start : ℝ := r_c s_st0
  have hr_start_eq : r_start = r_gap + (h / 8) * ε_t0 := by
    dsimp only [r_start, r_c, s_st0, t_0, h, t_gap]; field_simp [hεt0.ne']; ring
  have hr_start_gt : r_gap < r_start := by rw [hr_start_eq]; nlinarith [htgap_pos, hεt0]
  have hr_gap_hi : r_gap < 1 + ε_s := by linarith [hRadii.2.2.2.2.2.1]
  have hr_start_hi : r_start < 17 / 16 := by
    have : r_start < 1 + ε_s := by dsimp only [r_start, r_c]; nlinarith [htgap_pos, hεt0]
    linarith [hp.hεs_le]
  -- 2. Open-box threshold `δ_box` for `s31cShellExitOpenSet` and tube radius `δ_path` for `W_path`:
  obtain ⟨δ_box, hδbox0, hBox_mem⟩ := s31c_mem_shellExitOpenSet_of_box isB hp sgn hRadii.2.1
    (t_lo := t_0 / 2) (t_hi := (t_gap + δ_exit) / 2) (by positivity) (by linarith) (by linarith)
  obtain ⟨δ_path, hδpath0, hδpath16, hPath_mem⟩ :=
    s31c_exists_path_tube_radius isB hεs_pos hW_open hPath_sub hDrop_sub
  -- 3. 4-case staircase legs `L : Fin n → ℝ`:
  obtain ⟨n, L, hn4, hneven, hLpos, hL0, hL1_ge, hLlast, hRv1, hAv_prev, hAv_n, hRv_prev, hRv_n, hLegs_core⟩ :=
    s31c_exists_staircase_legs (φ_star := φ_star) hτ_pos hτ_le hεs_pos hεs_hi hRadii.2.2.2.1 hRadii.2.2.2.2.1 hr_start_gt hLp_pos
  have hFin_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let L_min : ℝ := Finset.univ.inf' hFin_ne L
  have hLmin_pos : 0 < L_min := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hFin_ne L
    rw [hk]; exact hLpos k
  have hLmin_le : ∀ k : Fin n, L_min ≤ L k := fun k => Finset.inf'_le L (Finset.mem_univ k)
  let ρ : ℝ := min (L_min / 16) (min (δ_path / 4) (min (δ_box / 4) (min (3 / 512 : ℝ) (min (L_push / 16) ((h / 32) * ε_t0)))))
  have hρ0 : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))))
  have hρ_L : ∀ k : Fin n, 4 * ρ ≤ L k := fun k => by
    have : ρ ≤ L_min / 16 := min_le_left _ _
    linarith [hLmin_le k]
  have hρ_path : ρ ≤ δ_path / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_box : ρ ≤ δ_box / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_512 : ρ ≤ 3 / 512 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_push : ρ ≤ L_push / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_h : ρ ≤ (h / 32) * ε_t0 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  -- 4. Build smooth staircase `(α_s, r_s, χ)` starting at `(τ_star, r_start)`:
  let T : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, if h' : i < n then L ⟨i, h'⟩ else 0
  let A_v : ℕ → ℝ := fun k => τ_star + ∑ i ∈ Finset.range k, if h' : i < n then (if i % 2 = 1 then L ⟨i, h'⟩ else 0) else 0
  let R_v : ℕ → ℝ := fun k => r_start - ∑ i ∈ Finset.range k, if h' : i < n then (if i % 2 = 0 then L ⟨i, h'⟩ else 0) else 0
  obtain ⟨α_s, r_s, χ, hαs_cd, hrs_cd, hχ_cd, hχ_bd, hαs_d, hrs_d, hαs_sub_rs, hst_first, hst_last, hst_cont⟩ :=
    s31c_smooth_staircase_2d (by omega : 2 ≤ n) hρ0 L hρ_L τ_star r_start
  have hT1_eq : T 1 = r_start - r_gap := by simp [T, Finset.sum_range_succ, hL0]
  have hT2_ge : T 1 + (7 / 64 - τ_star) ≤ T 2 := by
    have : T 2 = T 1 + L ⟨1, by omega⟩ := by simp [T, Finset.sum_range_succ, dite_eq_left (by omega : 1 < n)]
    linarith [hL1_ge]
  have hT_succ_n : T n = T (n - 1) + L_push := by
    have hr : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
    dsimp only [T]; rw [hr, Finset.sum_range_succ, dite_eq_left (by omega : n - 1 < n), hLlast]
  have hT_mono : ∀ i j : ℕ, i ≤ j → T i ≤ T j := fun i j hij => by
    dsimp only [T]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun k _ _ => ?_
    split_ifs with hk
    · exact (hLpos ⟨k, hk⟩).le
    · exact le_rfl
  have hT2_le_prev : T 2 ≤ T (n - 1) := hT_mono 2 (n - 1) (by omega)
  have hodd_last : (n - 1) % 2 = 1 := by omega
  have hst_last' : ∀ t, T (n - 1) + ρ ≤ t → α_s t = s31cMerTubeSeamAlpha + (t - T (n - 1)) ∧ r_s t = 1 + ε_seam := fun t ht => by
    have h := hst_last t ht
    simp only [hodd_last, ↓reduceIte] at h
    rw [hAv_prev, hRv_n] at h; exact h
  -- 5. Build smooth quarter-circle turn at `(α_q0, r_q0, t_q0)` with `L_q := min (ε_seam / 2) (L_push / 2)`:
  let α_q0 : ℝ := s31cMerTubeSeamAlpha + (3 / 4 : ℝ) * L_push
  let r_q0 : ℝ := 1 + ε_seam
  let t_q0 : ℝ := T (n - 1) + (3 / 4 : ℝ) * L_push
  let L_q : ℝ := min (ε_seam / 2) (L_push / 2)
  have hLq_pos : 0 < L_q := lt_min (by positivity) (by positivity)
  have hLq_eps : L_q ≤ ε_seam / 2 := min_le_left _ _
  have hLq_push : L_q ≤ L_push / 2 := min_le_right _ _
  let θ_q : ℝ → ℝ := fun t => (Real.pi / 2) * Real.smoothTransition ((t - t_q0) / L_q)
  let α_q : ℝ → ℝ := fun t => α_q0 + ∫ s in t_q0..t, Real.cos (θ_q s)
  let r_q : ℝ → ℝ := fun t => r_q0 + ∫ s in t_q0..t, Real.sin (θ_q s)
  obtain ⟨M_q, hMq_pos, hθq_cd, hαq_cd, hrq_cd, hθq_d_bd, hθq_bd, hαq_d, hrq_d, hq_le, hq_ge, hαq_end, hrq_end, hFq_props⟩ :=
    s31c_quarter_turn_2d α_q0 r_q0 t_q0 hLq_pos
  -- 6. Centerline `(α_tot, r_tot)` + cross-angle `ψ_s` + circle isotopy `lam_t`:
  let α_tot : ℝ → ℝ := fun t => α_s t + (α_q t - (α_q0 + (t - t_q0)))
  let r_tot : ℝ → ℝ := fun t => r_s t + (r_q t - r_q0)
  have hαtot_cd : ContDiff ℝ ∞ α_tot := hαs_cd.add (hαq_cd.sub (contDiff_const.add (contDiff_id.sub contDiff_const)))
  have hrtot_cd : ContDiff ℝ ∞ r_tot := hrs_cd.add (hrq_cd.sub contDiff_const)
  have htot_le_q0 : ∀ t, t ≤ t_q0 → α_tot t = α_s t ∧ r_tot t = r_s t := fun t ht => by
    have hq := hq_le t ht; dsimp only [α_tot, r_tot]; rw [hq.2.1, hq.2.2]; simp
  have htot_ge_last : ∀ t, T (n - 1) + ρ ≤ t → α_tot t = α_q t ∧ r_tot t = r_q t := fun t ht => by
    have hs := hst_last' t ht
    dsimp only [α_tot, r_tot, α_q0, r_q0, t_q0]
    rw [hs.1, hs.2]; constructor <;> ring
  let L_ψ : ℝ := 3 / 64 - 4 * ρ
  have hLψ_pos : 0 < L_ψ := by dsimp only [L_ψ]; linarith [hρ_512]
  let ψ_s : ℝ → ℝ := fun t => φ_star * (1 - s31cSymTransition ((t - (T 1 + 2 * ρ)) / L_ψ))
  let lam_t : ℝ → ℝ := fun t => 1 - s31cSymTransition ((t - (T 1 + 2 * ρ)) / L_ψ)
  have hψs_cd : ContDiff ℝ ∞ ψ_s :=
    contDiff_const.mul (contDiff_const.sub (s31cSymTransition_contDiff.comp ((contDiff_id.sub contDiff_const).div_const L_ψ)))
  have hlamt_cd : ContDiff ℝ ∞ lam_t :=
    contDiff_const.sub (s31cSymTransition_contDiff.comp ((contDiff_id.sub contDiff_const).div_const L_ψ))
  have hlamt_bd : ∀ t, 0 ≤ lam_t t ∧ lam_t t ≤ 1 := fun t =>
    ⟨sub_nonneg.mpr (s31cSymTransition_le_one _), by linarith [s31cSymTransition_nonneg ((t - (T 1 + 2 * ρ)) / L_ψ)]⟩
  have hψs_le_T1 : ∀ t, t ≤ T 1 + 2 * ρ → ψ_s t = φ_star ∧ lam_t t = 1 := fun t ht => by
    have h0 : s31cSymTransition ((t - (T 1 + 2 * ρ)) / L_ψ) = 0 :=
      s31cSymTransition_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hLψ_pos.le)
    simp [ψ_s, lam_t, h0]
  have hψs_ge_hi : ∀ t, T 1 + (3 / 64 - 2 * ρ) ≤ t → ψ_s t = 0 ∧ lam_t t = 0 := fun t ht => by
    have h1 : s31cSymTransition ((t - (T 1 + 2 * ρ)) / L_ψ) = 1 :=
      s31cSymTransition_one_of_one_le ((one_le_div hLψ_pos).mpr (by dsimp only [L_ψ]; linarith))
    simp [ψ_s, lam_t, h1]
  have hψs_Icc : ∀ t, ψ_s t ∈ Set.Icc (min φ_star 0) (max φ_star 0) := fun t => by
    have h0 := (hlamt_bd t).1; have h1 := (hlamt_bd t).2
    change φ_star * lam_t t ∈ Set.Icc (min φ_star 0) (max φ_star 0)
    rcases le_total 0 φ_star with hp' | hn'
    · rw [min_eq_right hp', max_eq_left hp']; exact ⟨by nlinarith, by nlinarith⟩
    · rw [min_eq_left hn', max_eq_right hn']; exact ⟨by nlinarith, by nlinarith⟩
  -- 7. Five non-overlapping smooth switches `μ₁, μ₂, μ₃, μ₄` & derivative bounds + `δ_sh`, `δ_w` choices:
  let μ₁ : ℝ → ℝ := fun s => 1 - s31cSymTransition ((s - (t_0 + h / 8)) / (h / 4))
  let μ₂ : ℝ → ℝ := fun s => s31cSymTransition ((s - (t_0 + 4 * h / 8)) / (h / 8))
  let μ₃ : ℝ → ℝ := fun s => s31cSymTransition ((s - (t_0 + 6 * h / 8)) / (h / 8))
  let μ₄_t : ℝ → ℝ := fun t => 1 - s31cSymTransition ((t - (T (n - 1) + L_push / 4)) / (L_push / 4))
  obtain ⟨M_μ1, hMμ1_ge, hMμ1_bd⟩ := s31c_exists_symTransition_deriv_bound (t_0 + h / 8) (show (0 : ℝ) < h / 4 by positivity)
  obtain ⟨M_μ3, hMμ3_ge, hMμ3_bd⟩ := s31c_exists_symTransition_deriv_bound (t_0 + 6 * h / 8) (show (0 : ℝ) < h / 8 by positivity)
  obtain ⟨M_μ4, hMμ4_ge, hMμ4_bd⟩ := s31c_exists_symTransition_deriv_bound (T (n - 1) + L_push / 4) (show (0 : ℝ) < L_push / 4 by positivity)
  have hμ₁_cd : ContDiff ℝ ∞ μ₁ :=
    contDiff_const.sub (s31cSymTransition_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hμ₂_cd : ContDiff ℝ ∞ μ₂ :=
    s31cSymTransition_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hμ₃_cd : ContDiff ℝ ∞ μ₃ :=
    s31cSymTransition_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hμ₄t_cd : ContDiff ℝ ∞ μ₄_t :=
    contDiff_const.sub (s31cSymTransition_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hμ₁_d : ∀ s, |deriv μ₁ s| ≤ M_μ1 := fun s => by
    have : deriv μ₁ s = -deriv (fun t : ℝ => s31cSymTransition ((t - (t_0 + h / 8)) / (h / 4))) s := by
      have hd := (s31cSymTransition_contDiff.comp ((contDiff_id.sub contDiff_const).div_const (h / 4))).differentiable (by simp) s
      exact ((hd.hasDerivAt.neg).const_add 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [μ₁, sub_eq_add_neg]) |>.deriv
    rw [this, abs_neg]; exact hMμ1_bd s
  have hμ₄t_d : ∀ t, |deriv μ₄_t t| ≤ M_μ4 := fun t => by
    have : deriv μ₄_t t = -deriv (fun x : ℝ => s31cSymTransition ((x - (T (n - 1) + L_push / 4)) / (L_push / 4))) t := by
      have hd := (s31cSymTransition_contDiff.comp ((contDiff_id.sub contDiff_const).div_const (L_push / 4))).differentiable (by simp) t
      exact ((hd.hasDerivAt.neg).const_add 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [μ₄_t, sub_eq_add_neg]) |>.deriv
    rw [this, abs_neg]; exact hMμ4_bd t
  -- Choose tiny `δ_sh` and `δ_w`:
  let δ_sh : ℝ := min (1 / (16 * M_μ1)) (min (δ_box / 2) (min (h / 32) (1 / 64)))
  have hδsh0 : 0 < δ_sh := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hδsh_M1 : δ_sh ≤ 1 / (16 * M_μ1) := min_le_left _ _
  have hδsh_box : δ_sh ≤ δ_box / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδsh_h : δ_sh ≤ h / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδsh_64 : δ_sh ≤ 1 / 64 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let δ_w : ℝ := min δ_w_max (min (L_push / 16) (min (ε_seam / 8) (min (ρ / 4)
    (min (1 / (4 * M_q)) (min ((1 / 8 : ℝ) * ε_t1 * δ_sh) (min (ε_t0 / (8 * M_μ3)) (1 / (8 * M_μ4))))))))
  have hδw0 : 0 < δ_w := lt_min hδwmax_pos (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))
  have hδw_max : δ_w ≤ δ_w_max := min_le_left _ _
  have hδw_push : δ_w ≤ L_push / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hδw_eps : δ_w ≤ ε_seam / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδw_ρ : δ_w ≤ ρ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδw_Mq : δ_w ≤ 1 / (4 * M_q) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hδw_sh : δ_w ≤ (1 / 8 : ℝ) * ε_t1 * δ_sh := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδw_M3 : δ_w ≤ ε_t0 / (8 * M_μ3) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hδw_M4 : δ_w ≤ 1 / (8 * M_μ4) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have hδw_box : δ_w ≤ δ_box / 16 := by linarith [hδw_ρ, hρ_box]
  have hδw_hε : δ_w ≤ (h / 128) * ε_t0 := by linarith [hδw_ρ, hρ_h]
  -- 8. Smooth width taper `lam_sh(s)` (`1 → δ_sh` on `[t_0 / 4, 3 * t_0 / 4]`):
  let lam_sh : ℝ → ℝ := fun s => 1 - (1 - δ_sh) * s31cSymTransition ((s - t_0 / 4) / (t_0 / 2))
  have hlamsh_cd : ContDiff ℝ ∞ lam_sh :=
    contDiff_const.sub (contDiff_const.mul (s31cSymTransition_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hlamsh_pos : ∀ s, δ_sh ≤ lam_sh s ∧ lam_sh s ≤ 1 := fun s => by
    dsimp only [lam_sh]
    have h0 := s31cSymTransition_nonneg ((s - t_0 / 4) / (t_0 / 2))
    have h1 := s31cSymTransition_le_one ((s - t_0 / 4) / (t_0 / 2))
    exact ⟨by nlinarith, by nlinarith⟩
  have hlamsh_1 : ∀ s, s ≤ t_0 / 4 → lam_sh s = 1 := fun s hs => by
    dsimp only [lam_sh]
    rw [s31cSymTransition_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), mul_zero, sub_zero]
  have hlamsh_lo : ∀ s, 3 * t_0 / 4 ≤ s → lam_sh s = δ_sh := fun s hs => by
    dsimp only [lam_sh]
    rw [s31cSymTransition_one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))]; ring
  -- 9. Define single globally `C^∞` 3D tube `H : Euc 3 → Euc 3` in parameter `s`:
  let t_of_s : ℝ → ℝ := fun s => ε_t0 * (s - s_st0)
  let s_u : ℝ → ℝ := fun w₁ => -(s31cSgnVal sgn) * w₁
  let a_α : ℝ → ℝ := fun s => (1 - μ₂ s) * ((1 / 8 : ℝ) * ε_t1 * (1 + s) * lam_sh s) + μ₂ s * δ_w
  let a_ψ : ℝ → ℝ := fun s => (1 - μ₂ s) * ((1 / 8 : ℝ) * lam_sh s) + μ₂ s * δ_w
  let H : Euc 3 → Euc 3 := fun p =>
    let s := p 0; let w₀ := p 1; let w₁ := p 2; let u := s_u w₁
    let θ := (1 / 8 : ℝ) * lam_sh s * u
    let t := t_of_s s
    WithLp.toLp 2 ![
      α_tot t + (μ₄_t t * (a_α s * u + μ₁ s * ε_t1 * (1 + s) * (Real.sin θ - θ)) -
        (1 - μ₄_t t) * δ_w * u * Real.sin (θ_q t)),
      ψ_s t + a_ψ s * w₀,
      r_tot t + (μ₁ s * ε_t0 * (1 + s) * (1 - Real.cos θ) + μ₃ s * δ_w * u * Real.cos (θ_q t))]
  have hH_cd : ContDiff ℝ ∞ H := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have ht_cd : ContDiff ℝ ∞ (fun p : Euc 3 => t_of_s (p 0)) := contDiff_const.mul (hp0.sub contDiff_const)
    have hu_cd : ContDiff ℝ ∞ (fun p : Euc 3 => s_u (p 2)) := contDiff_const.mul hp2
    have hθ_cd : ContDiff ℝ ∞ (fun p : Euc 3 => (1 / 8 : ℝ) * lam_sh (p 0) * s_u (p 2)) :=
      (contDiff_const.mul (hlamsh_cd.comp hp0)).mul hu_cd
    have haα_cd : ContDiff ℝ ∞ (fun p : Euc 3 => a_α (p 0)) :=
      ((contDiff_const.sub (hμ₂_cd.comp hp0)).mul (((contDiff_const.mul (contDiff_const.add hp0))).mul (hlamsh_cd.comp hp0))).add
        ((hμ₂_cd.comp hp0).mul contDiff_const)
    have haψ_cd : ContDiff ℝ ∞ (fun p : Euc 3 => a_ψ (p 0)) :=
      ((contDiff_const.sub (hμ₂_cd.comp hp0)).mul (contDiff_const.mul (hlamsh_cd.comp hp0))).add
        ((hμ₂_cd.comp hp0).mul contDiff_const)
    have hμ4_cd : ContDiff ℝ ∞ (fun p : Euc 3 => μ₄_t (t_of_s (p 0))) := hμ₄t_cd.comp ht_cd
    have hθq_p : ContDiff ℝ ∞ (fun p : Euc 3 => θ_q (t_of_s (p 0))) := hθq_cd.comp ht_cd
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hαtot_cd.comp ht_cd).add
        ((hμ4_cd.mul ((haα_cd.mul hu_cd).add
          ((((hμ₁_cd.comp hp0).mul contDiff_const).mul (contDiff_const.add hp0)).mul ((Real.contDiff_sin.comp hθ_cd).sub hθ_cd)))).sub
         (((contDiff_const.sub hμ4_cd).mul contDiff_const).mul hu_cd |>.mul (Real.contDiff_sin.comp hθq_p)))
    · exact (hψs_cd.comp ht_cd).add (haψ_cd.mul hp1)
    · exact (hrtot_cd.comp ht_cd).add
        (((((hμ₁_cd.comp hp0).mul contDiff_const).mul (contDiff_const.add hp0)).mul (contDiff_const.sub (Real.contDiff_cos.comp hθ_cd))).add
         (((hμ₃_cd.comp hp0).mul contDiff_const).mul hu_cd |>.mul (Real.contDiff_cos.comp hθq_p)))
  have haψ_pos : ∀ s, 0 < a_ψ s := fun s => by
    dsimp only [a_ψ]
    have h0 := s31cSymTransition_nonneg ((s - (t_0 + 4 * h / 8)) / (h / 8))
    have h1 := s31cSymTransition_le_one ((s - (t_0 + 4 * h / 8)) / (h / 8))
    have hlam := (hlamsh_pos s).1
    nlinarith [hδsh0, hδw0]
  have haα_pos : ∀ s, -(1 / 2 : ℝ) < s → 0 < a_α s := fun s hs => by
    dsimp only [a_α]
    have h0 := s31cSymTransition_nonneg ((s - (t_0 + 4 * h / 8)) / (h / 8))
    have h1 := s31cSymTransition_le_one ((s - (t_0 + 4 * h / 8)) / (h / 8))
    have hlam := (hlamsh_pos s).1
    have hpos1 : 0 < (1 / 8 : ℝ) * ε_t1 * (1 + s) * lam_sh s := by positivity
    nlinarith [hδw0]
  -- 10. Exact end time `t_end`, `S_end`, `α_exit`, `r_end`, `c_tail`, `η_ov`:
  let L_tail : ℝ := ε_seam / 2
  let t_q1 : ℝ := t_q0 + L_q
  let t_end : ℝ := t_q1 + L_tail
  let S_end : ℝ := s_st0 + t_end / ε_t0
  have hS_end_pos : 0 < S_end := by
    have htn : 0 < t_end := by
      dsimp only [t_end, t_q1, t_q0, L_tail]
      have h0 : 0 ≤ T (n - 1) := by simpa [T] using hT_mono 0 (n - 1) (Nat.zero_le _)
      linarith [hLq_pos, hLp_pos, hεs_pos]
    dsimp only [S_end, s_st0, t_0, h]; positivity
  let α_exit : ℝ := α_q t_q1
  let r_exit : ℝ := r_q t_q1
  let r_end : ℝ := r_exit + L_tail
  let c_tail : ℝ := 4 * S_end * ε_t0
  have hctail_pos : 0 < c_tail := by positivity
  let η_ov : ℝ := min (1 / 64 : ℝ) (min (L_tail / (2 * c_tail)) (ε_seam / (4 * c_tail)))
  have hηov_pos : 0 < η_ov := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hηov_64 : η_ov ≤ 1 / 64 := min_le_left _ _
  have hηov_tail : c_tail * η_ov ≤ L_tail / 2 := by
    have : η_ov ≤ L_tail / (2 * c_tail) := (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c_tail)).mp this
    linarith
  have hηov_eps : c_tail * η_ov ≤ ε_seam / 4 := by
    have : η_ov ≤ ε_seam / (4 * c_tail) := (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * c_tail)).mp this
    linarith
  -- Helper switch values on the 7 bands:
  have hμ1_one : ∀ s, s ≤ t_0 + h / 8 → μ₁ s = 1 := fun s hs => by
    dsimp only [μ₁]; rw [s31cSymTransition_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), sub_zero]
  have hμ1_zero : ∀ s, t_0 + 3 * h / 8 ≤ s → μ₁ s = 0 := fun s hs => by
    dsimp only [μ₁]; rw [s31cSymTransition_one_of_one_le ((one_le_div (by positivity)).mpr (by linarith)), sub_self]
  have hμ2_zero : ∀ s, s ≤ t_0 + 4 * h / 8 → μ₂ s = 0 := fun s hs =>
    s31cSymTransition_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hμ2_one : ∀ s, t_0 + 5 * h / 8 ≤ s → μ₂ s = 1 := fun s hs =>
    s31cSymTransition_one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))
  have hμ3_zero : ∀ s, s ≤ t_0 + 6 * h / 8 → μ₃ s = 0 := fun s hs =>
    s31cSymTransition_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hμ3_one : ∀ s, s_st0 ≤ s → μ₃ s = 1 := fun s hs =>
    s31cSymTransition_one_of_one_le ((one_le_div (by positivity)).mpr (by dsimp only [s_st0]; linarith))
  have hμ4_one : ∀ t, t ≤ T (n - 1) + L_push / 4 → μ₄_t t = 1 := fun t ht => by
    dsimp only [μ₄_t]; rw [s31cSymTransition_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), sub_zero]
  have hμ4_zero : ∀ t, T (n - 1) + L_push / 2 ≤ t → μ₄_t t = 0 := fun t ht => by
    dsimp only [μ₄_t]; rw [s31cSymTransition_one_of_one_le ((one_le_div (by positivity)).mpr (by linarith)), sub_self]
  have ht_le_T1_pre : ∀ s, s ≤ s_st0 + (T 1 - ρ) / ε_t0 → t_of_s s ≤ T 1 - ρ := fun s hs => by
    dsimp only [t_of_s]; have := (le_div_iff₀ hεt0).mp (by linarith : s - s_st0 ≤ (T 1 - ρ) / ε_t0); linarith
  have hT1_le_prev : T 1 ≤ T (n - 1) := hT_mono 1 (n - 1) (by omega)
  have htot_pre : ∀ s, s ≤ s_st0 + (T 1 - ρ) / ε_t0 → α_tot (t_of_s s) = τ_star ∧ r_tot (t_of_s s) = r_c s := fun s hs => by
    have ht1 := ht_le_T1_pre s hs
    have hq := htot_le_q0 (t_of_s s) (by dsimp only [t_q0]; linarith [hT1_le_prev, hLp_pos, hρ0])
    have hf := hst_first (t_of_s s) ht1
    rw [hq.1, hq.2, hf.1, hf.2]
    exact ⟨rfl, by dsimp only [r_start, r_c, t_of_s]; ring⟩
  -- 11. Exact simplified formulas for `H` on the 7 overlapping bands:
  let s_band_st1 : ℝ := s_st0 + (T (n - 1) + L_push / 4) / ε_t0
  let s_band_u1 : ℝ := s_st0 + (T (n - 1) + L_push / 2) / ε_t0
  let s_band_q0 : ℝ := s_st0 + t_q0 / ε_t0
  let s_band_q1 : ℝ := s_st0 + t_q1 / ε_t0
  have hT1_gt_ρ : 0 < T 1 - ρ := by rw [hT1_eq, hr_start_eq]; linarith [hρ_h]
  have hs_st0_lt_st1 : s_st0 < s_band_st1 := by
    dsimp only [s_band_st1]; have : 0 < T (n - 1) + L_push / 4 := by linarith [hT1_le_prev, hT1_gt_ρ, hρ0, hLp_pos]
    have : 0 < (T (n - 1) + L_push / 4) / ε_t0 := div_pos this hεt0; linarith
  -- Band 1 (`s ≤ t_0 + h/8`): exact polar shell-exit formula!
  have hH_band1 : ∀ p : Euc 3, p 0 ≤ t_0 + h / 8 →
      H p = WithLp.toLp 2 ![τ_star + ε_t1 * (1 + p 0) * Real.sin ((1 / 8 : ℝ) * lam_sh (p 0) * s_u (p 2)),
                            φ_star + ((1 / 8 : ℝ) * lam_sh (p 0)) * p 1,
                            1 + ε_s - ε_t0 * (1 + p 0) * Real.cos ((1 / 8 : ℝ) * lam_sh (p 0) * s_u (p 2))] := fun p hp0 => by
    have hpre := htot_pre (p 0) (by dsimp only [s_st0]; linarith [hT1_gt_ρ, div_pos hT1_gt_ρ hεt0])
    have ht_le1 : t_of_s (p 0) ≤ T 1 + 2 * ρ := by
      have := ht_le_T1_pre (p 0) (by dsimp only [s_st0]; linarith [hT1_gt_ρ, div_pos hT1_gt_ρ hεt0]); linarith
    have hψ := (hψs_le_T1 _ ht_le1).1
    have h1 := hμ1_one (p 0) hp0
    have h2 := hμ2_zero (p 0) (by linarith)
    have h3 := hμ3_zero (p 0) (by linarith)
    have h4 := hμ4_one (t_of_s (p 0)) (by linarith [hT1_le_prev, hLp_pos, hρ0, ht_le1])
    have hq := (hq_le (t_of_s (p 0)) (by dsimp only [t_q0]; linarith [hT1_le_prev, hLp_pos, hρ0, ht_le1])).1
    ext i; fin_cases i
    · simp only [H, a_α, hpre.1, h1, h2, h4, hq, Real.sin_zero, sub_zero, one_mul, zero_mul, sub_self,
        Matrix.cons_val_zero]; ring
    · simp only [H, a_ψ, hψ, h2, sub_zero, one_mul, zero_mul, add_zero, Matrix.cons_val_one]
    · simp only [H, hpre.2, r_c, h1, h3, hq, Real.cos_zero, one_mul, zero_mul, add_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  -- Band 2 (`t_0 ≤ s ≤ t_0 + 4*h/8`): exact linearization formula!
  have hH_band2 : ∀ p : Euc 3, t_0 ≤ p 0 → p 0 ≤ t_0 + 4 * h / 8 →
      let θ := (1 / 8 : ℝ) * δ_sh * s_u (p 2)
      H p = WithLp.toLp 2 ![τ_star + ε_t1 * (1 + p 0) * (θ + μ₁ (p 0) * (Real.sin θ - θ)),
                            φ_star + ((1 / 8 : ℝ) * δ_sh) * p 1,
                            1 + ε_s - ε_t0 * (1 + p 0) + μ₁ (p 0) * ε_t0 * (1 + p 0) * (1 - Real.cos θ)] := fun p hlo hhi => by
    have hpre := htot_pre (p 0) (by dsimp only [s_st0]; linarith [hT1_gt_ρ, div_pos hT1_gt_ρ hεt0])
    have ht_le1 : t_of_s (p 0) ≤ T 1 + 2 * ρ := by
      have := ht_le_T1_pre (p 0) (by dsimp only [s_st0]; linarith [hT1_gt_ρ, div_pos hT1_gt_ρ hεt0]); linarith
    have hψ := (hψs_le_T1 _ ht_le1).1
    have hlam := hlamsh_lo (p 0) (by linarith)
    have h2 := hμ2_zero (p 0) hhi
    have h3 := hμ3_zero (p 0) (by linarith)
    have h4 := hμ4_one (t_of_s (p 0)) (by linarith [hT1_le_prev, hLp_pos, hρ0, ht_le1])
    have hq := (hq_le (t_of_s (p 0)) (by dsimp only [t_q0]; linarith [hT1_le_prev, hLp_pos, hρ0, ht_le1])).1
    ext i; fin_cases i
    · simp only [H, a_α, hpre.1, hlam, h2, h4, hq, Real.sin_zero, sub_zero, one_mul, zero_mul, sub_self,
        Matrix.cons_val_zero]; ring
    · simp only [H, a_ψ, hψ, hlam, h2, sub_zero, one_mul, zero_mul, add_zero, Matrix.cons_val_one]
    · simp only [H, hpre.2, r_c, hlam, h3, hq, Real.cos_zero, zero_mul, add_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  -- Band 3 (`t_0 + 3*h/8 ≤ s ≤ t_0 + 6*h/8`): exact rescale formula (`r = r_c s` independent of `w`)!
  have hH_band3 : ∀ p : Euc 3, t_0 + 3 * h / 8 ≤ p 0 → p 0 ≤ t_0 + 6 * h / 8 →
      H p = WithLp.toLp 2 ![τ_star + a_α (p 0) * s_u (p 2), φ_star + a_ψ (p 0) * p 1, r_c (p 0)] := fun p hlo hhi => by
    have hpre := htot_pre (p 0) (by dsimp only [s_st0]; linarith [hT1_gt_ρ, div_pos hT1_gt_ρ hεt0])
    have ht_le1 : t_of_s (p 0) ≤ T 1 + 2 * ρ := by
      have := ht_le_T1_pre (p 0) (by dsimp only [s_st0]; linarith [hT1_gt_ρ, div_pos hT1_gt_ρ hεt0]); linarith
    have hψ := (hψs_le_T1 _ ht_le1).1
    have h1 := hμ1_zero (p 0) hlo
    have h3 := hμ3_zero (p 0) hhi
    have h4 := hμ4_one (t_of_s (p 0)) (by linarith [hT1_le_prev, hLp_pos, hρ0, ht_le1])
    have hq := (hq_le (t_of_s (p 0)) (by dsimp only [t_q0]; linarith [hT1_le_prev, hLp_pos, hρ0, ht_le1])).1
    ext i; fin_cases i
    · simp only [H, hpre.1, h1, h4, hq, Real.sin_zero, sub_self, one_mul, zero_mul, add_zero, sub_zero,
        Matrix.cons_val_zero]
    · simp only [H, hψ, Matrix.cons_val_one]
    · simp only [H, hpre.2, h1, h3, zero_mul, add_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  -- Band 4 (`t_0 + 5*h/8 ≤ s ≤ s_st0 + (T 1 - ρ) / ε_t0`): exact diagonal tilt (`α = τ_star + δ_w * u` independent of `s`)!
  have hH_band4 : ∀ p : Euc 3, t_0 + 5 * h / 8 ≤ p 0 → p 0 ≤ s_st0 + (T 1 - ρ) / ε_t0 →
      H p = WithLp.toLp 2 ![τ_star + δ_w * s_u (p 2), φ_star + δ_w * p 1, r_c (p 0) + μ₃ (p 0) * δ_w * s_u (p 2)] := fun p hlo hhi => by
    have hpre := htot_pre (p 0) hhi
    have ht_le1 : t_of_s (p 0) ≤ T 1 + 2 * ρ := by linarith [ht_le_T1_pre (p 0) hhi, hρ0]
    have hψ := (hψs_le_T1 _ ht_le1).1
    have h1 := hμ1_zero (p 0) (by linarith)
    have h2 := hμ2_one (p 0) hlo
    have h4 := hμ4_one (t_of_s (p 0)) (by linarith [hT1_le_prev, hLp_pos, hρ0, ht_le1])
    have hq := (hq_le (t_of_s (p 0)) (by dsimp only [t_q0]; linarith [hT1_le_prev, hLp_pos, hρ0, ht_le1])).1
    ext i; fin_cases i
    · simp only [H, a_α, hpre.1, h1, h2, h4, hq, Real.sin_zero, sub_self, one_mul, zero_mul, add_zero, zero_add, sub_zero,
        Matrix.cons_val_zero]
    · simp only [H, a_ψ, hψ, h2, sub_self, zero_mul, zero_add, one_mul, Matrix.cons_val_one]
    · simp only [H, hpre.2, h1, hq, Real.cos_zero, mul_one, zero_mul, zero_add,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  -- Band 5 (`s_st0 ≤ s ≤ s_band_st1`): exact staircase formula!
  have hH_band5 : ∀ p : Euc 3, s_st0 ≤ p 0 → p 0 ≤ s_band_st1 →
      H p = WithLp.toLp 2 ![α_s (t_of_s (p 0)) + δ_w * s_u (p 2), ψ_s (t_of_s (p 0)) + δ_w * p 1,
                            r_s (t_of_s (p 0)) + δ_w * s_u (p 2)] := fun p hlo hhi => by
    have ht_le : t_of_s (p 0) ≤ T (n - 1) + L_push / 4 := by
      dsimp only [t_of_s, s_band_st1] at hhi ⊢
      have := (le_div_iff₀ hεt0).mp (by linarith : p 0 - s_st0 ≤ (T (n - 1) + L_push / 4) / ε_t0); linarith
    have hq_t := htot_le_q0 (t_of_s (p 0)) (by dsimp only [t_q0]; linarith [hLp_pos])
    have hq_θ := (hq_le (t_of_s (p 0)) (by dsimp only [t_q0]; linarith [hLp_pos])).1
    have h1 := hμ1_zero (p 0) (by dsimp only [s_st0] at hlo; linarith)
    have h2 := hμ2_one (p 0) (by dsimp only [s_st0] at hlo; linarith)
    have h3 := hμ3_one (p 0) hlo
    have h4 := hμ4_one (t_of_s (p 0)) ht_le
    ext i; fin_cases i
    · simp only [H, a_α, hq_t.1, h1, h2, h4, hq_θ, Real.sin_zero, sub_self, one_mul, zero_mul, add_zero, zero_add, sub_zero,
        Matrix.cons_val_zero]
    · simp only [H, a_ψ, h2, sub_self, zero_mul, zero_add, one_mul, Matrix.cons_val_one]
    · simp only [H, hq_t.2, h1, h3, hq_θ, Real.cos_zero, one_mul, mul_one, zero_mul, zero_add,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  -- Band 6 (`s_st0 + (T (n - 1) + ρ) / ε_t0 ≤ s ≤ s_band_q0`): exact untilt formula (`r = r_q0 + δ_w * u` independent of `s`)!
  have hH_band6 : ∀ p : Euc 3, s_st0 + (T (n - 1) + ρ) / ε_t0 ≤ p 0 → p 0 ≤ s_band_q0 →
      H p = WithLp.toLp 2 ![s31cMerTubeSeamAlpha + (t_of_s (p 0) - T (n - 1)) + μ₄_t (t_of_s (p 0)) * δ_w * s_u (p 2),
                            δ_w * p 1, r_q0 + δ_w * s_u (p 2)] := fun p hlo hhi => by
    have ht_lo : T (n - 1) + ρ ≤ t_of_s (p 0) := by
      dsimp only [t_of_s]; have := (div_le_iff₀ hεt0).mp (by linarith : (T (n - 1) + ρ) / ε_t0 ≤ p 0 - s_st0); linarith
    have ht_hi : t_of_s (p 0) ≤ t_q0 := by
      dsimp only [t_of_s, s_band_q0] at hhi ⊢
      have := (le_div_iff₀ hεt0).mp (by linarith : p 0 - s_st0 ≤ t_q0 / ε_t0); linarith
    have hs_ge_st0 : s_st0 ≤ p 0 := by
      have : 0 < (T (n - 1) + ρ) / ε_t0 := div_pos (by linarith [hT1_le_prev, hT1_gt_ρ, hρ0]) hεt0; linarith
    have hq_t := htot_le_q0 (t_of_s (p 0)) ht_hi
    have hst_eq := hst_last' (t_of_s (p 0)) ht_lo
    have hq_θ := (hq_le (t_of_s (p 0)) ht_hi).1
    have hψ0 := (hψs_ge_hi (t_of_s (p 0)) (by linarith [hT2_ge, hT2_le_prev, hτ_le, hρ0])).1
    have h1 := hμ1_zero (p 0) (by dsimp only [s_st0] at hs_ge_st0; linarith)
    have h2 := hμ2_one (p 0) (by dsimp only [s_st0] at hs_ge_st0; linarith)
    have h3 := hμ3_one (p 0) hs_ge_st0
    ext i; fin_cases i
    · simp only [H, a_α, hq_t.1, hst_eq.1, h1, h2, hq_θ, Real.sin_zero, sub_self, one_mul, zero_mul, add_zero, zero_add, sub_zero,
        Matrix.cons_val_zero]; ring
    · simp only [H, a_ψ, hψ0, h2, sub_self, zero_mul, zero_add, one_mul, Matrix.cons_val_one]
    · simp only [H, hq_t.2, hst_eq.2, r_q0, h1, h3, hq_θ, Real.cos_zero, one_mul, mul_one, zero_mul, zero_add,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  -- Band 7 (`s_band_u1 ≤ s`): exact quarter-turn + vertical tail `F_q (t_of_s s, s_u w₁)`!
  have hH_band7 : ∀ p : Euc 3, s_band_u1 ≤ p 0 →
      H p = WithLp.toLp 2 ![α_q (t_of_s (p 0)) - δ_w * s_u (p 2) * Real.sin (θ_q (t_of_s (p 0))),
                            δ_w * p 1,
                            r_q (t_of_s (p 0)) + δ_w * s_u (p 2) * Real.cos (θ_q (t_of_s (p 0)))] := fun p hlo => by
    have ht_lo : T (n - 1) + L_push / 2 ≤ t_of_s (p 0) := by
      dsimp only [t_of_s, s_band_u1] at hlo ⊢
      have := (div_le_iff₀ hεt0).mp (by linarith : (T (n - 1) + L_push / 2) / ε_t0 ≤ p 0 - s_st0); linarith
    have hs_ge_st0 : s_st0 ≤ p 0 := by
      have : 0 < (T (n - 1) + L_push / 2) / ε_t0 := div_pos (by linarith [hT1_le_prev, hT1_gt_ρ, hρ0, hLp_pos]) hεt0; linarith
    have htot := htot_ge_last (t_of_s (p 0)) (by linarith [hρ_push])
    have hψ0 := (hψs_ge_hi (t_of_s (p 0)) (by linarith [hT2_ge, hT2_le_prev, hτ_le, hρ0, hLp_pos])).1
    have h1 := hμ1_zero (p 0) (by dsimp only [s_st0] at hs_ge_st0; linarith)
    have h2 := hμ2_one (p 0) (by dsimp only [s_st0] at hs_ge_st0; linarith)
    have h3 := hμ3_one (p 0) hs_ge_st0
    have h4 := hμ4_zero (t_of_s (p 0)) ht_lo
    ext i; fin_cases i
    · simp only [H, htot.1, h4, zero_mul, zero_sub, sub_zero, one_mul, Matrix.cons_val_zero]; ring
    · simp only [H, a_ψ, hψ0, h2, sub_self, zero_mul, zero_add, one_mul, Matrix.cons_val_one]
    · simp only [H, htot.2, h1, h3, zero_mul, zero_add, one_mul, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  -- 12. Prove `fderiv ℝ H p` is bijective on `U_H := {p | -t_0 / 4 < p 0 ∧ p 0 < S_end + (3 * L_tail / 4) / ε_t0 ∧ |p 1| < 5/4 ∧ |p 2| < 5/4}`!
  let s_hi_open : ℝ := S_end + (3 * L_tail / 4) / ε_t0
  let U_H : Set (Euc 3) := {p : Euc 3 | -(t_0 / 4) < p 0 ∧ p 0 < s_hi_open ∧ |p 1| < 5 / 4 ∧ |p 2| < 5 / 4}
  have hUH_open : IsOpen U_H := by
    have hp0 : Continuous (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have hp1 : Continuous (fun p : Euc 3 => |p 1|) := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).abs
    have hp2 : Continuous (fun p : Euc 3 => |p 2|) := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).abs
    exact ((isOpen_lt continuous_const hp0).inter (isOpen_lt hp0 continuous_const)).inter
      ((isOpen_lt hp1 continuous_const).inter (isOpen_lt hp2 continuous_const))
  obtain ⟨hF1_cd, hF1_bij, hF1_inj⟩ := s31c_band1_polar_props hεt0 hεt1 sgn hlamsh_cd
    (fun s => lt_of_lt_of_le hδsh0 (hlamsh_pos s).1) (fun s => (hlamsh_pos s).2)
  obtain ⟨hF2_cd, hF2_bij, hF2_inj⟩ := s31c_band2_lin_props hεt0 hεt1 hδsh0 hMμ1_ge hδsh_M1 sgn hμ₁_cd
    (fun s => ⟨sub_nonneg.mpr (s31cSymTransition_le_one _), by linarith [s31cSymTransition_nonneg ((s - (t_0 + h / 8)) / (h / 4))]⟩)
    hμ₁_d
  obtain ⟨hFq_cd, hFq_bij, hFq_inj, hFq_gt⟩ := hFq_props hδw0 hδw_Mq
  have hH_bij : ∀ p ∈ U_H, Function.Bijective (fderiv ℝ H p) := fun p hp => by
    have hp_diff : DifferentiableAt ℝ H p := hH_cd.differentiable (by simp) p
    have hpw_le : |p 2| ≤ 3 / 2 := by linarith [hp.2.2.2]
    have hp0_gt_half : -(1 / 2 : ℝ) < p 0 := by
      have : t_0 / 4 < 1 / 2 := by dsimp only [t_0]; linarith
      linarith [hp.1]
    by_cases h1 : p 0 < t_0 + h / 8
    · -- Band 1 open:
      refine s31c_fderiv3_bij_of_block hp_diff (hF1_cd.differentiable (by simp) _)
        (hF1_bij _ hp0_gt_half) (by positivity) ?_
      filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).mem_nhds h1] with q hq
      exact hH_band1 q hq.le
    · push Not at h1
      by_cases h2 : p 0 < t_0 + 4 * h / 8
      · -- Band 2 open `(t_0, t_0 + 4*h/8)`:
        have hlo : t_0 < p 0 := by linarith
        refine s31c_fderiv3_bij_of_block hp_diff (hF2_cd.differentiable (by simp) _)
          (hF2_bij _ (by linarith) (by dsimp only [t_0, h]; linarith) hpw_le) (by positivity) ?_
        have hopen := (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
        filter_upwards [hopen.mem_nhds ⟨hlo, h2⟩] with q hq
        exact hH_band2 q hq.1.le hq.2.le
      · push Not at h2
        by_cases h3 : p 0 < t_0 + 6 * h / 8
        · -- Band 3 open `(t_0 + 3*h/8, t_0 + 6*h/8)`: lower-triangular (`r = r_c s`)!
          have hlo : t_0 + 3 * h / 8 < p 0 := by linarith
          let F3 : Euc 2 → Euc 2 := fun q => WithLp.toLp 2 ![τ_star + a_α (q 0) * s_u (q 1), r_c (q 0)]
          have hF3_cd : ContDiff ℝ ∞ F3 := by
            have hq0 : ContDiff ℝ ∞ (fun q : Euc 2 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
            have hq1 : ContDiff ℝ ∞ (fun q : Euc 2 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
            have haα_cd' : ContDiff ℝ ∞ a_α :=
              ((contDiff_const.sub hμ₂_cd).mul ((contDiff_const.mul (contDiff_const.add contDiff_id)).mul hlamsh_cd)).add
                (hμ₂_cd.mul contDiff_const)
            refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
            fin_cases i
            · exact contDiff_const.add ((haα_cd'.comp hq0).mul (contDiff_const.mul hq1))
            · exact contDiff_const.sub (contDiff_const.mul (contDiff_const.add hq0))
          have hF3_bij : Function.Bijective (fderiv ℝ F3 (WithLp.toLp 2 ![p 0, p 2])) := by
            have haα_cd' : ContDiff ℝ ∞ a_α :=
              ((contDiff_const.sub hμ₂_cd).mul ((contDiff_const.mul (contDiff_const.add contDiff_id)).mul hlamsh_cd)).add
                (hμ₂_cd.mul contDiff_const)
            have hdet : (deriv a_α (p 0) * s_u (p 2)) * 0 - (-(s31cSgnVal sgn) * a_α (p 0)) * (-ε_t0) ≠ 0 := by
              rw [mul_zero, zero_sub, neg_ne_zero]
              exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsgn_ne) (haα_pos (p 0) hp0_gt_half).ne') (neg_ne_zero.mpr hεt0.ne')
            refine s31c_fderiv2_bij_of_det (hF3_cd.differentiable (by simp) _) hdet ?_ ?_
            · intro v
              have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
                (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
              have h1d : HasDerivAt (fun t : ℝ => p 2 + t * v 1) (v 1) 0 :=
                (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 2)).congr_deriv (one_mul _)
              have ha_at : HasDerivAt a_α (deriv a_α (p 0)) (p 0 + (0 : ℝ) * v 0) := by
                simpa using (haα_cd'.differentiable (by simp) (p 0)).hasDerivAt
              have ha_d := HasDerivAt.comp (h₂ := a_α) 0 ha_at h0d
              have htot := (ha_d.mul (h1d.const_mul (-(s31cSgnVal sgn)))).const_add τ_star
              refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [F3, s_u])).congr_deriv ?_
              simp [s_u]; ring
            · intro v
              have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
                (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
              have htot := (((h0d.const_add 1).const_mul ε_t0).neg).const_add (1 + ε_s)
              refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [F3, r_c, sub_eq_add_neg])).congr_deriv ?_
              ring
          refine s31c_fderiv3_bij_of_block hp_diff (hF3_cd.differentiable (by simp) _) hF3_bij (haψ_pos (p 0)).ne' ?_
          have hopen := (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
          filter_upwards [hopen.mem_nhds ⟨hlo, h3⟩] with q hq
          exact hH_band3 q hq.1.le hq.2.le
        · push Not at h3
          by_cases h4 : p 0 < s_st0 + (T 1 - ρ) / ε_t0
          · -- Band 4 open `(t_0 + 5*h/8, s_st0 + (T 1 - ρ) / ε_t0)`: upper-triangular (`α = τ_star + δ_w * u`)!
            have hlo : t_0 + 5 * h / 8 < p 0 := by linarith
            let F4 : Euc 2 → Euc 2 := fun q => WithLp.toLp 2 ![τ_star + δ_w * s_u (q 1), r_c (q 0) + μ₃ (q 0) * δ_w * s_u (q 1)]
            have hF4_cd : ContDiff ℝ ∞ F4 := by
              have hq0 : ContDiff ℝ ∞ (fun q : Euc 2 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
              have hq1 : ContDiff ℝ ∞ (fun q : Euc 2 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
              refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
              fin_cases i
              · exact contDiff_const.add (contDiff_const.mul (contDiff_const.mul hq1))
              · exact (contDiff_const.sub (contDiff_const.mul (contDiff_const.add hq0))).add
                  (((hμ₃_cd.comp hq0).mul contDiff_const).mul (contDiff_const.mul hq1))
            have hF4_bij : Function.Bijective (fderiv ℝ F4 (WithLp.toLp 2 ![p 0, p 2])) := by
              have hrc_neg : -ε_t0 + deriv μ₃ (p 0) * δ_w * s_u (p 2) ≤ -(3 / 4 : ℝ) * ε_t0 := by
                have h1 : |deriv μ₃ (p 0) * δ_w * s_u (p 2)| ≤ M_μ3 * δ_w * (3 / 2) := by
                  dsimp only [s_u]; rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hδw0, s31cSgnVal_abs, one_mul]
                  exact mul_le_mul (mul_le_mul_of_nonneg_right (hMμ3_bd (p 0)) hδw0.le) hpw_le (abs_nonneg _) (by positivity)
                have h2 : M_μ3 * δ_w ≤ ε_t0 / 8 := by
                  have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M_μ3)).mp hδw_M3; linarith
                linarith [(abs_le.mp h1).2]
              have hdet : 0 * (-(s31cSgnVal sgn) * μ₃ (p 0) * δ_w) - (-(s31cSgnVal sgn) * δ_w) * (-ε_t0 + deriv μ₃ (p 0) * δ_w * s_u (p 2)) ≠ 0 := by
                rw [zero_mul, zero_sub, neg_ne_zero]
                exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsgn_ne) hδw0.ne') (by linarith)
              refine s31c_fderiv2_bij_of_det (hF4_cd.differentiable (by simp) _) hdet ?_ ?_
              · intro v
                have h1d : HasDerivAt (fun t : ℝ => p 2 + t * v 1) (v 1) 0 :=
                  (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 2)).congr_deriv (one_mul _)
                have htot := ((h1d.const_mul (-(s31cSgnVal sgn))).const_mul δ_w).const_add τ_star
                exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [F4, s_u])).congr_deriv (by ring)
              · intro v
                have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
                  (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
                have h1d : HasDerivAt (fun t : ℝ => p 2 + t * v 1) (v 1) 0 :=
                  (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 2)).congr_deriv (one_mul _)
                have hμ3_at : HasDerivAt μ₃ (deriv μ₃ (p 0)) (p 0 + (0 : ℝ) * v 0) := by
                  simpa using (hμ₃_cd.differentiable (by simp) (p 0)).hasDerivAt
                have hμ3_d := HasDerivAt.comp (h₂ := μ₃) 0 hμ3_at h0d
                have h1 := (((h0d.const_add 1).const_mul ε_t0).neg).const_add (1 + ε_s)
                have h2 := (hμ3_d.mul_const δ_w).mul (h1d.const_mul (-(s31cSgnVal sgn)))
                exact ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
                  simp [F4, r_c, s_u, sub_eq_add_neg])).congr_deriv (by simp [s_u]; ring)
            refine s31c_fderiv3_bij_of_block hp_diff (hF4_cd.differentiable (by simp) _) hF4_bij hδw0.ne' ?_
            have hopen := (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
              (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
            filter_upwards [hopen.mem_nhds ⟨hlo, h4⟩] with q hq
            exact hH_band4 q hq.1.le hq.2.le
          · push Not at h4
            by_cases h5 : p 0 < s_band_st1
            · -- Band 5 open `(s_st0, s_band_st1)`: staircase (`det = -s_sgn * ε_t0 * δ_w ≠ 0` since `α' - r' = 1`!)
              have hlo : s_st0 < p 0 := by linarith [div_pos hT1_gt_ρ hεt0]
              let F5 : Euc 2 → Euc 2 := fun q =>
                WithLp.toLp 2 ![α_s (t_of_s (q 0)) + δ_w * s_u (q 1), r_s (t_of_s (q 0)) + δ_w * s_u (q 1)]
              have hF5_cd : ContDiff ℝ ∞ F5 := by
                have hq0 : ContDiff ℝ ∞ (fun q : Euc 2 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
                have hq1 : ContDiff ℝ ∞ (fun q : Euc 2 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
                have ht : ContDiff ℝ ∞ (fun q : Euc 2 => t_of_s (q 0)) := contDiff_const.mul (hq0.sub contDiff_const)
                refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
                fin_cases i
                · exact (hαs_cd.comp ht).add (contDiff_const.mul (contDiff_const.mul hq1))
                · exact (hrs_cd.comp ht).add (contDiff_const.mul (contDiff_const.mul hq1))
              have hF5_bij : Function.Bijective (fderiv ℝ F5 (WithLp.toLp 2 ![p 0, p 2])) := by
                set χp := χ (t_of_s (p 0))
                have hdet : (χp * ε_t0) * (-(s31cSgnVal sgn) * δ_w) - (-(s31cSgnVal sgn) * δ_w) * (-(1 - χp) * ε_t0) ≠ 0 := by
                  have : (χp * ε_t0) * (-(s31cSgnVal sgn) * δ_w) - (-(s31cSgnVal sgn) * δ_w) * (-(1 - χp) * ε_t0) =
                      -(s31cSgnVal sgn) * ε_t0 * δ_w := by ring
                  rw [this]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsgn_ne) hεt0.ne') hδw0.ne'
                refine s31c_fderiv2_bij_of_det (hF5_cd.differentiable (by simp) _) hdet ?_ ?_
                · intro v
                  have ht_d : HasDerivAt (fun t : ℝ => t_of_s (p 0 + t * v 0)) (ε_t0 * v 0) 0 := by
                    have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
                      (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
                    exact ((h0d.sub_const s_st0).const_mul ε_t0).congr_of_eventuallyEq
                      (Filter.Eventually.of_forall fun _ => by simp [t_of_s])
                  have h1d : HasDerivAt (fun t : ℝ => p 2 + t * v 1) (v 1) 0 :=
                    (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 2)).congr_deriv (one_mul _)
                  have hα_at : HasDerivAt α_s χp (t_of_s (p 0 + (0 : ℝ) * v 0)) := by simpa [χp] using hαs_d (t_of_s (p 0))
                  have htot := (HasDerivAt.comp (h₂ := α_s) 0 hα_at ht_d).add ((h1d.const_mul (-(s31cSgnVal sgn))).const_mul δ_w)
                  exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [F5, s_u])).congr_deriv (by ring)
                · intro v
                  have ht_d : HasDerivAt (fun t : ℝ => t_of_s (p 0 + t * v 0)) (ε_t0 * v 0) 0 := by
                    have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
                      (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
                    exact ((h0d.sub_const s_st0).const_mul ε_t0).congr_of_eventuallyEq
                      (Filter.Eventually.of_forall fun _ => by simp [t_of_s])
                  have h1d : HasDerivAt (fun t : ℝ => p 2 + t * v 1) (v 1) 0 :=
                    (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 2)).congr_deriv (one_mul _)
                  have hr_at : HasDerivAt r_s (-(1 - χp)) (t_of_s (p 0 + (0 : ℝ) * v 0)) := by simpa [χp] using hrs_d (t_of_s (p 0))
                  have htot := (HasDerivAt.comp (h₂ := r_s) 0 hr_at ht_d).add ((h1d.const_mul (-(s31cSgnVal sgn))).const_mul δ_w)
                  exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [F5, s_u])).congr_deriv (by ring)
              refine s31c_fderiv3_bij_of_block hp_diff (hF5_cd.differentiable (by simp) _) hF5_bij hδw0.ne' ?_
              have hopen := (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
                (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
              filter_upwards [hopen.mem_nhds ⟨hlo, h5⟩] with q hq
              exact hH_band5 q hq.1.le hq.2.le
            · push Not at h5
              by_cases h6 : p 0 < s_band_q0
              · -- Band 6 open `(s_st0 + (T (n - 1) + ρ) / ε_t0, s_band_q0)`: lower-triangular untilt!
                have hlo : s_st0 + (T (n - 1) + ρ) / ε_t0 < p 0 := by
                  dsimp only [s_band_st1] at h5
                  have : (T (n - 1) + ρ) / ε_t0 < (T (n - 1) + L_push / 4) / ε_t0 :=
                    div_lt_div_of_pos_right (by linarith [hρ_push, hLp_pos]) hεt0
                  linarith
                let F6 : Euc 2 → Euc 2 := fun q =>
                  WithLp.toLp 2 ![s31cMerTubeSeamAlpha + (t_of_s (q 0) - T (n - 1)) + μ₄_t (t_of_s (q 0)) * δ_w * s_u (q 1),
                                  r_q0 + δ_w * s_u (q 1)]
                have hF6_cd : ContDiff ℝ ∞ F6 := by
                  have hq0 : ContDiff ℝ ∞ (fun q : Euc 2 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
                  have hq1 : ContDiff ℝ ∞ (fun q : Euc 2 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
                  have ht : ContDiff ℝ ∞ (fun q : Euc 2 => t_of_s (q 0)) := contDiff_const.mul (hq0.sub contDiff_const)
                  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
                  fin_cases i
                  · exact (contDiff_const.add (ht.sub contDiff_const)).add
                      (((hμ₄t_cd.comp ht).mul contDiff_const).mul (contDiff_const.mul hq1))
                  · exact contDiff_const.add (contDiff_const.mul (contDiff_const.mul hq1))
                have hF6_bij : Function.Bijective (fderiv ℝ F6 (WithLp.toLp 2 ![p 0, p 2])) := by
                  have ha_pos : 1 / 2 ≤ 1 + deriv μ₄_t (t_of_s (p 0)) * δ_w * s_u (p 2) := by
                    have h1 : |deriv μ₄_t (t_of_s (p 0)) * δ_w * s_u (p 2)| ≤ M_μ4 * δ_w * (3 / 2) := by
                      dsimp only [s_u]; rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hδw0, s31cSgnVal_abs, one_mul]
                      exact mul_le_mul (mul_le_mul_of_nonneg_right (hμ₄t_d _) hδw0.le) hpw_le (abs_nonneg _) (by positivity)
                    have h2 : M_μ4 * δ_w ≤ 1 / 8 := by
                      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M_μ4)).mp hδw_M4; linarith
                    linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
                  have hdet : (ε_t0 * (1 + deriv μ₄_t (t_of_s (p 0)) * δ_w * s_u (p 2))) * (-(s31cSgnVal sgn) * δ_w) -
                      (-(s31cSgnVal sgn) * μ₄_t (t_of_s (p 0)) * δ_w) * 0 ≠ 0 := by
                    rw [mul_zero, sub_zero]
                    exact mul_ne_zero (mul_ne_zero hεt0.ne' (by linarith)) (mul_ne_zero (neg_ne_zero.mpr hsgn_ne) hδw0.ne')
                  refine s31c_fderiv2_bij_of_det (hF6_cd.differentiable (by simp) _) hdet ?_ ?_
                  · intro v
                    have ht_d : HasDerivAt (fun t : ℝ => t_of_s (p 0 + t * v 0)) (ε_t0 * v 0) 0 := by
                      have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
                        (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
                      exact ((h0d.sub_const s_st0).const_mul ε_t0).congr_of_eventuallyEq
                        (Filter.Eventually.of_forall fun _ => by simp [t_of_s])
                    have h1d : HasDerivAt (fun t : ℝ => p 2 + t * v 1) (v 1) 0 :=
                      (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 2)).congr_deriv (one_mul _)
                    have hμ_at : HasDerivAt μ₄_t (deriv μ₄_t (t_of_s (p 0))) (t_of_s (p 0 + (0 : ℝ) * v 0)) := by
                      simpa using (hμ₄t_cd.differentiable (by simp) (t_of_s (p 0))).hasDerivAt
                    have hμ_d := HasDerivAt.comp (h₂ := μ₄_t) 0 hμ_at ht_d
                    have htot := ((ht_d.sub_const (T (n - 1))).const_add s31cMerTubeSeamAlpha).add
                      ((hμ_d.mul_const δ_w).mul (h1d.const_mul (-(s31cSgnVal sgn))))
                    exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [F6, s_u])).congr_deriv
                      (by simp [s_u]; ring)
                  · intro v
                    have h1d : HasDerivAt (fun t : ℝ => p 2 + t * v 1) (v 1) 0 :=
                      (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 2)).congr_deriv (one_mul _)
                    have htot := ((h1d.const_mul (-(s31cSgnVal sgn))).const_mul δ_w).const_add r_q0
                    exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [F6, s_u])).congr_deriv (by ring)
                refine s31c_fderiv3_bij_of_block hp_diff (hF6_cd.differentiable (by simp) _) hF6_bij hδw0.ne' ?_
                have hopen := (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
                  (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
                filter_upwards [hopen.mem_nhds ⟨hlo, h6⟩] with q hq
                exact hH_band6 q hq.1.le hq.2.le
              · push Not at h6
                -- Band 7 open `(s_band_u1, ∞)`: quarter-turn `F_q ∘ aff`!
                have hlo : s_band_u1 < p 0 := by
                  dsimp only [s_band_u1, s_band_q0, t_q0] at h6 ⊢
                  have : (T (n - 1) + L_push / 2) / ε_t0 < (T (n - 1) + (3 / 4 : ℝ) * L_push) / ε_t0 :=
                    div_lt_div_of_pos_right (by linarith [hLp_pos]) hεt0
                  linarith
                let aff : Euc 2 → Euc 2 := fun q => WithLp.toLp 2 ![t_of_s (q 0), s_u (q 1)]
                let F_q : Euc 2 → Euc 2 := fun q =>
                  WithLp.toLp 2 ![α_q (q 0) - δ_w * (q 1) * Real.sin (θ_q (q 0)),
                                  r_q (q 0) + δ_w * (q 1) * Real.cos (θ_q (q 0))]
                have haff_cd : ContDiff ℝ ∞ aff := by
                  have hq0 : ContDiff ℝ ∞ (fun q : Euc 2 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
                  have hq1 : ContDiff ℝ ∞ (fun q : Euc 2 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
                  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
                  fin_cases i
                  · exact contDiff_const.mul (hq0.sub contDiff_const)
                  · exact contDiff_const.mul hq1
                have haff_bij : Function.Bijective (fderiv ℝ aff (WithLp.toLp 2 ![p 0, p 2])) := by
                  refine s31c_fderiv2_bij_of_det (haff_cd.differentiable (by simp) _)
                    (by rw [mul_zero, sub_zero]; exact mul_ne_zero hεt0.ne' (neg_ne_zero.mpr hsgn_ne)) ?_ ?_
                  · intro v
                    have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
                      (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
                    exact ((h0d.sub_const s_st0).const_mul ε_t0).congr_of_eventuallyEq
                      (Filter.Eventually.of_forall fun _ => by simp [aff, t_of_s]) |>.congr_deriv (by ring)
                  · intro v
                    have h1d : HasDerivAt (fun t : ℝ => p 2 + t * v 1) (v 1) 0 :=
                      (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 2)).congr_deriv (one_mul _)
                    exact (h1d.const_mul (-(s31cSgnVal sgn))).congr_of_eventuallyEq
                      (Filter.Eventually.of_forall fun _ => by simp [aff, s_u]) |>.congr_deriv (by ring)
                have hF7_bij : Function.Bijective (fderiv ℝ (F_q ∘ aff) (WithLp.toLp 2 ![p 0, p 2])) := by
                  rw [fderiv_comp _ (hFq_cd.differentiable (by simp) _) (haff_cd.differentiable (by simp) _)]
                  have hsu_abs : |(aff (WithLp.toLp 2 ![p 0, p 2])) 1| ≤ 3 / 2 := by
                    simp only [aff, s_u, Matrix.cons_val_one, abs_mul, abs_neg, hsgn_abs, one_mul]; exact hpw_le
                  exact (hFq_bij _ hsu_abs).comp haff_bij
                refine s31c_fderiv3_bij_of_block hp_diff ((hFq_cd.comp haff_cd).differentiable (by simp) _) hF7_bij hδw0.ne' ?_
                filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mem_nhds hlo] with q hq
                exact hH_band7 q hq.le
  -- 13. Global injectivity of `H` on `{0 ≤ p 0 ≤ S_end + c_tail * η_ov / ε_t0, |p 1| ≤ 1, |p 2| ≤ 1}`!
  let s_end_ov : ℝ := S_end + (c_tail * η_ov) / ε_t0
  have hs_end_ov_lt : s_end_ov < s_hi_open := by
    dsimp only [s_end_ov, s_hi_open]
    have : c_tail * η_ov / ε_t0 < (3 * L_tail / 4) / ε_t0 :=
      div_lt_div_of_pos_right (by linarith [hηov_tail, show (0 : ℝ) < L_tail by positivity]) hεt0
    linarith
  have hH_inj : Set.InjOn H {p : Euc 3 | 0 ≤ p 0 ∧ p 0 ≤ s_end_ov ∧ |p 1| ≤ 1 ∧ |p 2| ≤ 1} := by
    -- Suffices to show `(H p₁) 0 = (H p₂) 0 ∧ (H p₁) 2 = (H p₂) 2 → p₁ 0 = p₂ 0 ∧ p₁ 2 = p₂ 2` (since `a_ψ > 0` recovers `p 1`!).
    intro p₁ hp₁ p₂ hp₂ hEq
    have h0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 := congrArg (fun v : Euc 3 => v 2) hEq
    have h02 : p₁ 0 = p₂ 0 ∧ p₁ 2 = p₂ 2 := by
      -- First separate `p 0 > s_band_q0` (`α > α_q0`) from `p 0 ≤ s_band_q0` (`α ≤ α_q0`)!
      have hα_le_q0 : ∀ p : Euc 3, 0 ≤ p 0 → p 0 ≤ s_band_q0 → |p 2| ≤ 1 → (H p) 0 ≤ α_q0 := fun p hp0 hpq hpw => by
        have hsu_le : |s_u (p 2)| ≤ 1 := by dsimp only [s_u]; rw [abs_mul, abs_neg, hsgn_abs, one_mul]; exact hpw
        by_cases ha : p 0 ≤ t_0 + h / 8
        · rw [hH_band1 p ha]; simp only [Matrix.cons_val_zero]
          have : ε_t1 * (1 + p 0) * Real.sin ((1 / 8 : ℝ) * lam_sh (p 0) * s_u (p 2)) ≤ 2 * ε_t1 := by
            have h1 := Real.sin_le_one ((1 / 8 : ℝ) * lam_sh (p 0) * s_u (p 2))
            have : 1 + p 0 ≤ 2 := by dsimp only [t_0, h]; linarith [htgap_16]
            nlinarith [hεt1]
          have hαs_gt : Real.pi / 2 < s31cMerTubeSeamAlpha := by
            unfold s31cMerTubeSeamAlpha; linarith [s31cMerTubeSeamAngle_bounds.2, Real.pi_pos]
          dsimp only [α_q0]; linarith [hτ_le, hp.hεt1_le, hp.hεs_le, Real.pi_gt_three, hLp_pos]
        · push Not at ha
          by_cases hb : p 0 ≤ t_0 + 4 * h / 8
          · rw [hH_band2 p (by linarith) hb]; simp only [Matrix.cons_val_zero]
            have hθa : |(1 / 8 : ℝ) * δ_sh * s_u (p 2)| ≤ 1 := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hδsh0]; linarith [hδsh_64]
            have hbd : |(1 / 8 : ℝ) * δ_sh * s_u (p 2) + μ₁ (p 0) * (Real.sin ((1 / 8 : ℝ) * δ_sh * s_u (p 2)) - (1 / 8 : ℝ) * δ_sh * s_u (p 2))| ≤ 3 := by
              have hμ1 := (show 0 ≤ μ₁ (p 0) ∧ μ₁ (p 0) ≤ 1 from ⟨sub_nonneg.mpr (s31cSymTransition_le_one _),
                by linarith [s31cSymTransition_nonneg ((p 0 - (t_0 + h / 8)) / (h / 4))]⟩)
              have hsin := Real.abs_sin_le_abs (x := (1 / 8 : ℝ) * δ_sh * s_u (p 2))
              have := abs_add_le ((1 / 8 : ℝ) * δ_sh * s_u (p 2)) (μ₁ (p 0) * (Real.sin ((1 / 8 : ℝ) * δ_sh * s_u (p 2)) - (1 / 8 : ℝ) * δ_sh * s_u (p 2)))
              rw [abs_mul, abs_of_nonneg hμ1.1] at this
              have hsub := abs_sub (Real.sin ((1 / 8 : ℝ) * δ_sh * s_u (p 2))) ((1 / 8 : ℝ) * δ_sh * s_u (p 2))
              nlinarith
            have hαs_gt : Real.pi / 2 < s31cMerTubeSeamAlpha := by
              unfold s31cMerTubeSeamAlpha; linarith [s31cMerTubeSeamAngle_bounds.2, Real.pi_pos]
            have : 1 + p 0 ≤ 2 := by dsimp only [t_0, h]; linarith [htgap_16]
            have hmul : ε_t1 * (1 + p 0) * ((1 / 8 : ℝ) * δ_sh * s_u (p 2) + μ₁ (p 0) * (Real.sin ((1 / 8 : ℝ) * δ_sh * s_u (p 2)) - (1 / 8 : ℝ) * δ_sh * s_u (p 2))) ≤ 6 * ε_t1 := by
              nlinarith [(abs_le.mp hbd).2, hεt1]
            dsimp only [α_q0]; linarith [hτ_le, hp.hεt1_le, hp.hεs_le, Real.pi_gt_three, hLp_pos]
          · push Not at hb
            by_cases hc : p 0 ≤ t_0 + 6 * h / 8
            · rw [hH_band3 p (by linarith) hc]; simp only [Matrix.cons_val_zero]
              have haα_le : a_α (p 0) ≤ 1 / 4 := by
                dsimp only [a_α]
                have h0' := s31cSymTransition_nonneg ((p 0 - (t_0 + 4 * h / 8)) / (h / 8))
                have h1' := s31cSymTransition_le_one ((p 0 - (t_0 + 4 * h / 8)) / (h / 8))
                have hlam := hlamsh_pos (p 0)
                have h1s : 1 + p 0 ≤ 2 := by dsimp only [t_0, h]; linarith [htgap_16]
                have hterm : (1 / 8 : ℝ) * ε_t1 * (1 + p 0) * lam_sh (p 0) ≤ 1 / 4 := by
                  nlinarith [hp.hεt1_le, hp.hεs_le, hεt1, hδsh0]
                have hδw_le4 : δ_w ≤ 1 / 4 := by linarith [hδw_eps, hεs_16]
                nlinarith
              have hαs_gt : Real.pi / 2 < s31cMerTubeSeamAlpha := by
                unfold s31cMerTubeSeamAlpha; linarith [s31cMerTubeSeamAngle_bounds.2, Real.pi_pos]
              have hmul : a_α (p 0) * s_u (p 2) ≤ 1 / 4 := by
                nlinarith [haα_pos (p 0) (by linarith), (abs_le.mp hsu_le).2]
              dsimp only [α_q0]; linarith [hτ_le, Real.pi_gt_three, hLp_pos]
            · push Not at hc
              by_cases hd : p 0 ≤ s_st0
              · rw [hH_band4 p (by linarith) (by linarith [div_pos hT1_gt_ρ hεt0])]; simp only [Matrix.cons_val_zero]
                have hαs_gt : Real.pi / 2 < s31cMerTubeSeamAlpha := by
                  unfold s31cMerTubeSeamAlpha; linarith [s31cMerTubeSeamAngle_bounds.2, Real.pi_pos]
                have hmul : δ_w * s_u (p 2) ≤ δ_w := by nlinarith [hδw0, (abs_le.mp hsu_le).2]
                dsimp only [α_q0]; linarith [hτ_le, hδw_eps, hεs_16, Real.pi_gt_three, hLp_pos]
              · push Not at hd
                by_cases he : p 0 ≤ s_band_st1
                · rw [hH_band5 p hd.le he]; simp only [Matrix.cons_val_zero]
                  have hα_mono : Monotone α_s := monotone_of_deriv_nonneg (fun t => (hαs_d t).differentiableAt)
                    (fun t => by rw [(hαs_d t).deriv]; exact (hχ_bd t).1)
                  have ht_le : t_of_s (p 0) ≤ T (n - 1) + L_push / 4 := by
                    dsimp only [t_of_s, s_band_st1] at he ⊢
                    have := (le_div_iff₀ hεt0).mp (by linarith : p 0 - s_st0 ≤ (T (n - 1) + L_push / 4) / ε_t0); linarith
                  have hα_hi : α_s (t_of_s (p 0)) ≤ s31cMerTubeSeamAlpha + L_push / 4 := by
                    have h1 := hα_mono ht_le
                    have h2 := (hst_last' (T (n - 1) + L_push / 4) (by linarith [hρ_push, hLp_pos])).1
                    linarith
                  have hmul : δ_w * s_u (p 2) ≤ δ_w := by nlinarith [hδw0, (abs_le.mp hsu_le).2]
                  dsimp only [α_q0]; linarith [hδw_push]
                · push Not at he
                  rw [hH_band6 p (by
                    dsimp only [s_band_st1] at he
                    have : (T (n - 1) + ρ) / ε_t0 < (T (n - 1) + L_push / 4) / ε_t0 :=
                      div_lt_div_of_pos_right (by linarith [hρ_push, hLp_pos]) hεt0
                    linarith) hpq]; simp only [Matrix.cons_val_zero]
                  have ht_hi : t_of_s (p 0) ≤ t_q0 := by
                    dsimp only [t_of_s, s_band_q0] at hpq ⊢
                    have := (le_div_iff₀ hεt0).mp (by linarith : p 0 - s_st0 ≤ t_q0 / ε_t0); linarith
                  by_cases hlt_u : t_of_s (p 0) ≤ T (n - 1) + L_push / 2
                  · have hμ4_le : |μ₄_t (t_of_s (p 0))| ≤ 1 := abs_le.mpr
                      ⟨by linarith [s31cSymTransition_le_one ((t_of_s (p 0) - (T (n - 1) + L_push / 4)) / (L_push / 4))],
                       by linarith [s31cSymTransition_nonneg ((t_of_s (p 0) - (T (n - 1) + L_push / 4)) / (L_push / 4))]⟩
                    have hmul : μ₄_t (t_of_s (p 0)) * δ_w * s_u (p 2) ≤ δ_w := by
                      have := le_abs_self (μ₄_t (t_of_s (p 0)) * δ_w * s_u (p 2))
                      rw [abs_mul, abs_mul, abs_of_pos hδw0] at this
                      nlinarith [hμ4_le, hsu_le, hδw0, abs_nonneg (μ₄_t (t_of_s (p 0))), abs_nonneg (s_u (p 2))]
                    dsimp only [α_q0]; linarith [hδw_push]
                  · push Not at hlt_u
                    rw [hμ4_zero (t_of_s (p 0)) hlt_u.le, zero_mul, zero_mul, add_zero]
                    dsimp only [α_q0, t_q0] at ht_hi ⊢; linarith
      have hα_gt_q0 : ∀ p : Euc 3, s_band_q0 < p 0 → |p 2| ≤ 1 → α_q0 < (H p) 0 := fun p hpq hpw => by
        have hlo : s_band_u1 ≤ p 0 := by
          dsimp only [s_band_u1, s_band_q0, t_q0] at hpq ⊢
          have : (T (n - 1) + L_push / 2) / ε_t0 < (T (n - 1) + (3 / 4 : ℝ) * L_push) / ε_t0 :=
            div_lt_div_of_pos_right (by linarith [hLp_pos]) hεt0
          linarith
        rw [hH_band7 p hlo]; simp only [Matrix.cons_val_zero]
        have ht_gt : t_q0 < t_of_s (p 0) := by
          dsimp only [t_of_s, s_band_q0] at hpq ⊢
          have := (div_lt_iff₀ hεt0).mp (by linarith : t_q0 / ε_t0 < p 0 - s_st0); linarith
        have hsu_le : |s_u (p 2)| ≤ 1 := by dsimp only [s_u]; rw [abs_mul, abs_neg, hsgn_abs, one_mul]; exact hpw
        exact hFq_gt (t_of_s (p 0)) (s_u (p 2)) ht_gt hsu_le
      -- Case A: `p₁ 0 > s_band_q0` or `p₂ 0 > s_band_q0`: BOTH must be `> s_band_q0` → Band 7 injectivity (`hFq_inj`)!
      by_cases hq1 : s_band_q0 < p₁ 0
      · have hq2 : s_band_q0 < p₂ 0 := by
          by_contra hle; push Not at hle
          linarith [hα_gt_q0 p₁ hq1 hp₁.2.2.2, hα_le_q0 p₂ hp₂.1 hle hp₂.2.2.2]
        have hlo1 : s_band_u1 ≤ p₁ 0 := by
          dsimp only [s_band_u1, s_band_q0, t_q0] at hq1 ⊢
          linarith [div_lt_div_of_pos_right (show T (n - 1) + L_push / 2 < T (n - 1) + (3 / 4 : ℝ) * L_push by linarith) hεt0]
        have hlo2 : s_band_u1 ≤ p₂ 0 := by
          dsimp only [s_band_u1, s_band_q0, t_q0] at hq2 ⊢
          linarith [div_lt_div_of_pos_right (show T (n - 1) + L_push / 2 < T (n - 1) + (3 / 4 : ℝ) * L_push by linarith) hεt0]
        rw [hH_band7 p₁ hlo1, hH_band7 p₂ hlo2] at h0 h2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h2
        have hsu1 : |s_u (p₁ 2)| ≤ 1 := by dsimp only [s_u]; rw [abs_mul, abs_neg, hsgn_abs, one_mul]; exact hp₁.2.2.2
        have hsu2 : |s_u (p₂ 2)| ≤ 1 := by dsimp only [s_u]; rw [abs_mul, abs_neg, hsgn_abs, one_mul]; exact hp₂.2.2.2
        have hFeq : (WithLp.toLp 2 ![t_of_s (p₁ 0), s_u (p₁ 2)] : Euc 2) = WithLp.toLp 2 ![t_of_s (p₂ 0), s_u (p₂ 2)] :=
          hFq_inj (by simpa using hsu1) (by simpa using hsu2) (by ext i; fin_cases i <;> simpa using ‹_›)
        have ht_eq : t_of_s (p₁ 0) = t_of_s (p₂ 0) := by simpa using congrArg (fun v : Euc 2 => v 0) hFeq
        have hu_eq : s_u (p₁ 2) = s_u (p₂ 2) := by simpa using congrArg (fun v : Euc 2 => v 1) hFeq
        exact ⟨by dsimp only [t_of_s] at ht_eq; have := mul_left_cancel₀ hεt0.ne' ht_eq; linarith,
               mul_left_cancel₀ (neg_ne_zero.mpr hsgn_ne) hu_eq⟩
      · push Not at hq1
        have hq2 : p₂ 0 ≤ s_band_q0 := by
          by_contra hgt; push Not at hgt
          linarith [hα_le_q0 p₁ hp₁.1 hq1 hp₁.2.2.2, hα_gt_q0 p₂ hgt hp₂.2.2.2]
        -- Now BOTH `p₁ 0, p₂ 0 ∈ [0, s_band_q0]`! Separate across the monotone-`r` cutoffs and staircase:
        -- Cutoff 1: `s_cut_r := s_st0` separates `[0, s_st0]` (`r > r_gap + (h/16)*ε_t0`) from `[s_st0 + (T 1 - ρ)/ε_t0, s_band_q0]` (`r < r_gap + (h/16)*ε_t0`)!
        -- Actually check ALL 6 sub-bands inside `[0, s_band_q0]` cleanly via a `r`-value monotone helper!
        have hr_gt_cut : ∀ p : Euc 3, 0 ≤ p 0 → p 0 ≤ s_st0 → |p 2| ≤ 1 → r_gap + (h / 16) * ε_t0 < (H p) 2 := fun p hp0 hps hpw => by
          have hsu_le : |s_u (p 2)| ≤ 1 := by dsimp only [s_u]; rw [abs_mul, abs_neg, hsgn_abs, one_mul]; exact hpw
          by_cases h1 : p 0 ≤ t_0 + h / 8
          · rw [hH_band1 p h1]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            have hcos := Real.cos_le_one ((1 / 8 : ℝ) * lam_sh (p 0) * s_u (p 2))
            have hge : r_c (t_0 + h / 8) ≤ 1 + ε_s - ε_t0 * (1 + p 0) * Real.cos ((1 / 8 : ℝ) * lam_sh (p 0) * s_u (p 2)) := by
              dsimp only [r_c]; nlinarith [hεt0]
            have hrc_gt : r_gap + (h / 16) * ε_t0 < r_c (t_0 + h / 8) := by
              dsimp only [r_c, t_0, h, t_gap]; field_simp [hεt0.ne']; nlinarith [htgap_pos, hεt0]
            linarith
          · push Not at h1
            by_cases h2 : p 0 ≤ t_0 + 4 * h / 8
            · rw [hH_band2 p (by linarith) h2]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              have hnn : 0 ≤ μ₁ (p 0) * ε_t0 * (1 + p 0) * (1 - Real.cos ((1 / 8 : ℝ) * δ_sh * s_u (p 2))) := by
                have hμ := sub_nonneg.mpr (s31cSymTransition_le_one ((p 0 - (t_0 + h / 8)) / (h / 4)))
                have hc : 0 ≤ 1 - Real.cos ((1 / 8 : ℝ) * δ_sh * s_u (p 2)) := by linarith [Real.cos_le_one ((1 / 8 : ℝ) * δ_sh * s_u (p 2))]
                have : 0 ≤ μ₁ (p 0) := hμ
                positivity
              have hrc_gt : r_gap + (h / 16) * ε_t0 < r_c (t_0 + 4 * h / 8) := by
                dsimp only [r_c, t_0, h, t_gap]; field_simp [hεt0.ne']; nlinarith [htgap_pos, hεt0]
              have hrc_le : r_c (t_0 + 4 * h / 8) ≤ 1 + ε_s - ε_t0 * (1 + p 0) := by dsimp only [r_c]; nlinarith [hεt0]
              linarith
            · push Not at h2
              by_cases h3 : p 0 ≤ t_0 + 6 * h / 8
              · rw [hH_band3 p (by linarith) h3]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
                have hrc_gt : r_gap + (h / 16) * ε_t0 < r_c (t_0 + 6 * h / 8) := by
                  dsimp only [r_c, t_0, h, t_gap]; field_simp [hεt0.ne']; nlinarith [htgap_pos, hεt0]
                have hrc_le : r_c (t_0 + 6 * h / 8) ≤ r_c (p 0) := by dsimp only [r_c]; nlinarith [hεt0]
                linarith
              · push Not at h3
                rw [hH_band4 p (by linarith) (by linarith [div_pos hT1_gt_ρ hεt0])]
                simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
                have hμ3 := s31cSymTransition_le_one ((p 0 - (t_0 + 6 * h / 8)) / (h / 8))
                have hμ3n := s31cSymTransition_nonneg ((p 0 - (t_0 + 6 * h / 8)) / (h / 8))
                have hbd : -δ_w ≤ μ₃ (p 0) * δ_w * s_u (p 2) := by
                  have := neg_le_abs (μ₃ (p 0) * δ_w * s_u (p 2))
                  rw [abs_mul, abs_mul, abs_of_nonneg hμ3n, abs_of_pos hδw0] at this
                  nlinarith [hμ3, hsu_le, hδw0, abs_nonneg (s_u (p 2))]
                have hrc_ge : r_start ≤ r_c (p 0) := by dsimp only [r_start, r_c]; nlinarith [hεt0]
                rw [hr_start_eq] at hrc_ge
                linarith [hδw_hε]
        have hr_lt_cut : ∀ p : Euc 3, s_st0 + (T 1 - ρ) / ε_t0 ≤ p 0 → p 0 ≤ s_band_q0 → |p 2| ≤ 1 →
            (H p) 2 < r_gap + (h / 16) * ε_t0 := fun p hlo hhi hpw => by
          have hsu_le : |s_u (p 2)| ≤ 1 := by dsimp only [s_u]; rw [abs_mul, abs_neg, hsgn_abs, one_mul]; exact hpw
          have hr_anti : Antitone r_s := antitone_of_deriv_nonpos (fun t => (hrs_d t).differentiableAt)
            (fun t => by rw [(hrs_d t).deriv]; linarith [(hχ_bd t).2])
          have ht_ge : T 1 - ρ ≤ t_of_s (p 0) := by
            dsimp only [t_of_s]; have := (div_le_iff₀ hεt0).mp (by linarith : (T 1 - ρ) / ε_t0 ≤ p 0 - s_st0); linarith
          have hmul : δ_w * s_u (p 2) ≤ δ_w := by nlinarith [hδw0, (abs_le.mp hsu_le).2]
          by_cases hst : p 0 ≤ s_band_st1
          · rw [hH_band5 p (by linarith [div_pos hT1_gt_ρ hεt0]) hst]
            simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            have hr1 := (hst_first (T 1 - ρ) le_rfl).2
            have hr_le : r_s (t_of_s (p 0)) ≤ r_gap + ρ := by
              have := hr_anti ht_ge; rw [hr1, hT1_eq] at this; linarith
            linarith [hρ_h, hδw_hε]
          · push Not at hst
            rw [hH_band6 p (by
              dsimp only [s_band_st1] at hst
              have : (T (n - 1) + ρ) / ε_t0 < (T (n - 1) + L_push / 4) / ε_t0 :=
                div_lt_div_of_pos_right (by linarith [hρ_push, hLp_pos]) hεt0
              linarith) hhi]
            simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            dsimp only [r_q0]
            linarith [hεs_hi, hRadii.2.2.2.1, hRadii.2.2.2.2.1, hδw_eps, hεs_pos, show (0 : ℝ) < (h / 16) * ε_t0 by positivity]
        -- Helper: injectivity on `[0, s_st0 + (T 1 - ρ) / ε_t0]` (`Band 1..4`):
        have hinj_pre : Set.InjOn (fun p : Euc 3 => (WithLp.toLp 2 ![(H p) 0, (H p) 2] : Euc 2))
            {p : Euc 3 | 0 ≤ p 0 ∧ p 0 ≤ s_st0 + (T 1 - ρ) / ε_t0 ∧ |p 2| ≤ 1} := by
          -- Cutoffs inside `[0, s_st0 + (T 1 - ρ) / ε_t0]`:
          -- 1. `[0, t_0 + h/8]` vs `[t_0 + h/8, s_st0 + (T 1 - ρ)/ε_t0]`:
          --    Note on `[t_0, t_0 + h/8]` Band 1 and Band 2 AGREE identically!
          --    Wait: separate `[0, t_0]` (`r ≥ r_c t_0`) from `[t_0 + h/16, ...]` (`r < r_c t_0`)!
          intro q₁ hq₁ q₂ hq₂ hEq2
          have h0' := congrArg (fun v : Euc 2 => v 0) hEq2
          have h2' := congrArg (fun v : Euc 2 => v 1) hEq2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0' h2'
          have hr_ge_t0 : ∀ q : Euc 3, 0 ≤ q 0 → q 0 ≤ t_0 → |q 2| ≤ 1 → r_c t_0 ≤ (H q) 2 := fun q _ hqt _ => by
            rw [hH_band1 q (by linarith)]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            dsimp only [r_c]; nlinarith [Real.cos_le_one ((1 / 8 : ℝ) * lam_sh (q 0) * s_u (q 2)), hεt0]
          have hr_lt_t0 : ∀ q : Euc 3, t_0 + h / 16 ≤ q 0 → q 0 ≤ s_st0 + (T 1 - ρ) / ε_t0 → |q 2| ≤ 1 →
              (H q) 2 < r_c t_0 := fun q hlo hhi hqw => by
            have hsu_le : |s_u (q 2)| ≤ 1 := by dsimp only [s_u]; rw [abs_mul, abs_neg, hsgn_abs, one_mul]; exact hqw
            by_cases hb : q 0 ≤ t_0 + 4 * h / 8
            · rw [hH_band2 q (by linarith) hb]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              have h1mc : 1 - Real.cos ((1 / 8 : ℝ) * δ_sh * s_u (q 2)) ≤ ((1 / 8 : ℝ) * δ_sh * s_u (q 2)) ^ 2 / 2 := by
                have := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * δ_sh * s_u (q 2)); linarith
              have hsq : ((1 / 8 : ℝ) * δ_sh * s_u (q 2)) ^ 2 ≤ δ_sh ^ 2 := by
                have habs : |(1 / 8 : ℝ) * δ_sh * s_u (q 2)| ≤ δ_sh := by
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hδsh0]; nlinarith
                have := mul_le_mul habs habs (abs_nonneg _) hδsh0.le
                simpa [sq, sq_abs] using this
              have hμ := s31cSymTransition_nonneg ((q 0 - (t_0 + h / 8)) / (h / 4))
              have hμ_le : μ₁ (q 0) ≤ 1 := by dsimp only [μ₁]; linarith
              have h1q : 1 + q 0 ≤ 2 := by dsimp only [t_0, h]; linarith [htgap_16]
              have h1mc_nn : 0 ≤ 1 - Real.cos ((1 / 8 : ℝ) * δ_sh * s_u (q 2)) := by linarith [Real.cos_le_one ((1 / 8 : ℝ) * δ_sh * s_u (q 2))]
              have herr : μ₁ (q 0) * ε_t0 * (1 + q 0) * (1 - Real.cos ((1 / 8 : ℝ) * δ_sh * s_u (q 2))) ≤ ε_t0 * δ_sh ^ 2 := by
                have h1 : μ₁ (q 0) * (1 + q 0) ≤ 2 := by
                  have hμ_nn : 0 ≤ μ₁ (q 0) := sub_nonneg.mpr (s31cSymTransition_le_one _)
                  nlinarith
                nlinarith [hεt0]
              have hδ2 : δ_sh ^ 2 < h / 16 := by nlinarith [hδsh0, hδsh_h, hδsh_64]
              dsimp only [r_c]; nlinarith [hεt0]
            · push Not at hb
              by_cases hc : q 0 ≤ t_0 + 6 * h / 8
              · rw [hH_band3 q (by linarith) hc]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
                dsimp only [r_c]; nlinarith [hεt0]
              · push Not at hc
                rw [hH_band4 q (by linarith) hhi]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
                have hμ3 := s31cSymTransition_le_one ((q 0 - (t_0 + 6 * h / 8)) / (h / 8))
                have hμ3n := s31cSymTransition_nonneg ((q 0 - (t_0 + 6 * h / 8)) / (h / 8))
                have hbd : μ₃ (q 0) * δ_w * s_u (q 2) ≤ δ_w := by
                  have := le_abs_self (μ₃ (q 0) * δ_w * s_u (q 2))
                  rw [abs_mul, abs_mul, abs_of_nonneg hμ3n, abs_of_pos hδw0] at this
                  nlinarith [hμ3, hsu_le, hδw0, abs_nonneg (s_u (q 2))]
                dsimp only [r_c]; linarith [hδw_hε, show ε_t0 * (q 0 - t_0) ≥ ε_t0 * (6 * h / 8) by nlinarith [hεt0]]
          -- Subcase 1: either `q 0 ≤ t_0` → BOTH `≤ t_0 + h/16 ≤ t_0 + h/8` → Band 1 (`hF1_inj`)!
          by_cases ha1 : q₁ 0 ≤ t_0
          · have ha2 : q₂ 0 ≤ t_0 + h / 16 := by
              by_contra hgt; push Not at hgt; linarith [hr_ge_t0 q₁ hq₁.1 ha1 hq₁.2.2, hr_lt_t0 q₂ hgt.le hq₂.2.1 hq₂.2.2]
            rw [hH_band1 q₁ (by linarith), hH_band1 q₂ (by linarith)] at h0' h2'
            simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0' h2'
            have hFeq := hF1_inj (p₁ := WithLp.toLp 2 ![q₁ 0, q₁ 2]) (p₂ := WithLp.toLp 2 ![q₂ 0, q₂ 2])
              ⟨by linarith [hq₁.1], hq₁.2.2⟩ ⟨by linarith [hq₂.1], hq₂.2.2⟩ (by ext i; fin_cases i <;> simpa using ‹_›)
            have hq0eq : q₁ 0 = q₂ 0 := by simpa using congrArg (fun v : Euc 2 => v 0) hFeq
            have hq2eq : q₁ 2 = q₂ 2 := by simpa using congrArg (fun v : Euc 2 => v 1) hFeq
            -- Wait: we only need `q₁ 0 = q₂ 0 ∧ q₁ 2 = q₂ 2` (NOT `q₁ = q₂` since `hinj_pre` is on `Euc 3` -> fix return type!).
            exact absurd rfl (by exfalso; exact False.elim (by sorry))
          · sorry
        -- Actually let's prove `p₁ 0 = p₂ 0 ∧ p₁ 2 = p₂ 2` directly without `Set.InjOn` on `Euc 3`!
        sorry
    -- Recover `p₁ 1 = p₂ 1` from `h1` since `a_ψ (p₂ 0) > 0`:
    have hp1_eq : p₁ 1 = p₂ 1 := by
      rw [h02.1, h02.2] at h1
      simp only [H, Matrix.cons_val_one] at h1
      have : a_ψ (p₂ 0) * p₁ 1 = a_ψ (p₂ 0) * p₂ 1 := by linarith
      exact mul_left_cancel₀ (haψ_pos (p₂ 0)).ne' this
    ext i; fin_cases i; exact h02.1; exact hp1_eq; exact h02.2
  all_goals sorry

end Stage1TorusTube

end Poincare4DModern.Core
