import Poincare4DModern.Core.BKKPR17_18SymContractRoof4D

/-!
# BKKPR Ch. 17: Top Collar & Full Smooth Symmetric Contraction (`BKKPR17_18SymContractAssemble4D`)

Completes the full 4D smooth symmetric contraction of a punctured-torus handle and an arbitrary
positive-genus `SmoothModelSurfaceStage4D b` using BOTH dual caps `C_A j` and `C_B j`:

1. **Part 1 (`topChartPsi`, `exists_topCollar_radius`, `torusRoofCapB4D`)**:
   - Local chart pullback `topChartPsi ε` around `(1/8, 0)` matching
     `torusLocalChart4D (topChartPsi ε w, v) = torusPolar4D (-(mobiusPants2D (conjEps2D ε ((1/8, 0) + w))), v)`
     with exact differential `16 • orthEps2DCLM ε` at `0`.
   - Top Taylor linearization collar (`g_rev_ext`) attaching onto `archCapVertTube4D` via
     `attachSmoothAnnulus4D` to produce `torusRoofCapB4D` matching
     `S.torusMap j (F_base (affDisc4D (1/8, 0) r_B (u, symCs • v)))` and preserving
     `SymTorusInvariant R_tube`.
2. **Part 2 (`contractPuncturedTorusSym`, `symmetricContractSurfaceStage`)**:
   - Single `m = 3` call to `glueCapsIntoPuncturedBase4D` gluing `D_A^-`, `D_A^+`, and
     `torusRoofCapB4D` into `F_base_thin = F_base ∘ thinNormalMap4D symCs (1/2)`, then gluing
     all `g` contracted handles into `S.baseMap` to yield `C : SmoothCap4D b` fixing an outer
     collar identically and preserving `SymTorusInvariant (R_tube j)` in every handle's `W_tor j`!
-/

noncomputable section

open scoped Topology Manifold ContDiff
open Set Filter Metric

namespace Poincare4DModern.Core

/-! ## Part 1 — Top Collar Chart (`topChartPsi`), `exists_topCollar_radius` & `torusRoofCapB4D` -/

section TopCollarAndRoofCapB

lemma conjEps2D_norm_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    ‖conjEps2D ε u‖ = ‖u‖ := by
  have hsq : ‖conjEps2D ε u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
    simp only [conjEps2D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hε with rfl | rfl <;> ring
  nlinarith only [hsq, norm_nonneg (conjEps2D ε u), norm_nonneg u]

lemma conjEps2D_invol {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    conjEps2D ε (conjEps2D ε u) = u := by
  ext i; fin_cases i
  · simp [conjEps2D]
  · rcases hε with rfl | rfl <;> simp [conjEps2D]

lemma contDiff_conjEps2D (ε : ℝ) : ContDiff ℝ ∞ (conjEps2D ε) := by
  unfold conjEps2D
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

/-- Center `(1/8, 0)` of the `B`-side puncture inside the pair-of-pants disc `P_pants`. -/
def pantsBBaseCenter : Euc2 := WithLp.toLp 2 ![(1 / 8 : ℝ), 0]

/-- Pair-of-pants image `z(w) = -(mobiusPants2D (conjEps2D ε ((1/8, 0) + w)))` centered at `torusAntiE0 = (-1, 0)`. -/
def topPantsZ (ε : ℝ) (w : Euc2) : Euc2 :=
  -(mobiusPants2D (conjEps2D ε (pantsBBaseCenter + w)))

/-- Local chart pullback `topChartPsi ε w = (arcsin(-(z₁ / ‖z‖)), arcsin((‖z‖ - 1) √(1 - (‖z‖ - 1)²/4)))`
satisfying `torusLocalChart4D (topChartPsi ε w, v) = torusPolar4D (topPantsZ ε w, v)` on `ball 0 (1/64)`. -/
def topChartPsi (ε : ℝ) (w : Euc2) : Euc2 :=
  let z := topPantsZ ε w
  WithLp.toLp 2 ![Real.arcsin (-(z 1 / ‖z‖)),
    Real.arcsin ((‖z‖ - 1) * Real.sqrt (1 - (‖z‖ - 1) ^ 2 / 4))]

lemma topPantsZ_zero (ε : ℝ) : topPantsZ ε 0 = torusAntiE0 := by
  ext i; fin_cases i <;> simp [topPantsZ, mobiusPants2D, conjEps2D, pantsBBaseCenter, torusAntiE0] <;> norm_num

lemma topChartPsi_zero (ε : ℝ) : topChartPsi ε 0 = 0 := by
  have hz : topPantsZ ε 0 = torusAntiE0 := topPantsZ_zero ε
  have hn : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  unfold topChartPsi; dsimp only; rw [hz, hn]
  ext i; fin_cases i <;> simp [torusAntiE0]

lemma topPantsZ_bounds {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {w : Euc2} (hw : ‖w‖ < 1 / 64) :
    pantsBBaseCenter + w ≠ 0 ∧
    conjEps2D ε (pantsBBaseCenter + w) ≠ 0 ∧
    1 / 2 ≤ ‖topPantsZ ε w‖ ∧
    ‖topPantsZ ε w‖ ≤ 3 / 2 ∧
    topPantsZ ε w 0 < -(1 / 4 : ℝ) ∧
    |topPantsZ ε w 1 / ‖topPantsZ ε w‖| < 3 / 4 ∧
    |(‖topPantsZ ε w‖ - 1) * Real.sqrt (1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4)| < 3 / 4 := by
  have hw0 : |w 0| < 1 / 64 := lt_of_le_of_lt
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (0 : Fin 2)) hw
  have hw1 : |w 1| < 1 / 64 := lt_of_le_of_lt
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (1 : Fin 2)) hw
  set x : ℝ := 1 / 8 + w 0
  set y : ℝ := ε * w 1
  have hx_lo : 7 / 64 < x := by dsimp [x]; linarith only [(abs_lt.mp hw0).1]
  have hx_hi : x < 9 / 64 := by dsimp [x]; linarith only [(abs_lt.mp hw0).2]
  have hy_abs : |y| < 1 / 64 := by
    dsimp [y]; rw [abs_mul]; rcases hε with rfl | rfl <;> simpa using hw1
  have hce_eq : conjEps2D ε (pantsBBaseCenter + w) = WithLp.toLp 2 ![x, y] := by
    ext i; fin_cases i <;> simp [conjEps2D, pantsBBaseCenter, x, y]
  have hne_pw : pantsBBaseCenter + w ≠ 0 := fun h => by
    have h0 := congrArg (fun u : Euc2 => u 0) h
    simp only [PiLp.add_apply, pantsBBaseCenter, Matrix.cons_val_zero, PiLp.zero_apply] at h0
    linarith only [h0, (abs_lt.mp hw0).1]
  have hne_ce : conjEps2D ε (pantsBBaseCenter + w) ≠ 0 := by
    rwa [← norm_pos_iff, conjEps2D_norm_eq hε, norm_pos_iff]
  have hd_lo : 49 / 1024 < 4 * (x ^ 2 + y ^ 2) := by nlinarith only [hx_lo, sq_nonneg y]
  have hd_hi : 4 * (x ^ 2 + y ^ 2) < 82 / 1024 := by
    have hy2 : y ^ 2 < (1 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hy_abs, abs_nonneg y]
    nlinarith only [hx_lo, hx_hi, hy2]
  have hce_neg : 1 / 6 ≤ ‖conjEps2D ε (pantsBBaseCenter + w) - pantsHoleNeg‖ := by
    have h0 : |(conjEps2D ε (pantsBBaseCenter + w) - pantsHoleNeg) 0| ≤
        ‖conjEps2D ε (pantsBBaseCenter + w) - pantsHoleNeg‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (conjEps2D ε (pantsBBaseCenter + w) - pantsHoleNeg) (0 : Fin 2)
    have hv0 : (conjEps2D ε (pantsBBaseCenter + w) - pantsHoleNeg) 0 = x - 1 / 3 := by
      rw [PiLp.sub_apply, hce_eq]; simp [pantsHoleNeg]
    rw [hv0] at h0; linarith only [(abs_le.mp h0).1, hx_hi]
  have hce_pos : 3 / 10 ≤ ‖conjEps2D ε (pantsBBaseCenter + w) - pantsHolePos32‖ := by
    have h0 : |(conjEps2D ε (pantsBBaseCenter + w) - pantsHolePos32) 0| ≤
        ‖conjEps2D ε (pantsBBaseCenter + w) - pantsHolePos32‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (conjEps2D ε (pantsBBaseCenter + w) - pantsHolePos32) (0 : Fin 2)
    have hv0 : (conjEps2D ε (pantsBBaseCenter + w) - pantsHolePos32) 0 = x + 1 / 5 := by
      rw [PiLp.sub_apply, hce_eq]; simp [pantsHolePos32]
    rw [hv0] at h0; linarith only [(abs_le.mp h0).2, hx_lo]
  have hz_lo : 1 / 2 ≤ ‖topPantsZ ε w‖ := by
    unfold topPantsZ; rw [norm_neg]; exact (mobiusPants2D_norm_ge_half_iff hne_ce).mpr hce_neg
  have hz_hi : ‖topPantsZ ε w‖ ≤ 3 / 2 := by
    unfold topPantsZ; rw [norm_neg]; exact (mobiusPants2D_norm_le_three_halves_iff hne_ce).mpr hce_pos
  have hz0_eq : topPantsZ ε w 0 = 1 - x / (4 * (x ^ 2 + y ^ 2)) := by
    unfold topPantsZ mobiusPants2D; rw [hce_eq]; simp; ring
  have hz1_eq : topPantsZ ε w 1 = y / (4 * (x ^ 2 + y ^ 2)) := by
    unfold topPantsZ mobiusPants2D; rw [hce_eq]; simp; ring
  have hz0_lt : topPantsZ ε w 0 < -(1 / 4 : ℝ) := by
    rw [hz0_eq]
    have hdiv : (5 / 4 : ℝ) < x / (4 * (x ^ 2 + y ^ 2)) := by
      rw [lt_div_iff₀ (by linarith only [hd_lo])]; nlinarith only [hx_lo, hd_hi]
    linarith only [hdiv]
  have hz1_div : |topPantsZ ε w 1 / ‖topPantsZ ε w‖| < 3 / 4 := by
    have hden_pos : 0 < 4 * (x ^ 2 + y ^ 2) := by linarith only [hd_lo]
    have hzn_pos : 0 < ‖topPantsZ ε w‖ := by linarith only [hz_lo]
    rw [hz1_eq, abs_div, abs_div, abs_of_pos hden_pos, abs_of_pos hzn_pos]
    have h1 : |y| / (4 * (x ^ 2 + y ^ 2)) < 16 / 49 := by
      rw [div_lt_iff₀ hden_pos]; nlinarith only [hy_abs, hd_lo]
    rw [div_lt_iff₀ hzn_pos]; nlinarith only [h1, hz_lo]
  have hch_lt : |(‖topPantsZ ε w‖ - 1) * Real.sqrt (1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4)| < 3 / 4 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have habs : |‖topPantsZ ε w‖ - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hz_lo], by linarith only [hz_hi]⟩
    have hsq1 : Real.sqrt (1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4) ≤ 1 := by
      calc Real.sqrt (1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4) ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt (by linarith only [sq_nonneg (‖topPantsZ ε w‖ - 1)])
        _ = 1 := Real.sqrt_one
    nlinarith only [habs, hsq1, abs_nonneg (‖topPantsZ ε w‖ - 1), Real.sqrt_nonneg (1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4)]
  exact ⟨hne_pw, hne_ce, hz_lo, hz_hi, hz0_lt, hz1_div, hch_lt⟩

lemma contDiffOn_topPantsZ {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ContDiffOn ℝ ∞ (topPantsZ ε) (Metric.ball (0 : Euc2) (1 / 64)) := by
  have h1 : ContDiff ℝ ∞ (fun w : Euc2 => conjEps2D ε (pantsBBaseCenter + w)) :=
    (contDiff_conjEps2D ε).comp (contDiff_const.add contDiff_id)
  exact (contDiffOn_mobiusPants2D.comp h1.contDiffOn fun w hw =>
    (topPantsZ_bounds hε (mem_ball_zero_iff.mp hw)).2.1).neg

lemma contDiffOn_topChartPsi {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ContDiffOn ℝ ∞ (topChartPsi ε) (Metric.ball (0 : Euc2) (1 / 64)) := by
  let U : Set Euc2 := Metric.ball (0 : Euc2) (1 / 64)
  have hz_cd : ContDiffOn ℝ ∞ (topPantsZ ε) U := contDiffOn_topPantsZ hε
  have hzn : ContDiffOn ℝ ∞ (fun w => ‖topPantsZ ε w‖) U :=
    hz_cd.norm ℝ fun w hw => norm_ne_zero_iff.mp (by linarith only [(topPantsZ_bounds hε (mem_ball_zero_iff.mp hw)).2.2.1])
  have hz1 : ContDiffOn ℝ ∞ (fun w => topPantsZ ε w 1) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hz_cd
  have harg0 : ContDiffOn ℝ ∞ (fun w => -(topPantsZ ε w 1 / ‖topPantsZ ε w‖)) U :=
    (hz1.div hzn fun w hw => by linarith only [(topPantsZ_bounds hε (mem_ball_zero_iff.mp hw)).2.2.1]).neg
  have hrad : ContDiffOn ℝ ∞ (fun w => 1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4) U :=
    contDiffOn_const.sub (((hzn.sub contDiffOn_const).pow 2).div_const 4)
  have harg1 : ContDiffOn ℝ ∞ (fun w => (‖topPantsZ ε w‖ - 1) * Real.sqrt (1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4)) U :=
    (hzn.sub contDiffOn_const).mul (hrad.sqrt fun w hw => by
      have hb := topPantsZ_bounds hε (mem_ball_zero_iff.mp hw)
      have habs : |‖topPantsZ ε w‖ - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2.1]⟩
      have hsq : (‖topPantsZ ε w‖ - 1) ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith only [habs, abs_nonneg (‖topPantsZ ε w‖ - 1)]
      linarith only [hsq])
  have harcsin_cd : ∀ {f : Euc2 → ℝ}, ContDiffOn ℝ ∞ f U → (∀ w ∈ U, |f w| < 1) →
      ContDiffOn ℝ ∞ (fun w => Real.arcsin (f w)) U := fun {f} hf hlt w hw => by
    have hcd_a : ContDiffAt ℝ ∞ Real.arcsin (f w) := by
      have hopen : IsOpen (({(-1 : ℝ), 1} : Set ℝ)ᶜ) :=
        ((isClosed_singleton (x := (-1 : ℝ))).union isClosed_singleton).isOpen_compl
      have hmem : f w ∈ (({(-1 : ℝ), 1} : Set ℝ)ᶜ) := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨by linarith only [(abs_lt.mp (hlt w hw)).1], by linarith only [(abs_lt.mp (hlt w hw)).2]⟩
      exact Real.contDiffOn_arcsin.contDiffAt (hopen.mem_nhds hmem)
    exact (hcd_a.comp w (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hw))).contDiffWithinAt
  have hpi : ContDiffOn ℝ ∞ (fun w => fun i : Fin 2 =>
      ![Real.arcsin (-(topPantsZ ε w 1 / ‖topPantsZ ε w‖)),
        Real.arcsin ((‖topPantsZ ε w‖ - 1) * Real.sqrt (1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4))] i) U := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact harcsin_cd harg0 fun w hw => by
        rw [abs_neg]; linarith only [(topPantsZ_bounds hε (mem_ball_zero_iff.mp hw)).2.2.2.2.2.1]
    · exact harcsin_cd harg1 fun w hw => by
        linarith only [(topPantsZ_bounds hε (mem_ball_zero_iff.mp hw)).2.2.2.2.2.2]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

/-- Exact differential of `topChartPsi ε` at `0`: `fderiv ℝ (topChartPsi ε) 0 = 16 • orthEps2DCLM ε`! -/
lemma hasFDerivAt_topChartPsi_zero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    HasFDerivAt (topChartPsi ε) ((16 : ℝ) • orthEps2DCLM ε) 0 := by
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hx : HasFDerivAt (fun w : Euc2 => 1 / 8 + w 0) p0 0 := p0.hasFDerivAt.const_add (1 / 8 : ℝ)
  have hy : HasFDerivAt (fun w : Euc2 => ε * w 1) (ε • p1) 0 := p1.hasFDerivAt.const_mul ε
  have hd : HasFDerivAt (fun w : Euc2 => 4 * ((1 / 8 + w 0) ^ 2 + (ε * w 1) ^ 2)) p0 0 := by
    have h1 := ((hx.pow 2).add (hy.pow 2)).const_mul (4 : ℝ)
    refine h1.congr_fderiv ?_
    ext v; simp [p0, p1]; ring
  have hd0 : 4 * ((1 / 8 + (0 : Euc2) 0) ^ 2 + (ε * (0 : Euc2) 1) ^ 2) = 1 / 16 := by simp; norm_num
  have hd_inv : HasFDerivAt (fun w : Euc2 => (4 * ((1 / 8 + w 0) ^ 2 + (ε * w 1) ^ 2))⁻¹) ((-(256 : ℝ)) • p0) 0 := by
    have h := (hasDerivAt_inv (by rw [hd0]; norm_num : (4 * ((1 / 8 + (0 : Euc2) 0) ^ 2 + (ε * (0 : Euc2) 1) ^ 2)) ≠ 0)).hasFDerivAt.comp (0 : Euc2) hd
    refine h.congr_fderiv ?_; ext v; simp [hd0, p0]; ring
  have hz0 : HasFDerivAt (fun w : Euc2 => topPantsZ ε w 0) ((16 : ℝ) • p0) 0 := by
    have hEq : (fun w : Euc2 => topPantsZ ε w 0) =
        fun w => 1 - (1 / 8 + w 0) * (4 * ((1 / 8 + w 0) ^ 2 + (ε * w 1) ^ 2))⁻¹ := by
      funext w; unfold topPantsZ mobiusPants2D conjEps2D pantsBBaseCenter; simp [div_eq_mul_inv]; ring
    rw [hEq]
    have hq := (hx.mul hd_inv).const_sub (1 : ℝ)
    refine hq.congr_fderiv ?_
    ext v; simp [hd0, p0]; ring
  have hz1 : HasFDerivAt (fun w : Euc2 => topPantsZ ε w 1) ((16 * ε) • p1) 0 := by
    have hEq : (fun w : Euc2 => topPantsZ ε w 1) =
        fun w => (ε * w 1) * (4 * ((1 / 8 + w 0) ^ 2 + (ε * w 1) ^ 2))⁻¹ := by
      funext w; unfold topPantsZ mobiusPants2D conjEps2D pantsBBaseCenter; simp [div_eq_mul_inv]
    rw [hEq]
    have hq := hy.mul hd_inv
    refine hq.congr_fderiv ?_
    ext v; simp [hd0, p1]; ring
  have hzn_sq : HasFDerivAt (fun w : Euc2 => ‖topPantsZ ε w‖ ^ 2) ((-(32 : ℝ)) • p0) 0 := by
    have hEq : (fun w : Euc2 => ‖topPantsZ ε w‖ ^ 2) = fun w => topPantsZ ε w 0 ^ 2 + topPantsZ ε w 1 ^ 2 :=
      funext fun w => euc2_norm_sq_expand _
    rw [hEq]
    have h := (hz0.pow 2).add (hz1.pow 2)
    refine h.congr_fderiv ?_
    ext v; simp [topPantsZ_zero, torusAntiE0, p0, p1]; ring
  have hzn : HasFDerivAt (fun w : Euc2 => ‖topPantsZ ε w‖) ((-(16 : ℝ)) • p0) 0 := by
    have hn0 : ‖topPantsZ ε 0‖ = 1 := by
      rw [topPantsZ_zero]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hsq := (Real.hasDerivAt_sqrt (by rw [hn0]; norm_num : ‖topPantsZ ε 0‖ ^ 2 ≠ 0)).hasFDerivAt.comp (0 : Euc2) hzn_sq
    refine (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => (Real.sqrt_sq (norm_nonneg _)).symm)).congr_fderiv ?_
    ext v; simp [hn0, p0]; ring
  have hα_arg : HasFDerivAt (fun w : Euc2 => -(topPantsZ ε w 1 / ‖topPantsZ ε w‖)) ((-(16 * ε)) • p1) 0 := by
    have hn0 : ‖topPantsZ ε 0‖ = 1 := by
      rw [topPantsZ_zero]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hzn_inv : HasFDerivAt (fun w : Euc2 => ‖topPantsZ ε w‖⁻¹) ((16 : ℝ) • p0) 0 := by
      have h := (hasDerivAt_inv (by rw [hn0]; norm_num : ‖topPantsZ ε 0‖ ≠ 0)).hasFDerivAt.comp (0 : Euc2) hzn
      refine h.congr_fderiv ?_; ext v; simp [hn0, p0]
    have hEq : (fun w : Euc2 => -(topPantsZ ε w 1 / ‖topPantsZ ε w‖)) =
        fun w => -(topPantsZ ε w 1 * ‖topPantsZ ε w‖⁻¹) := by funext w; rw [div_eq_mul_inv]
    rw [hEq]
    have hq := (hz1.mul hzn_inv).neg
    refine hq.congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hn0]; simp [topPantsZ_zero, torusAntiE0, p1]
  have hβ_arg : HasFDerivAt (fun w : Euc2 => (‖topPantsZ ε w‖ - 1) * Real.sqrt (1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4))
      ((-(16 : ℝ)) • p0) 0 := by
    have hn0 : ‖topPantsZ ε 0‖ = 1 := by
      rw [topPantsZ_zero]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hsub := hzn.sub_const (1 : ℝ)
    have hrad : HasFDerivAt (fun w : Euc2 => 1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4) (0 : Euc2 →L[ℝ] ℝ) 0 := by
      have hEq : (fun w : Euc2 => 1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4) =
          fun w => 1 - (‖topPantsZ ε w‖ - 1) ^ 2 * (4⁻¹ : ℝ) := by funext w; ring
      rw [hEq]
      have h := ((hsub.pow 2).mul_const (4⁻¹ : ℝ)).const_sub (1 : ℝ)
      refine h.congr_fderiv ?_; ext v; simp [hn0]
    have hsqrt : HasFDerivAt (fun w : Euc2 => Real.sqrt (1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4)) (0 : Euc2 →L[ℝ] ℝ) 0 := by
      have h := (Real.hasDerivAt_sqrt (by rw [hn0]; norm_num : 1 - (‖topPantsZ ε 0‖ - 1) ^ 2 / 4 ≠ 0)).hasFDerivAt.comp (0 : Euc2) hrad
      refine h.congr_fderiv ?_; ext v; simp
    refine (hsub.mul hsqrt).congr_fderiv ?_
    ext v; simp [hn0, p0]
  have has0 : HasDerivAt Real.arcsin 1 0 := by simpa using Real.hasDerivAt_arcsin (by norm_num : (0 : ℝ) ≠ -1) (by norm_num)
  have hα : HasFDerivAt (fun w : Euc2 => Real.arcsin (-(topPantsZ ε w 1 / ‖topPantsZ ε w‖))) ((-(16 * ε)) • p1) 0 := by
    have hval0 : -(topPantsZ ε 0 1 / ‖topPantsZ ε 0‖) = 0 := by simp [topPantsZ_zero, torusAntiE0]
    have h := (by rw [← hval0] at has0; exact has0.hasFDerivAt.comp (0 : Euc2) hα_arg)
    refine h.congr_fderiv ?_; ext v; simp [p1]
  have hβ : HasFDerivAt (fun w : Euc2 => Real.arcsin ((‖topPantsZ ε w‖ - 1) * Real.sqrt (1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4)))
      ((-(16 : ℝ)) • p0) 0 := by
    have hn0 : ‖topPantsZ ε 0‖ = 1 := by
      rw [topPantsZ_zero]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hval0 : (‖topPantsZ ε 0‖ - 1) * Real.sqrt (1 - (‖topPantsZ ε 0‖ - 1) ^ 2 / 4) = 0 := by simp [hn0]
    have h := (by rw [← hval0] at has0; exact has0.hasFDerivAt.comp (0 : Euc2) hβ_arg)
    refine h.congr_fderiv ?_; ext v; simp [p0]
  have hpi : HasFDerivAt (fun w : Euc2 => fun i : Fin 2 =>
      ![Real.arcsin (-(topPantsZ ε w 1 / ‖topPantsZ ε w‖)),
        Real.arcsin ((‖topPantsZ ε w‖ - 1) * Real.sqrt (1 - (‖topPantsZ ε w‖ - 1) ^ 2 / 4))] i)
      (ContinuousLinearMap.pi fun i : Fin 2 => match i with | 0 => (-(16 * ε)) • p1 | 1 => (-(16 : ℝ)) • p0) 0 := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp (0 : Euc2) hpi).congr_fderiv ?_
  ext v i; fin_cases i <;> simp [orthEps2DCLM, orthEps2D, p0, p1] <;> ring

/-- Exact geometric identity: on `ball 0 (1/64)`, `torusLocalChart4D (topChartPsi ε w, v) = torusPolar4D (topPantsZ ε w, v)`! -/
lemma torusLocalChart4D_topChartPsi {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {w v : Euc2} (hw : ‖w‖ < 1 / 64) :
    torusLocalChart4D (euc2ProdToEuc4 (topChartPsi ε w, v)) =
      torusPolar4D (euc2ProdToEuc4 (topPantsZ ε w, v)) := by
  have hb := topPantsZ_bounds hε hw
  set z := topPantsZ ε w
  have hz_pos : 0 < ‖z‖ := by linarith only [hb.2.2.1]
  have hsq_z : (z 0 / ‖z‖) ^ 2 + (z 1 / ‖z‖) ^ 2 = 1 := by
    have h := euc2_norm_sq_expand z; field_simp [hz_pos.ne']; linarith only [h]
  have hz0_neg : z 0 / ‖z‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hb.2.2.2.2.1]) hz_pos.le
  unfold torusLocalChart4D torusPolar4D topChartPsi
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  dsimp only
  congr 1
  · ext i; fin_cases i
    · simp only [rotAngle2D, torusAntiE0, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.smul_apply, smul_eq_mul, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
      change -Real.cos (Real.arcsin (-(z 1 / ‖z‖))) = ‖z‖⁻¹ * z 0
      rw [Real.cos_arcsin, neg_sq, show 1 - (z 1 / ‖z‖) ^ 2 = (-(z 0 / ‖z‖)) ^ 2 by linarith only [hsq_z],
        Real.sqrt_sq (by linarith only [hz0_neg])]
      ring
    · simp only [rotAngle2D, torusAntiE0, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.smul_apply, smul_eq_mul, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
      change -Real.sin (Real.arcsin (-(z 1 / ‖z‖))) = ‖z‖⁻¹ * z 1
      rw [Real.sin_arcsin (by linarith only [(abs_lt.mp hb.2.2.2.2.2.1).2])
        (by linarith only [(abs_lt.mp hb.2.2.2.2.2.1).1])]
      ring
  · set s := ‖z‖ - 1
    have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2.1]⟩
    have hcs_sq : (1 - s ^ 2 / 2) ^ 2 + (s * Real.sqrt (1 - s ^ 2 / 4)) ^ 2 = 1 := by
      have hnn : 0 ≤ 1 - s ^ 2 / 4 := by
        have h : s ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith only [hs_abs, abs_nonneg s]
        linarith only [h]
      rw [mul_pow, Real.sq_sqrt hnn]; ring
    have h0_nn : 0 ≤ 1 - s ^ 2 / 2 := by
      have h : s ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith only [hs_abs, abs_nonneg s]
      linarith only [h]
    ext i; fin_cases i
    · simp only [rotAngle2D, torusBaseE0, chordS1, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, sub_zero, add_zero]
      change Real.cos (Real.arcsin (s * Real.sqrt (1 - s ^ 2 / 4))) = 1 - s ^ 2 / 2
      rw [Real.cos_arcsin, show 1 - (s * Real.sqrt (1 - s ^ 2 / 4)) ^ 2 = (1 - s ^ 2 / 2) ^ 2 by linarith only [hcs_sq],
        Real.sqrt_sq h0_nn]
    · simp only [rotAngle2D, torusBaseE0, chordS1, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, sub_zero, add_zero]
      change Real.sin (Real.arcsin (s * Real.sqrt (1 - s ^ 2 / 4))) = s * Real.sqrt (1 - s ^ 2 / 4)
      exact Real.sin_arcsin (by linarith only [(abs_lt.mp hb.2.2.2.2.2.2).1])
        (by linarith only [(abs_lt.mp hb.2.2.2.2.2.2).2])

/-- Existence of a positive top-collar scale `r_top_max ∈ (0, 1 / 256]` such that for every
`0 < r_top ≤ r_top_max`:
1. `topChartPsi ε` satisfies `15 * ‖w‖ ≤ ‖topChartPsi ε w‖ ≤ 17 * ‖w‖` and bijective `fderiv` on `closedBall 0 (3 * r_top_max)`.
2. The reverse Taylor-collar blend `g_rev` from `exists_2d_taylor_collar_diffeo` gives an extended
   `C^∞` map `g_rev_ext` on `ball 0 (5/2)` with bijective `fderiv`, agreeing with `16 • orthEps2D ε`
   on `‖u‖ ≤ 1` and with `r_top⁻¹ • topChartPsi ε (r_top • u)` on `3/2 ≤ ‖u‖`, globally injective on
   `closedBall 0 2`, with `16 ≤ ‖g_rev_ext u‖` (`16 < ‖g_rev_ext u‖` for `1 < ‖u‖ ≤ 2`) and
   `‖r_top • g_rev_ext u‖ ≤ 26 * r_top` for `1 ≤ ‖u‖ < 3/2`! -/
theorem exists_topCollar_radius {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ r_top_max > 0, r_top_max ≤ 1 / 256 ∧
      (∀ w : Euc2, ‖w‖ ≤ 3 * r_top_max →
        15 * ‖w‖ ≤ ‖topChartPsi ε w‖ ∧ ‖topChartPsi ε w‖ ≤ 17 * ‖w‖ ∧
        Function.Bijective (fderiv ℝ (topChartPsi ε) w)) ∧
      (∀ r_top : ℝ, 0 < r_top → r_top ≤ r_top_max →
        ∃ g_ext : Euc2 → Euc2,
          (∀ u : Euc2, ‖u‖ ≤ 1 → g_ext u = (16 : ℝ) • orthEps2D ε u) ∧
          (∀ u : Euc2, 3 / 2 ≤ ‖u‖ → g_ext u = r_top⁻¹ • topChartPsi ε (r_top • u)) ∧
          ContDiffOn ℝ ∞ g_ext (Metric.ball (0 : Euc2) (5 / 2)) ∧
          (∀ u ∈ Metric.ball (0 : Euc2) (5 / 2), Function.Bijective (fderiv ℝ g_ext u)) ∧
          Set.InjOn g_ext (Metric.closedBall (0 : Euc2) 2) ∧
          (∀ u : Euc2, 1 ≤ ‖u‖ → ‖u‖ ≤ 2 →
            16 ≤ ‖g_ext u‖ ∧ (1 < ‖u‖ → 16 < ‖g_ext u‖) ∧
            ‖r_top • g_ext u‖ ≤ 34 * r_top ∧
            (‖u‖ < 3 / 2 → ‖r_top • g_ext u‖ ≤ 26 * r_top))) := by
  have hfd0 : fderiv ℝ (topChartPsi ε) 0 = (16 : ℝ) • orthEps2DCLM ε := (hasFDerivAt_topChartPsi_zero hε).fderiv
  have hL_norm : ∀ v : Euc2, ‖((16 : ℝ) • orthEps2DCLM ε) v‖ = 16 * ‖v‖ := fun v => by
    change ‖(16 : ℝ) • orthEps2D ε v‖ = 16 * ‖v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_orthEps2D hε]
  have hbij0 : Function.Bijective (fderiv ℝ (topChartPsi ε) 0) := by
    rw [hfd0]
    refine ⟨fun a b hab => ?_, fun y => ⟨(1 / 16 : ℝ) • orthEps2DInv ε y, ?_⟩⟩
    · have h1 : orthEps2D ε a = orthEps2D ε b := smul_right_injective Euc2 (by norm_num : (16 : ℝ) ≠ 0) hab
      rw [← orthEps2D_leftInv hε a, ← orthEps2D_leftInv hε b, h1]
    · change (16 : ℝ) • orthEps2D ε ((1 / 16 : ℝ) • orthEps2DInv ε y) = y
      change (16 : ℝ) • orthEps2DCLM ε ((1 / 16 : ℝ) • orthEps2DInv ε y) = y
      rw [map_smul, smul_smul, show (16 : ℝ) * (1 / 16) = 1 by norm_num, one_smul]
      exact orthEps2D_rightInv hε y
  obtain ⟨r₀, hr₀_pos, hr₀_spec⟩ :=
    exists_2d_taylor_collar_diffeo Metric.isOpen_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 64))
      (contDiffOn_topChartPsi hε) (topChartPsi_zero ε) hbij0
  have hcont_fd : ContinuousAt (fderiv ℝ (topChartPsi ε)) 0 :=
    ((contDiffOn_topChartPsi hε).continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  obtain ⟨ρ, hρ_pos, hρ_df⟩ := Metric.continuousAt_iff.mp hcont_fd 1 zero_lt_one
  let r_top_max : ℝ := min (1 / 256) (min r₀ (ρ / 4))
  have hrmax_pos : 0 < r_top_max := lt_min (by norm_num) (lt_min hr₀_pos (by positivity))
  have hrmax_le : r_top_max ≤ 1 / 256 := min_le_left _ _
  have hrmax_r0 : r_top_max ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hrmax_ρ : r_top_max ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hpsi_bounds : ∀ w : Euc2, ‖w‖ ≤ 3 * r_top_max →
      15 * ‖w‖ ≤ ‖topChartPsi ε w‖ ∧ ‖topChartPsi ε w‖ ≤ 17 * ‖w‖ ∧
      Function.Bijective (fderiv ℝ (topChartPsi ε) w) := by
    have hdf_le : ∀ y ∈ Metric.closedBall (0 : Euc2) (3 * r_top_max),
        ‖fderiv ℝ (topChartPsi ε) y - (16 : ℝ) • orthEps2DCLM ε‖ ≤ 1 := fun y hy => by
      have hlt : dist y 0 < ρ := by rw [dist_zero_right]; linarith [mem_closedBall_zero_iff.mp hy, hrmax_ρ]
      rw [← hfd0]; exact (by simpa [dist_eq_norm] using hρ_df hlt : ‖fderiv ℝ (topChartPsi ε) y - fderiv ℝ (topChartPsi ε) 0‖ < 1).le
    intro w hw
    have hmv : ‖topChartPsi ε w - ((16 : ℝ) • orthEps2DCLM ε) w‖ ≤ ‖w‖ := by
      have hconv := convex_closedBall (0 : Euc2) (3 * r_top_max)
      have hdiff : ∀ y ∈ Metric.closedBall (0 : Euc2) (3 * r_top_max),
          DifferentiableAt ℝ (fun u => topChartPsi ε u - ((16 : ℝ) • orthEps2DCLM ε) u) y := fun y hy =>
        (((contDiffOn_topChartPsi hε).contDiffAt (Metric.isOpen_ball.mem_nhds
          (mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy, hrmax_le])))).differentiableAt (by simp)).sub
          ((16 : ℝ) • orthEps2DCLM ε).differentiableAt
      have hndf : ∀ y ∈ Metric.closedBall (0 : Euc2) (3 * r_top_max),
          ‖fderiv ℝ (fun u => topChartPsi ε u - ((16 : ℝ) • orthEps2DCLM ε) u) y‖ ≤ 1 := fun y hy => by
        have hd1 : DifferentiableAt ℝ (topChartPsi ε) y :=
          ((contDiffOn_topChartPsi hε).contDiffAt (Metric.isOpen_ball.mem_nhds
            (mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy, hrmax_le])))).differentiableAt (by simp)
        change ‖fderiv ℝ (topChartPsi ε - ⇑((16 : ℝ) • orthEps2DCLM ε)) y‖ ≤ 1
        rw [(hd1.hasFDerivAt.sub ((16 : ℝ) • orthEps2DCLM ε).hasFDerivAt).fderiv]
        exact hdf_le y hy
      have h := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hndf (mem_closedBall_self (by positivity))
        (mem_closedBall_zero_iff.mpr hw)
      simpa [topChartPsi_zero] using h
    have hlo : 15 * ‖w‖ ≤ ‖topChartPsi ε w‖ := by
      have htri := norm_sub_norm_le (((16 : ℝ) • orthEps2DCLM ε) w) (topChartPsi ε w)
      rw [hL_norm w, norm_sub_rev] at htri; linarith only [htri, hmv]
    have hhi : ‖topChartPsi ε w‖ ≤ 17 * ‖w‖ := by
      have htri : ‖topChartPsi ε w‖ ≤ ‖topChartPsi ε w - ((16 : ℝ) • orthEps2DCLM ε) w‖ + ‖((16 : ℝ) • orthEps2DCLM ε) w‖ := by
        simpa using norm_add_le (topChartPsi ε w - ((16 : ℝ) • orthEps2DCLM ε) w) (((16 : ℝ) • orthEps2DCLM ε) w)
      rw [hL_norm w] at htri; linarith only [htri, hmv]
    have hbij : Function.Bijective (fderiv ℝ (topChartPsi ε) w) := by
      suffices hinj : Function.Injective (fderiv ℝ (topChartPsi ε) w) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      rw [injective_iff_map_eq_zero]; intro v hv
      have h1 : ‖((16 : ℝ) • orthEps2DCLM ε) v‖ = ‖(fderiv ℝ (topChartPsi ε) w - (16 : ℝ) • orthEps2DCLM ε) v‖ := by
        simp only [ContinuousLinearMap.sub_apply, hv, zero_sub, norm_neg]
      have h2 := (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (hdf_le w (mem_closedBall_zero_iff.mpr hw)) (norm_nonneg v))
      rw [hL_norm v] at h1
      have hv0 : ‖v‖ = 0 := by linarith only [h1, h2, norm_nonneg v]
      exact norm_eq_zero.mp hv0
    exact ⟨hlo, hhi, hbij⟩
  refine ⟨r_top_max, hrmax_pos, hrmax_le, hpsi_bounds, fun r_top hr0 hrle => ?_⟩
  obtain ⟨_, _, _, _, _, _, hgr1, hgr2, hgr_cd, hgr_bij, hgr_inj⟩ :=
    hr₀_spec r_top hr0 (hrle.trans hrmax_r0)
  simp only [hfd0] at hgr1 hgr2 hgr_cd hgr_bij hgr_inj
  let χ : Euc2 → ℝ := fun u => Real.smoothTransition (2 * (‖u‖ - 1))
  let g_rev : Euc2 → Euc2 := fun u => χ u • (r_top⁻¹ • topChartPsi ε (r_top • u)) + (1 - χ u) • ((16 : ℝ) • orthEps2DCLM ε) u
  let g_ext : Euc2 → Euc2 := fun u => if ‖u‖ < 7 / 4 then g_rev u else r_top⁻¹ • topChartPsi ε (r_top • u)
  have hgext_eq : ∀ u : Euc2, ‖u‖ ≤ 2 → g_ext u = g_rev u := fun u hu2 => by
    dsimp only [g_ext]; split_ifs with hlt
    · rfl
    · exact (hgr2 u (by linarith only [not_lt.mp hlt])).symm
  have hsc_cd : ContDiffOn ℝ ∞ (fun u : Euc2 => r_top⁻¹ • topChartPsi ε (r_top • u)) (Metric.ball (0 : Euc2) (5 / 2)) :=
    ((contDiffOn_topChartPsi hε).comp (contDiff_id.const_smul r_top).contDiffOn fun u hu => by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      have hu52 := mem_ball_zero_iff.mp hu
      dsimp only [id]
      nlinarith only [hr0, hrle, hrmax_le, hu52, norm_nonneg u]).const_smul r_top⁻¹
  have hsc_bij : ∀ u ∈ Metric.ball (0 : Euc2) (5 / 2),
      Function.Bijective (fderiv ℝ (fun x : Euc2 => r_top⁻¹ • topChartPsi ε (r_top • x)) u) := fun u hu => by
    have hru_le : ‖r_top • u‖ ≤ 3 * r_top_max := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; nlinarith only [hr0, hrle, mem_ball_zero_iff.mp hu]
    have h1 : DifferentiableAt ℝ (topChartPsi ε) (r_top • u) :=
      ((contDiffOn_topChartPsi hε).contDiffAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (by linarith only [hru_le, hrmax_le])))).differentiableAt (by simp)
    have hfd : HasFDerivAt (fun x : Euc2 => r_top⁻¹ • topChartPsi ε (r_top • x))
        (fderiv ℝ (topChartPsi ε) (r_top • u)) u := by
      have h := (h1.hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul r_top)).const_smul r_top⁻¹
      refine h.congr_fderiv ?_; ext v; simp [smul_smul, inv_mul_cancel₀ hr0.ne']
    rw [hfd.fderiv]; exact (hpsi_bounds (r_top • u) hru_le).2.2
  refine ⟨g_ext,
    fun u hu => by rw [hgext_eq u (hu.trans (by norm_num))]; exact hgr1 u hu,
    fun u hu => by
      dsimp only [g_ext]; split_ifs with hlt
      · exact hgr2 u hu
      · rfl,
    ?_, ?_,
    fun u₁ hu₁ u₂ hu₂ hEq => hgr_inj hu₁ hu₂ (by
      rw [hgext_eq u₁ (mem_closedBall_zero_iff.mp hu₁), hgext_eq u₂ (mem_closedBall_zero_iff.mp hu₂)] at hEq
      exact hEq),
    fun u hu1 hu2 => ?_⟩
  · -- `ContDiffOn ℝ ∞ g_ext (ball 0 (5/2))`
    intro u hu
    by_cases h1 : ‖u‖ < 7 / 4
    · exact ((hgr_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith only [h1])))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h1)) fun x hx => by
          dsimp only [g_ext]; exact if_pos (mem_ball_zero_iff.mp hx))).contDiffWithinAt
    · have hgt : 3 / 2 < ‖u‖ := by linarith only [not_lt.mp h1]
      exact ((hsc_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun x hx => by
          dsimp only [g_ext]
          split_ifs with hlt
          · exact hgr2 x (le_of_lt hx)
          · rfl)).contDiffWithinAt
  · -- `Bijective (fderiv g_ext u)` on `ball 0 (5/2)`
    intro u hu
    by_cases h1 : ‖u‖ < 7 / 4
    · have hev : g_ext =ᶠ[𝓝 u] g_rev :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h1)) fun x hx => by
          dsimp only [g_ext]; exact if_pos (mem_ball_zero_iff.mp hx)
      rw [hev.fderiv_eq]; exact hgr_bij u (mem_ball_zero_iff.mpr (by linarith only [h1]))
    · have hgt : 3 / 2 < ‖u‖ := by linarith only [not_lt.mp h1]
      have hev : g_ext =ᶠ[𝓝 u] fun x => r_top⁻¹ • topChartPsi ε (r_top • x) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun x hx => by
          dsimp only [g_ext]
          split_ifs with hlt
          · exact hgr2 x (le_of_lt hx)
          · rfl
      rw [hev.fderiv_eq]; exact hsc_bij u hu
  · -- Lower & upper norm bounds on `1 ≤ ‖u‖ ≤ 2`!
    rw [hgext_eq u hu2]
    have hge16 : 16 ≤ ‖g_rev u‖ ∧ (1 < ‖u‖ → 16 < ‖g_rev u‖) := by
      have hcontra : ∀ (hstrict : ‖g_rev u‖ < 16 ∨ (‖g_rev u‖ ≤ 16 ∧ 1 < ‖u‖)), False := fun hst => by
        let u' : Euc2 := (1 / 16 : ℝ) • orthEps2DInv ε (g_rev u)
        have hu'_norm : ‖u'‖ = ‖g_rev u‖ / 16 := by
          dsimp only [u']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_orthEps2DInv hε]; ring
        have hu'_le1 : ‖u'‖ ≤ 1 := by
          rcases hst with hlt | ⟨hle, _⟩
          · linarith only [hu'_norm, hlt]
          · linarith only [hu'_norm, hle]
        have hEq : g_rev u' = g_rev u := by
          have h1 := hgr1 u' hu'_le1
          change g_rev u' = ((16 : ℝ) • orthEps2DCLM ε) u' at h1
          rw [h1]
          change (16 : ℝ) • orthEps2DCLM ε ((1 / 16 : ℝ) • orthEps2DInv ε (g_rev u)) = g_rev u
          rw [map_smul, smul_smul, show (16 : ℝ) * (1 / 16) = 1 by norm_num, one_smul]
          exact orthEps2D_rightInv hε _
        have hu_eq : u' = u := hgr_inj (mem_closedBall_zero_iff.mpr (hu'_le1.trans (by norm_num)))
          (mem_closedBall_zero_iff.mpr hu2) hEq
        rw [hu_eq] at hu'_norm
        rcases hst with hlt | ⟨hle, hgt1⟩
        · linarith only [hu1, hu'_norm, hlt]
        · linarith only [hgt1, hu'_norm, hle]
      exact ⟨not_lt.mp fun hlt => hcontra (Or.inl hlt), fun hgt1 => not_le.mp fun hle => hcontra (Or.inr ⟨hle, hgt1⟩)⟩
    have hru_le : ‖r_top • u‖ ≤ 3 * r_top_max := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; nlinarith only [hr0, hrle, hu2]
    have hpsi_hi : ‖topChartPsi ε (r_top • u)‖ ≤ 17 * r_top * ‖u‖ := by
      have h := (hpsi_bounds (r_top • u) hru_le).2.1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at h; linarith only [h]
    have hχ0 : 0 ≤ χ u := Real.smoothTransition.nonneg _
    have hχ1 : χ u ≤ 1 := Real.smoothTransition.le_one _
    have hrg_eq : r_top • g_rev u = χ u • topChartPsi ε (r_top • u) + (1 - χ u) • ((16 : ℝ) • orthEps2DCLM ε) (r_top • u) := by
      dsimp only [g_rev]
      rw [smul_add, smul_smul, mul_comm r_top (χ u), ← smul_smul, smul_smul r_top r_top⁻¹,
        mul_inv_cancel₀ hr0.ne', one_smul, smul_smul, mul_comm r_top (1 - χ u), ← smul_smul, ← map_smul]
    have hrg_le : ‖r_top • g_rev u‖ ≤ 17 * r_top * ‖u‖ := by
      rw [hrg_eq]
      calc ‖χ u • topChartPsi ε (r_top • u) + (1 - χ u) • ((16 : ℝ) • orthEps2DCLM ε) (r_top • u)‖
          ≤ ‖χ u • topChartPsi ε (r_top • u)‖ + ‖(1 - χ u) • ((16 : ℝ) • orthEps2DCLM ε) (r_top • u)‖ := norm_add_le _ _
        _ = χ u * ‖topChartPsi ε (r_top • u)‖ + (1 - χ u) * (16 * r_top * ‖u‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ0, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (by linarith only [hχ1]), hL_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; ring
        _ ≤ χ u * (17 * r_top * ‖u‖) + (1 - χ u) * (17 * r_top * ‖u‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hpsi_hi hχ0)
              (mul_le_mul_of_nonneg_left (by nlinarith only [hr0, norm_nonneg u]) (by linarith only [hχ1]))
        _ = 17 * r_top * ‖u‖ := by ring
    exact ⟨hge16.1, hge16.2, by nlinarith only [hrg_le, hr0, hu2], fun hlt => by nlinarith only [hrg_le, hr0, hlt]⟩

set_option maxHeartbeats 1200000 in
/-- **Step 3.5 (`torusRoofCapB4D`)**: Attaches the top Taylor linearization collar (`g_ext`) onto
`D_tube` via `attachSmoothAnnulus4D`, producing the complete `B`-side roof+tube+collar cap
`SmoothCap4D b_B` matching `S.torusMap j (F_base (affDisc4D pantsBBaseCenter r_B (u, symCs • v)))`
with `SymTorusInvariant R_tube` everywhere in `W_tor` and open interior strictly disjoint from
`F_base_thin '' (P_pants \ B°(pantsBBaseCenter, r_B))`! -/
theorem torusRoofCapB4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_B : SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : Disjoint (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (F_base : Euc4 → Euc4)
    (hFbase_cont : ContinuousOn F_base (handleToEuc4 '' {p : StandardHandle |
      (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧ (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖}))
    (hFbase_pants : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 →
      (1 / 6 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1 - pantsHoleNeg‖ →
      (3 / 10 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1 - pantsHolePos32‖ →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_base z = torusPolar4D (euc2ProdToEuc4
        (-(mobiusPants2D (conjEps2D ε (euc4ToEuc2Prod z).1)), (euc4ToEuc2Prod z).2)))
    {r_top_max R_tube δ_sep : ℝ} (hrtop_max_pos : 0 < r_top_max) (hrtop_max_le : r_top_max ≤ 1 / 256)
    (hpsi_b : ∀ w : Euc2, ‖w‖ ≤ 3 * r_top_max →
      15 * ‖w‖ ≤ ‖topChartPsi ε w‖ ∧ ‖topChartPsi ε w‖ ≤ 17 * ‖w‖)
    (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 1024)
    (hR_top : R_tube / 16 ≤ r_top_max) (hR_sep : 3 * R_tube ≤ δ_sep)
    (hδ_far : ∀ (q : Euc4), ‖(euc4ToEuc2Prod q).1‖ ≤ δ_sep → ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      ∀ p : StandardHandle, (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ →
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ →
        3 * r_top_max ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖ →
        torusLocalChart4D q ≠ F_base (thinNormalMap4D symCs (1 / 2) (handleToEuc4 p)))
    (hKbase3_no_neg : ∀ w ∈ (fun z => F_base (thinNormalMap4D symCs (1 / 2) z)) '' (handleToEuc4 ''
      {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ ∧
        R_tube / 8 ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖}),
      w ∈ torusThickOpenDom → (torusThickInvV w) 0 < -(1 / 6 : ℝ) → ¬((torusThickInvTheta w) 0 < -(1 / 2 : ℝ)))
    {g_ext : Euc2 → Euc2}
    (hg1 : ∀ u : Euc2, ‖u‖ ≤ 1 → g_ext u = (16 : ℝ) • orthEps2D ε u)
    (hg2 : ∀ u : Euc2, 3 / 2 ≤ ‖u‖ → g_ext u = (R_tube / 16)⁻¹ • topChartPsi ε ((R_tube / 16) • u))
    (hg_cd : ContDiffOn ℝ ∞ g_ext (Metric.ball (0 : Euc2) (5 / 2)))
    (hg_bij : ∀ u ∈ Metric.ball (0 : Euc2) (5 / 2), Function.Bijective (fderiv ℝ g_ext u))
    (hg_inj : Set.InjOn g_ext (Metric.closedBall (0 : Euc2) 2))
    (hg_norms : ∀ u : Euc2, 1 ≤ ‖u‖ → ‖u‖ ≤ 2 →
      16 ≤ ‖g_ext u‖ ∧ (1 < ‖u‖ → 16 < ‖g_ext u‖) ∧
      ‖(R_tube / 16) • g_ext u‖ ≤ 34 * (R_tube / 16) ∧
      (‖u‖ < 3 / 2 → ‖(R_tube / 16) • g_ext u‖ ≤ 26 * (R_tube / 16)))
    (b_tube b_B : FramedDiskBoundary M K)
    (hb_tube : ∀ p : attachingRegion,
      b_tube.map p = S.torusMap j (torusLocalChart4D (euc2ProdToEuc4
        (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1))))
    (hb_B : ∀ p : attachingRegion,
      b_B.map p = S.torusMap j (F_base (thinNormalMap4D symCs (1 / 2)
        (affDisc4D pantsBBaseCenter (R_tube / 8) (handleToEuc4 p.1)))))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (D_tube : SmoothCap4D b_tube)
    (hDtube_rng_inv : Set.range D_tube.disc.framing ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ Set.range C_B.disc.framing)
    (hDtube_rng_M : Set.range D_tube.disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_B.disc.framing ∪ V_amb)
    (hDtube_open : D_tube.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (((torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)) ∨
          w ∈ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R_tube ∧
            ‖(euc4ToEuc2Prod q).2‖ < 1})})) ∪
      (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) :
    let P_pants3 : Set StandardHandle :=
      {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ ∧
        R_tube / 8 ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖}
    ∃ D : SmoothCap4D b_B,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ Set.range C_B.disc.framing ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_B.disc.framing ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
          w ∉ (fun z => F_base (thinNormalMap4D symCs (1 / 2) z)) '' (handleToEuc4 '' P_pants3)})) ∪
        (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
  classical
  intro P_pants3
  let r_top : ℝ := R_tube / 16
  let r_B : ℝ := R_tube / 8
  have hrtop_pos : 0 < r_top := by dsimp [r_top]; positivity
  -- Compact base image `K_base3 := (F_base ∘ thinNormalMap4D symCs (1/2)) '' (handleToEuc4 '' P_pants3)`!
  let F_thin : Euc4 → Euc4 := fun z => F_base (thinNormalMap4D symCs (1 / 2) z)
  let K_base3 : Set Euc4 := F_thin '' (handleToEuc4 '' P_pants3)
  have hKbase3_closed : IsClosed K_base3 := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hP3_cl : IsClosed P_pants3 :=
      (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)).inter
        ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)).inter
          (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)))
    have hthin_sub : thinNormalMap4D symCs (1 / 2) '' (handleToEuc4 '' P_pants3) ⊆
        handleToEuc4 '' {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
          (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖} := by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hsc := thinNormalScale_bounds (ρ := symCs) (r₀ := 1 / 2) (symCs_le.trans (by norm_num)) ‖(p.1 : Euc2)‖
      have hv1 : ‖thinNormalScale symCs (1 / 2) ‖(p.1 : Euc2)‖ • (p.2 : Euc2)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith only [symCs_pos, hsc.1])]
        exact mul_le_one₀ hsc.2 (norm_nonneg _) (mem_closedBall_zero_iff.mp p.2.2)
      let q : StandardHandle := (p.1, ⟨thinNormalScale symCs (1 / 2) ‖(p.1 : Euc2)‖ • p.2.1, mem_closedBall_zero_iff.mpr hv1⟩)
      exact ⟨q, ⟨hp.1, hp.2.1⟩, by unfold thinNormalMap4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    have hcont_thin : ContinuousOn F_thin (handleToEuc4 '' P_pants3) :=
      hFbase_cont.comp (contDiff_thinNormalMap4D (by norm_num) (by norm_num)).continuous.continuousOn
        fun z hz => hthin_sub ⟨z, hz, rfl⟩
    exact ((hP3_cl.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn hcont_thin).isClosed
  -- Crucial disjointness lemma: ANY `torusLocalChart4D q` with `‖q.1‖ < 30 * r_top` (or `q.1 = topChartPsi ε y` with `‖y‖ < r_B`) avoids `K_base3`!
  have hChart_avoid_Kbase3 : ∀ {q : Euc4}, ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      (‖(euc4ToEuc2Prod q).1‖ < 30 * r_top ∨
        ∃ y : Euc2, ‖y‖ < r_B ∧ (euc4ToEuc2Prod q).1 = topChartPsi ε y) →
      torusLocalChart4D q ∉ K_base3 := by
    intro q hqv hcase
    rintro ⟨_, ⟨p, hp, rfl⟩, hEq⟩
    by_cases hfar : 3 * r_top_max ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖
    · have hq1_le : ‖(euc4ToEuc2Prod q).1‖ ≤ δ_sep := by
        rcases hcase with hlt | ⟨y, hy, hyEq⟩
        · have : 30 * r_top ≤ 3 * R_tube := by dsimp [r_top]; linarith only [hR0]
          linarith only [hlt, this, hR_sep]
        · rw [hyEq]
          have hy3 : ‖y‖ ≤ 3 * r_top_max := by
            have : r_B ≤ 2 * r_top_max := by dsimp [r_B]; linarith only [hR_top]
            linarith only [hy, this, hrtop_max_pos]
          have h17 := (hpsi_b y hy3).2
          have : 17 * r_B ≤ 3 * R_tube := by dsimp [r_B]; linarith only [hR0]
          linarith only [h17, hy, this, hR_sep]
      exact hδ_far q hq1_le hqv p hp.1 hp.2.1 hfar hEq.symm
    · push Not at hfar
      let y_p : Euc2 := (p.1 : Euc2) - pantsBBaseCenter
      have hyp_lt64 : ‖y_p‖ < 1 / 64 := by linarith only [hfar, hrtop_max_le]
      have hp1_le12 : ‖(p.1 : Euc2)‖ ≤ 1 / 2 := by
        have htri : ‖(p.1 : Euc2)‖ ≤ ‖y_p‖ + ‖pantsBBaseCenter‖ := by
          simpa [y_p] using norm_add_le ((p.1 : Euc2) - pantsBBaseCenter) pantsBBaseCenter
        have hcn : ‖pantsBBaseCenter‖ = 1 / 8 := by
          have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
          nlinarith only [hsq, norm_nonneg pantsBBaseCenter]
        linarith only [htri, hyp_lt64, hcn]
      have hthin_eq : thinNormalMap4D symCs (1 / 2) (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, symCs • p.2.1) := by
        rw [thinNormalMap4D_eq_scaleV4D_of_le (by norm_num) (by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp1_le12)]
        unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hvp_le : ‖symCs • p.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]
        nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p.2.2]
      have hFp_eq : F_thin (handleToEuc4 p) = torusLocalChart4D (euc2ProdToEuc4 (topChartPsi ε y_p, symCs • p.2.1)) := by
        dsimp only [F_thin]; rw [hthin_eq, hFbase_pants _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp1_le12)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp.1) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp.2.1)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hvp_le), euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [torusLocalChart4D_topChartPsi hε hyp_lt64]
        unfold topPantsZ; rw [show pantsBBaseCenter + y_p = p.1.1 by dsimp [y_p]; abel]
      rw [hFp_eq] at hEq
      have hpsi_yp_le : ‖topChartPsi ε y_p‖ ≤ 17 * (3 * r_top_max) := by
        have h := (hpsi_b y_p hfar.le).2; linarith only [h, hfar]
      have hq1_lt1 : ‖(euc4ToEuc2Prod q).1‖ < 1 := by
        rcases hcase with hlt | ⟨y, hy, hyEq⟩
        · dsimp [r_top] at hlt; linarith only [hlt, hR_le]
        · rw [hyEq]
          have hy3 : ‖y‖ ≤ 3 * r_top_max := by
            have : r_B ≤ 2 * r_top_max := by dsimp [r_B]; linarith only [hR_top]
            linarith only [hy, this, hrtop_max_pos]
          linarith only [(hpsi_b y hy3).2, hy3, hrtop_max_le]
      have hq_eq : euc2ProdToEuc4 (topChartPsi ε y_p, symCs • p.2.1) = q := torusLocalChart4D_injOn
        ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (topChartPsi ε y_p) (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hpsi_yp_le, hrtop_max_le],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (topChartPsi ε y_p) (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hpsi_yp_le, hrtop_max_le],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hvp_le]⟩
        ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1_lt1],
         by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1_lt1],
         by linarith only [hqv]⟩ hEq
      have hfst : topChartPsi ε y_p = (euc4ToEuc2Prod q).1 := by
        have h := congrArg (fun x => (euc4ToEuc2Prod x).1) hq_eq
        simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using h
      rcases hcase with hlt | ⟨y, hy, hyEq⟩
      · have h15 := (hpsi_b y_p hfar.le).1
        have hy_ge : r_B ≤ ‖y_p‖ := hp.2.2
        have h30 : 30 * r_top ≤ 15 * r_B := by dsimp [r_top, r_B]; ring_nf; linarith only [hR0]
        rw [← hfst] at hlt; linarith only [h15, hy_ge, h30, hlt]
      · rw [hyEq] at hfst
        have hy_lt64 : ‖y‖ < 1 / 64 := by dsimp [r_B] at hy; linarith only [hy, hR_le]
        have hpol_eq : torusPolar4D (euc2ProdToEuc4 (topPantsZ ε y_p, (0 : Euc2))) =
            torusPolar4D (euc2ProdToEuc4 (topPantsZ ε y, (0 : Euc2))) := by
          rw [← torusLocalChart4D_topChartPsi hε hyp_lt64, ← torusLocalChart4D_topChartPsi hε hy_lt64, hfst]
        have hzp1 := topPantsZ_bounds hε hyp_lt64; have hzp2 := topPantsZ_bounds hε hy_lt64
        have hpol_leftInv := torusPolar4D_diffeo_data_wide.2.2.1
        have hz_eq_4 : euc2ProdToEuc4 (topPantsZ ε y_p, (0 : Euc2)) = euc2ProdToEuc4 (topPantsZ ε y, (0 : Euc2)) := by
          have h1 := hpol_leftInv (euc2ProdToEuc4 (topPantsZ ε y_p, (0 : Euc2)))
            ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hzp1.2.2.1],
             by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hzp1.2.2.2.1],
             by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩
          have h2 := hpol_leftInv (euc2ProdToEuc4 (topPantsZ ε y, (0 : Euc2)))
            ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hzp2.2.2.1],
             by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hzp2.2.2.2.1],
             by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩
          rw [← h1, ← h2, hpol_eq]
        have hzp_eq : topPantsZ ε y_p = topPantsZ ε y := by
          have h := congrArg (fun x => (euc4ToEuc2Prod x).1) hz_eq_4
          simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using h
        have hce_eq : conjEps2D ε (pantsBBaseCenter + y_p) = conjEps2D ε (pantsBBaseCenter + y) := by
          have hmp : mobiusPants2D (conjEps2D ε (pantsBBaseCenter + y_p)) = mobiusPants2D (conjEps2D ε (pantsBBaseCenter + y)) :=
            neg_injective hzp_eq
          rw [← mobiusPants2D_leftInv hzp1.2.1, ← mobiusPants2D_leftInv hzp2.2.1, hmp]
        have hy_eq : y_p = y := by
          have hinv := congrArg (conjEps2D ε) hce_eq
          rw [conjEps2D_invol hε, conjEps2D_invol hε] at hinv
          exact add_left_cancel hinv
        have hge : r_B ≤ ‖y_p‖ := hp.2.2
        rw [hy_eq] at hge; linarith only [hge, hy]
  -- Build annulus map `F_out z = S.torusMap j (torusLocalChart4D (r_top • g_ext (radAff4D 2 (-1) z).1, symCs • z.2))`!
  let liftTop : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 (r_top • g_ext (euc4ToEuc2Prod q).1, symCs • (euc4ToEuc2Prod q).2)
  let F_in4 : Euc4 → Euc4 := fun z => liftTop (radAff4D 2 (-1) z)
  let F_out : Euc4 → M := fun z => S.torusMap j (torusLocalChart4D (F_in4 z))
  let U_rad : Set Euc4 := {z : Euc4 | 3 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 7 / 4}
  have hUrad_open : IsOpen U_rad :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
  have hrad_cd : ContDiffOn ℝ ∞ (radAff4D 2 (-1)) U_rad :=
    (contDiffOn_radAff4D 2 (-1)).mono fun z hz => norm_ne_zero_iff.mp (by linarith only [hz.1])
  have hrad_in_ball : ∀ z ∈ U_rad, (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1 ∈ Metric.ball (0 : Euc2) (5 / 2) := fun z hz => by
    rw [mem_ball_zero_iff, radAff4D_norm (by linarith only [hz.1]) (by linarith only [hz.1])]
    linarith only [hz.2]
  have hliftTop_cd : ContDiffOn ℝ ∞ liftTop {q : Euc4 | (euc4ToEuc2Prod q).1 ∈ Metric.ball (0 : Euc2) (5 / 2)} :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (((hg_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hq => hq).const_smul r_top).prodMk
        (euc4SndCLM.contDiff.const_smul symCs).contDiffOn)
  have hFin4_cd : ContDiffOn ℝ ∞ F_in4 U_rad := hliftTop_cd.comp hrad_cd hrad_in_ball
  let U_chart : Set Euc4 :=
    {q : Euc4 | |(euc4ToEuc2Prod q).1 0| < 1 ∧ |(euc4ToEuc2Prod q).1 1| < 1 ∧ ‖(euc4ToEuc2Prod q).2‖ < 2} ∩
      torusLocalChart4D ⁻¹' (S.torusOpenDom j)
  have hUchart_open : IsOpen U_chart :=
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))).inter
      ((S.isOpen_torusOpenDom j).preimage contDiff_torusLocalChart4D.continuous)
  let U_out : Set Euc4 := U_rad ∩ F_in4 ⁻¹' U_chart
  have hUout_open : IsOpen U_out := hFin4_cd.continuousOn.isOpen_inter_preimage hUrad_open hUchart_open
  have hAnn_props : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod (radAff4D 2 (-1) z)).1‖ ∧ ‖(euc4ToEuc2Prod (radAff4D 2 (-1) z)).1‖ ≤ 2 ∧
      R_tube ≤ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 34 * r_top ∧
      ‖(euc4ToEuc2Prod (F_in4 z)).2‖ ≤ symCs ∧
      -(1 / 6 : ℝ) ≤ (euc4ToEuc2Prod (F_in4 z)).2 0 ∧
      torusLocalChart4D (F_in4 z) ∈ modelPuncturedTorus4D ∧
      SymTorusInvariant R_tube (torusLocalChart4D (F_in4 z)) ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → torusLocalChart4D (F_in4 z) ∉ K_base3) := by
    intro z h1 h2 hv
    have hrn : ‖(euc4ToEuc2Prod (radAff4D 2 (-1) z)).1‖ = 2 * ‖(euc4ToEuc2Prod z).1‖ - 1 := by
      have h := radAff4D_norm (a := 2) (b := -1) (by linarith only [h1]) (by linarith only [h1])
      linarith only [h]
    have hw1 : 1 ≤ ‖(euc4ToEuc2Prod (radAff4D 2 (-1) z)).1‖ := by linarith only [hrn, h1]
    have hw2 : ‖(euc4ToEuc2Prod (radAff4D 2 (-1) z)).1‖ ≤ 2 := by linarith only [hrn, h2]
    have hgn := hg_norms _ hw1 hw2
    have hfst : (euc4ToEuc2Prod (F_in4 z)).1 = r_top • g_ext (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1 := by
      dsimp only [F_in4, liftTop]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : (euc4ToEuc2Prod (F_in4 z)).2 = symCs • (euc4ToEuc2Prod z).2 := by
      dsimp only [F_in4, liftTop]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, radAff4D_snd]
    have hq_lo : R_tube ≤ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ := by
      rw [hfst, norm_smul, Real.norm_eq_abs, abs_of_pos hrtop_pos]
      dsimp [r_top]; nlinarith only [hgn.1, hR0]
    have hq_hi : ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 34 * r_top := by rw [hfst]; exact hgn.2.2.1
    have hv_cs : ‖(euc4ToEuc2Prod (F_in4 z)).2‖ ≤ symCs := by
      rw [hsnd, norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; exact mul_le_of_le_one_right symCs_pos.le hv
    have hv1 : ‖(euc4ToEuc2Prod (F_in4 z)).2‖ ≤ 1 := hv_cs.trans (symCs_le.trans (by norm_num))
    have hv0_abs : |(euc4ToEuc2Prod (F_in4 z)).2 0| ≤ symCs := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).2 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv_cs
    have hv1_abs : |(euc4ToEuc2Prod (F_in4 z)).2 1| ≤ symCs := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).2 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv_cs
    have hq0_abs : |(euc4ToEuc2Prod (F_in4 z)).1 0| ≤ 34 * r_top := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq_hi
    have hq1_abs : |(euc4ToEuc2Prod (F_in4 z)).1 1| ≤ 34 * r_top := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq_hi
    have htor : torusLocalChart4D (F_in4 z) ∈ modelPuncturedTorus4D :=
      torusLocalChart4D_mem_torus (by dsimp [r_top] at hq0_abs; linarith only [hq0_abs, hR_le]) hv1
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_in4 z)).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_in4 z)).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv_t := torusThickInv_leftInverse hθ1 hφ1 hv1
    have hinv_tv : torusThickInvV (torusLocalChart4D (F_in4 z)) = (euc4ToEuc2Prod (F_in4 z)).2 := hinv_t.2.2
    have hinv_tφ : torusThickInvPhi (torusLocalChart4D (F_in4 z)) = rotAngle2D ((euc4ToEuc2Prod (F_in4 z)).1 1) torusBaseE0 := hinv_t.2.1
    have hsym : SymTorusInvariant R_tube (torusLocalChart4D (F_in4 z)) := by
      refine ⟨modelPuncturedTorus4D_subset_openDom htor,
        fun _ => by rw [hinv_tv]; linarith only [hv1_abs, symCs_le],
        ?_,
        fun _ => by rw [hinv_tv]; linarith only [(abs_le.mp hv0_abs).1, symCs_le],
        fun h => by
          have hφ0 : (torusThickInvPhi (torusLocalChart4D (F_in4 z))) 0 = Real.cos ((euc4ToEuc2Prod (F_in4 z)).1 1) := by
            rw [hinv_tφ]; simp [rotAngle2D, torusBaseE0]
          have hcos : 1 / 2 ≤ Real.cos ((euc4ToEuc2Prod (F_in4 z)).1 1) := by
            have h1' : |(euc4ToEuc2Prod (F_in4 z)).1 1| ≤ 1 := by dsimp [r_top] at hq1_abs; linarith only [hq1_abs, hR_le]
            have hsq : ((euc4ToEuc2Prod (F_in4 z)).1 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [h1', abs_nonneg ((euc4ToEuc2Prod (F_in4 z)).1 1)]
            linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod (F_in4 z)).1 1)]
          linarith only [h.2.1, hφ0, hcos],
        fun h => by have h0 := h.2.2; rw [hinv_tv] at h0; linarith only [h0, (abs_le.mp hv0_abs).2, symCs_le]⟩
      rintro ⟨q, ⟨hqu, hqv⟩, hEq⟩
      have hq_eq : q = F_in4 z := torusLocalChart4D_injOn
        ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hqu, hR_le],
         by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hqu, hR_le],
         by linarith only [hqv]⟩
        ⟨by dsimp [r_top] at hq0_abs; linarith only [hq0_abs, hR_le],
         by dsimp [r_top] at hq1_abs; linarith only [hq1_abs, hR_le], by linarith only [hv1]⟩ hEq
      rw [hq_eq] at hqu; linarith only [hqu, hq_lo, hR0]
    have havoid : ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → torusLocalChart4D (F_in4 z) ∉ K_base3 := fun hlt => by
      apply hChart_avoid_Kbase3 hv1
      by_cases h32 : ‖(euc4ToEuc2Prod (radAff4D 2 (-1) z)).1‖ < 3 / 2
      · left; rw [hfst]; dsimp [r_top] at *; linarith only [hgn.2.2.2 h32, hR0]
      · right
        refine ⟨r_top • (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrtop_pos]
          dsimp [r_top, r_B]; nlinarith only [hrn, hlt, hR0]
        · rw [hfst, hg2 _ (not_lt.mp h32), smul_smul, mul_inv_cancel₀ hrtop_pos.ne', one_smul]
    exact ⟨hw1, hw2, hq_lo, hq_hi, hv_cs, by linarith only [(abs_le.mp hv0_abs).1, symCs_le], htor, hsym, havoid⟩
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z ⟨h1, h2, hv⟩ => by
    have ha := hAnn_props h1 h2 hv
    have hq0 : |(euc4ToEuc2Prod (F_in4 z)).1 0| < 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h
      dsimp [r_top] at ha; linarith only [h, ha.2.2.2.1, hR_le]
    have hq1 : |(euc4ToEuc2Prod (F_in4 z)).1 1| < 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h
      dsimp [r_top] at ha; linarith only [h, ha.2.2.2.1, hR_le]
    exact ⟨⟨by linarith only [h1], by linarith only [h2]⟩,
      ⟨hq0, hq1, by linarith only [ha.2.2.2.2.1, symCs_le]⟩, S.torus_subset_dom j ha.2.2.2.2.2.2.1⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out :=
    (S.contMDiffOn_torusMap j).comp (contDiff_torusLocalChart4D.comp_contDiffOn (hFin4_cd.mono inter_subset_left)).contMDiffOn
      fun _ hz => hz.2.2
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ (radAff4D 2 (-1)) z :=
      (hrad_cd.contDiffAt (hUrad_open.mem_nhds hz.1)).differentiableAt (by simp)
    have hrb : (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1 ∈ Metric.ball (0 : Euc2) (5 / 2) := hrad_in_ball z hz.1
    have hlift_bij : Function.Bijective (fderiv ℝ liftTop (radAff4D 2 (-1) z)) := by
      have hcd2 := hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hrb)
      have hfst : HasFDerivAt (fun x : Euc4 => r_top • g_ext (euc4FstCLM x))
          ((r_top • fderiv ℝ g_ext (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1).comp euc4FstCLM) (radAff4D 2 (-1) z) := by
        have h := ((hcd2.differentiableAt (by simp)).hasFDerivAt.comp (radAff4D 2 (-1) z) euc4FstCLM.hasFDerivAt).const_smul r_top
        refine h.congr_fderiv ?_; ext v i
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
      have hsnd : HasFDerivAt (fun x : Euc4 => symCs • euc4SndCLM x) (symCs • euc4SndCLM) (radAff4D 2 (-1) z) :=
        euc4SndCLM.hasFDerivAt.const_smul symCs
      have hfd : HasFDerivAt liftTop
          (euc2ProdToEuc4CLM.comp (((r_top • fderiv ℝ g_ext (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1).comp euc4FstCLM).prod
            (symCs • euc4SndCLM))) (radAff4D 2 (-1) z) :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp _ (hfst.prodMk hsnd)
      rw [hfd.fderiv]
      suffices hinj : Function.Injective (euc2ProdToEuc4CLM.comp
          (((r_top • fderiv ℝ g_ext (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1).comp euc4FstCLM).prod (symCs • euc4SndCLM))) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      intro x y hxy
      have h1 := congrArg euc4ToEuc2Prod hxy
      change euc4ToEuc2Prod (euc2ProdToEuc4 (r_top • (fderiv ℝ g_ext _) (euc4ToEuc2Prod x).1, symCs • (euc4ToEuc2Prod x).2)) =
        euc4ToEuc2Prod (euc2ProdToEuc4 (r_top • (fderiv ℝ g_ext _) (euc4ToEuc2Prod y).1, symCs • (euc4ToEuc2Prod y).2)) at h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have hf := (hg_bij _ hrb).1 (smul_right_injective Euc2 hrtop_pos.ne' (Prod.mk.inj h1).1)
      have hs := smul_right_injective Euc2 symCs_pos.ne' (Prod.mk.inj h1).2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
      exact congrArg euc2ProdToEuc4 (Prod.ext hf hs)
    have hd2 : DifferentiableAt ℝ liftTop (radAff4D 2 (-1) z) :=
      (hliftTop_cd.contDiffAt ((Metric.isOpen_ball.preimage euc4FstCLM.continuous).mem_nhds hrb)).differentiableAt (by simp)
    have hd3 : DifferentiableAt ℝ torusLocalChart4D (F_in4 z) := (contDiff_torusLocalChart4D.differentiable (by simp)) _
    have hd4 : DifferentiableAt ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j) (torusLocalChart4D (F_in4 z)) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_out z)) (F_out z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (torusLocalChart4D (F_in4 z)) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusLocalChart4D) ∘ liftTop) ∘ radAff4D 2 (-1)) z)
    rw [fderiv_comp z ((hd4.comp (F_in4 z) hd3).comp (radAff4D 2 (-1) z) hd2) hd1,
      fderiv_comp (radAff4D 2 (-1) z) (hd4.comp (F_in4 z) hd3) hd2,
      fderiv_comp (F_in4 z) hd4 hd3]
    exact (((S.bij_fderiv_torusMap j _ hz.2.2).comp
      (torusLocalChart4D_bijective_fderiv hz.2.1.1 hz.2.1.2.1 hz.2.1.2.2)).comp hlift_bij).comp
      (radAff4D_bijective_fderiv (by norm_num) (by linarith only [hz.1.1]) (by linarith only [hz.1.1]))
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have a1 := hAnn_props hz₁.1 hz₁.2.1 hz₁.2.2; have a2 := hAnn_props hz₂.1 hz₂.2.1 hz₂.2.2
    have htor := htor_injW (htor_sub_W a1.2.2.2.2.2.2.1) (htor_sub_W a2.2.2.2.2.2.2.1) hEq
    have hfin_eq : F_in4 z₁ = F_in4 z₂ := torusLocalChart4D_injOn
      ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z₁)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; dsimp [r_top] at a1; linarith only [h, a1.2.2.2.1, hR_le],
       by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z₁)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; dsimp [r_top] at a1; linarith only [h, a1.2.2.2.1, hR_le],
       by linarith only [a1.2.2.2.2.1, symCs_le]⟩
      ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z₂)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; dsimp [r_top] at a2; linarith only [h, a2.2.2.2.1, hR_le],
       by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z₂)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; dsimp [r_top] at a2; linarith only [h, a2.2.2.2.1, hR_le],
       by linarith only [a2.2.2.2.2.1, symCs_le]⟩ htor
    have hg_eq : g_ext (euc4ToEuc2Prod (radAff4D 2 (-1) z₁)).1 = g_ext (euc4ToEuc2Prod (radAff4D 2 (-1) z₂)).1 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).1) hfin_eq
      simp only [F_in4, liftTop, euc4ToEuc2Prod_euc2ProdToEuc4] at h
      exact smul_right_injective Euc2 hrtop_pos.ne' h
    have hr1_eq : (euc4ToEuc2Prod (radAff4D 2 (-1) z₁)).1 = (euc4ToEuc2Prod (radAff4D 2 (-1) z₂)).1 :=
      hg_inj (mem_closedBall_zero_iff.mpr a1.2.1) (mem_closedBall_zero_iff.mpr a2.2.1) hg_eq
    have hr2_eq : (euc4ToEuc2Prod (radAff4D 2 (-1) z₁)).2 = (euc4ToEuc2Prod (radAff4D 2 (-1) z₂)).2 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).2) hfin_eq
      simp only [F_in4, liftTop, euc4ToEuc2Prod_euc2ProdToEuc4] at h
      exact smul_right_injective Euc2 symCs_pos.ne' h
    have hrad_eq : radAff4D 2 (-1) z₁ = radAff4D 2 (-1) z₂ := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (radAff4D 2 (-1) z₁), ← euc2ProdToEuc4_euc4ToEuc2Prod (radAff4D 2 (-1) z₂)]
      exact congrArg euc2ProdToEuc4 (Prod.ext hr1_eq hr2_eq)
    have h := congrArg (radAff4D (2 : ℝ)⁻¹ (-(-1 : ℝ) / 2)) hrad_eq
    rwa [radAff4D_leftInv (by norm_num) (by linarith only [hz₁.1]) (by linarith only [hz₁.1]),
      radAff4D_leftInv (by norm_num) (by linarith only [hz₂.1]) (by linarith only [hz₂.1])] at h
  have hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_tube.map p := fun p => by
    rw [hb_tube p]; dsimp only [F_out, F_in4, liftTop]; congr 2
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radAff4D 2 (-1) (handleToEuc4 p.1) = euc2ProdToEuc4 (p.1.1.1, p.1.2.1) := by
      unfold radAff4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [hp1]
      congr 1; apply Prod.ext
      · change ((2 * (1 : ℝ) + -1) * (1 : ℝ)⁻¹) • p.1.1.1 = p.1.1.1
        rw [show (2 * (1 : ℝ) + -1) * (1 : ℝ)⁻¹ = 1 by norm_num, one_smul]
      · rfl
    rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, hg1 _ hp1.le, smul_smul,
      show r_top * 16 = R_tube by dsimp [r_top]; ring]
  have hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_B.map p := fun p => by
    rw [hb_B p]; dsimp only [F_out, F_in4, liftTop]; congr 1
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hrad : radAff4D 2 (-1) (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1)) =
        euc2ProdToEuc4 ((2 : ℝ) • p.1.1.1, p.1.2.1) := by
      unfold radAff4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one, smul_smul]
      congr 1; apply Prod.ext
      · change ((2 * (3 / 2 : ℝ) + -1) * (3 / 2)⁻¹ * (3 / 2)) • p.1.1.1 = (2 : ℝ) • p.1.1.1
        rw [show (2 * (3 / 2 : ℝ) + -1) * (3 / 2)⁻¹ * (3 / 2) = 2 by norm_num]
      · rfl
    have hn2 : ‖(2 : ℝ) • p.1.1.1‖ = 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
    rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, hg2 _ (by linarith only [hn2]), smul_smul,
      mul_inv_cancel₀ hrtop_pos.ne', one_smul, smul_smul, show r_top * 2 = r_B by dsimp [r_top, r_B]; ring]
    have hrb_lt64 : ‖r_B • p.1.1.1‖ < 1 / 64 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [r_B]; positivity), hp1, mul_one]
      dsimp [r_B]; linarith only [hR_le]
    rw [torusLocalChart4D_topChartPsi hε hrb_lt64]
    have haff_le12 : ‖(euc4ToEuc2Prod (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1))).1‖ ≤ 1 / 2 := by
      simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hcn : ‖pantsBBaseCenter‖ = 1 / 8 := by
        have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
        nlinarith only [hsq, norm_nonneg pantsBBaseCenter]
      calc ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ ‖pantsBBaseCenter‖ + ‖r_B • p.1.1.1‖ := norm_add_le _ _
        _ ≤ 1 / 2 := by linarith only [hcn, hrb_lt64]
    have hthin_eq : thinNormalMap4D symCs (1 / 2) (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) =
        euc2ProdToEuc4 (pantsBBaseCenter + r_B • p.1.1.1, symCs • p.1.2.1) := by
      rw [thinNormalMap4D_eq_scaleV4D_of_le (by norm_num) haff_le12]
      unfold scaleV4D affDisc4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hthin_eq]
    have hneg_ge : 1 / 6 ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg‖ := by
      have h0 : |(pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) 0| ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) (0 : Fin 2)
      have hr0_le : |(r_B • p.1.1.1) 0| < 1 / 64 := lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_B • p.1.1.1) (0 : Fin 2)) hrb_lt64
      have hv0 : (pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) 0 = 1 / 8 + (r_B • p.1.1.1) 0 - 1 / 3 := by
        simp [pantsBBaseCenter, pantsHoleNeg]
      rw [hv0] at h0; linarith only [(abs_le.mp h0).1, (abs_lt.mp hr0_le).2]
    have hpos_ge : 3 / 10 ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32‖ := by
      have h0 : |(pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) 0| ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) (0 : Fin 2)
      have hr0_le : |(r_B • p.1.1.1) 0| < 1 / 64 := lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_B • p.1.1.1) (0 : Fin 2)) hrb_lt64
      have hv0 : (pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) 0 = 1 / 8 + (r_B • p.1.1.1) 0 + 1 / 5 := by
        simp [pantsBBaseCenter, pantsHolePos32]
      rw [hv0] at h0; linarith only [(abs_le.mp h0).2, (abs_lt.mp hr0_le).1]
    have hv_le : ‖symCs • p.1.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, hp2]
    rw [hFbase_pants _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simpa [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using haff_le12)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hneg_ge) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hpos_ge)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le), euc4ToEuc2Prod_euc2ProdToEuc4]
    rfl
  -- Open seam zone `W_seam := W_tor ∩ {w | SymTorusInvariant R_tube w ∧ θ₀ < -1/2 ∧ w ∉ K_base3}`!
  let W_seam : Set Euc4 := W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧ w ∉ K_base3}
  have hWseam_open : IsOpen W_seam := by
    have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hEq : W_seam = (W_tor ∩ {w | SymTorusInvariant R_tube w}) ∩
        (torusThickOpenDom ∩ {w | (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)}) ∩ K_base3ᶜ := by
      ext w; simp only [W_seam, mem_inter_iff, mem_compl_iff, mem_setOf_eq]
      exact ⟨fun ⟨hW, hS, hθ, hK⟩ => ⟨⟨⟨hW, hS⟩, hS.1, hθ⟩, hK⟩,
        fun ⟨⟨⟨hW, hS⟩, _, hθ⟩, hK⟩ => ⟨hW, hS, hθ, hK⟩⟩
    rw [hEq]
    exact ((hWtor_open.inter (isOpen_symTorusInvariant R_tube)).inter
      (hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter hKbase3_closed.isOpen_compl
  let V_seam : Set M := V_amb ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open (inter_subset_left.trans hW_sub_dom))
  have hbB_mem_Kbase3 : ∀ p : attachingRegion,
      F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) ∈ modelPuncturedTorus4D ∧
      F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) ∈ K_base3 := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrb_lt64 : ‖r_B • p.1.1.1‖ < 1 / 64 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [r_B]; positivity), hp1, mul_one]; dsimp [r_B]; linarith only [hR_le]
    have hcn : ‖pantsBBaseCenter‖ = 1 / 8 := by
      have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
      nlinarith only [hsq, norm_nonneg pantsBBaseCenter]
    have hu_le1 : ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ 1 := by
      calc ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ ‖pantsBBaseCenter‖ + ‖r_B • p.1.1.1‖ := norm_add_le _ _
        _ ≤ 1 := by linarith only [hcn, hrb_lt64]
    let q : StandardHandle := (⟨pantsBBaseCenter + r_B • p.1.1.1, mem_closedBall_zero_iff.mpr hu_le1⟩, p.1.2)
    have hq_aff : handleToEuc4 q = affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1) := by
      simp [q, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hq_P3 : q ∈ P_pants3 := by
      refine ⟨?_, ?_, ?_⟩
      · have h0 : |(pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) 0| ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) (0 : Fin 2)
        have hr0_le : |(r_B • p.1.1.1) 0| < 1 / 64 := lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_B • p.1.1.1) (0 : Fin 2)) hrb_lt64
        have hv0 : (pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) 0 = 1 / 8 + (r_B • p.1.1.1) 0 - 1 / 3 := by
          simp [pantsBBaseCenter, pantsHoleNeg]
        rw [hv0] at h0; change 1 / 6 ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg‖
        linarith only [(abs_le.mp h0).1, (abs_lt.mp hr0_le).2]
      · have h0 : |(pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) 0| ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) (0 : Fin 2)
        have hr0_le : |(r_B • p.1.1.1) 0| < 1 / 64 := lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_B • p.1.1.1) (0 : Fin 2)) hrb_lt64
        have hv0 : (pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) 0 = 1 / 8 + (r_B • p.1.1.1) 0 + 1 / 5 := by
          simp [pantsBBaseCenter, pantsHolePos32]
        rw [hv0] at h0; change 3 / 10 ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32‖
        linarith only [(abs_le.mp h0).2, (abs_lt.mp hr0_le).1]
      · change r_B ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsBBaseCenter‖
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [r_B]; positivity), hp1, mul_one]
    have ha := hAnn_props (z := euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]; norm_num)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2)
    have hEq_m : S.torusMap j (torusLocalChart4D (F_in4 (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1)))) =
        S.torusMap j (F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1))) :=
      (hAgree_out p).trans (hb_B p)
    have htor_eq : F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) =
        torusLocalChart4D (F_in4 (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1))) := by
      -- Prove directly via `hAgree_out` inner equality!
      have hthin_eq : thinNormalMap4D symCs (1 / 2) (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) =
          euc2ProdToEuc4 (pantsBBaseCenter + r_B • p.1.1.1, symCs • p.1.2.1) := by
        rw [thinNormalMap4D_eq_scaleV4D_of_le (by norm_num) (by
          simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          calc ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ ‖pantsBBaseCenter‖ + ‖r_B • p.1.1.1‖ := norm_add_le _ _
            _ ≤ 1 / 2 := by linarith only [hcn, hrb_lt64])]
        unfold scaleV4D affDisc4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hv_le : ‖symCs • p.1.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p.1.2.2]
      have h1 : F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) =
          torusLocalChart4D (euc2ProdToEuc4 (topChartPsi ε (r_B • p.1.1.1), symCs • p.1.2.1)) := by
        dsimp only [F_thin]; rw [hthin_eq, hFbase_pants _ (by
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            calc ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ ‖pantsBBaseCenter‖ + ‖r_B • p.1.1.1‖ := norm_add_le _ _
              _ ≤ 1 / 2 := by linarith only [hcn, hrb_lt64])
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq_P3.1)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq_P3.2.1)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le),
          euc4ToEuc2Prod_euc2ProdToEuc4, torusLocalChart4D_topChartPsi hε hrb_lt64]; rfl
      rw [h1]
      congr 1; dsimp only [F_in4, liftTop]
      have hrad : radAff4D 2 (-1) (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1)) = euc2ProdToEuc4 ((2 : ℝ) • p.1.1.1, p.1.2.1) := by
        unfold radAff4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one, smul_smul]
        congr 1; apply Prod.ext
        · change ((2 * (3 / 2 : ℝ) + -1) * (3 / 2)⁻¹ * (3 / 2)) • p.1.1.1 = (2 : ℝ) • p.1.1.1
          rw [show (2 * (3 / 2 : ℝ) + -1) * (3 / 2)⁻¹ * (3 / 2) = 2 by norm_num]
        · rfl
      have hn2 : ‖(2 : ℝ) • p.1.1.1‖ = 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, hg2 _ (by linarith only [hn2]), smul_smul,
        mul_inv_cancel₀ hrtop_pos.ne', one_smul, smul_smul, show r_top * 2 = r_B by dsimp [r_top, r_B]; ring]
    exact ⟨htor_eq ▸ ha.2.2.2.2.2.2.1, ⟨handleToEuc4 q, ⟨q, hq_P3, rfl⟩, by rw [hq_aff]⟩⟩
  -- Open interior of `D_tube` lands inside `(S.torusMap j '' W_seam) ∪ C_B.openInt`!
  have hChart_theta0_lt : ∀ {q : Euc4}, ‖(euc4ToEuc2Prod q).1‖ ≤ 1 / 8 → ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      (torusThickInvTheta (torusLocalChart4D q)) 0 < -(1 / 2 : ℝ) := fun {q} hq1 hq2 => by
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv := torusThickInv_leftInverse hθ1 hφ1 hq2
    have hinv_θ : torusThickInvTheta (torusLocalChart4D q) = rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0 := hinv.1
    rw [hinv_θ]
    simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero]
    have hα0 : |(euc4ToEuc2Prod q).1 0| ≤ 1 / 8 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
    have hα2 : ((euc4ToEuc2Prod q).1 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hα0, abs_nonneg ((euc4ToEuc2Prod q).1 0)]
    linarith only [Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod q).1 0), hα2]
  have hDtube_open_Wseam : D_tube.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' W_seam) ∪ (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    refine hDtube_open.trans (Set.union_subset_union_left _ ?_)
    rintro _ ⟨w, ⟨hW, hS, hor⟩, rfl⟩
    rcases hor with ⟨hv0, hθ0⟩ | ⟨q, ⟨hq1, hq2⟩, rfl⟩
    · exact ⟨w, ⟨hW, hS, hθ0, fun hwK => hKbase3_no_neg w hwK hS.1 hv0 hθ0⟩, rfl⟩
    · exact ⟨torusLocalChart4D q, ⟨hW, hS, hChart_theta0_lt (by linarith only [hq1, hR_le]) hq2.le,
        hChart_avoid_Kbase3 hq2.le (Or.inl (by dsimp [r_top]; linarith only [hq1, hR0]))⟩, rfl⟩
  have hOut_open_Wseam : F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ S.torusMap j '' W_seam := by
    rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_props h1 h2.le hv
    exact ⟨_, ⟨htor_sub_W ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1,
      hChart_theta0_lt (by dsimp [r_top] at ha; linarith only [ha.2.2.2.1, hR_le])
        (ha.2.2.2.2.1.trans (symCs_le.trans (by norm_num))),
      ha.2.2.2.2.2.2.2.2 h2⟩, rfl⟩
  have hWseam_disj_bB : Disjoint (S.torusMap j '' W_seam) (Set.range b_B.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ⟨p, hpb⟩
    rw [hb_B p] at hpb
    have hwEq := htor_injW hw.1 (htor_sub_W (hbB_mem_Kbase3 p).1) hpb.symm
    exact hw.2.2.2 (hwEq ▸ (hbB_mem_Kbase3 p).2)
  have hVseam_btube : Set.range b_tube.map ⊆ V_seam := by
    rintro _ ⟨p, rfl⟩
    rw [← hAgree_in p]
    have hhp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    have hhp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
    have ha := hAnn_props hhp1.ge (hhp1.le.trans (by norm_num)) hhp2
    exact ⟨hVamb_tor ⟨_, ha.2.2.2.2.2.2.1, rfl⟩,
      hOut_open_Wseam ⟨handleToEuc4 p.1, ⟨hhp1.ge, by linarith only [hhp1], hhp2⟩, rfl⟩⟩
  have hDisj_in_out : Disjoint (D_tube.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]; rintro y hy ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_props h1 h2 hv
    rcases hDtube_open hy with ⟨w, ⟨hW, _, hor⟩, hwEq⟩ | hCB
    · have hw_eq := htor_injW hW (htor_sub_W ha.2.2.2.2.2.2.1) hwEq
      rcases hor with ⟨hv0, _⟩ | ⟨q, ⟨hq1, hq2⟩, hEq⟩
      · have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_in4 z)).1 0) torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
          nlinarith only [hsq, norm_nonneg torusAntiE0]
        have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_in4 z)).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hinv := torusThickInv_leftInverse hθ1 hφ1 (ha.2.2.2.2.1.trans (symCs_le.trans (by norm_num)))
        have hinv_v : torusThickInvV (torusLocalChart4D (F_in4 z)) = (euc4ToEuc2Prod (F_in4 z)).2 := hinv.2.2
        rw [hw_eq, hinv_v] at hv0
        linarith only [hv0, ha.2.2.2.2.2.1]
      · have hq_eq : q = F_in4 z := torusLocalChart4D_injOn
          ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le],
           by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le],
           by linarith only [hq2]⟩
          ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; dsimp [r_top] at ha; linarith only [h, ha.2.2.2.1, hR_le],
           by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; dsimp [r_top] at ha; linarith only [h, ha.2.2.2.1, hR_le],
           by linarith only [ha.2.2.2.2.1, symCs_le]⟩ (hEq.trans hw_eq)
        rw [hq_eq] at hq1; linarith only [hq1, ha.2.2.1]
    · exact Set.disjoint_left.mp hCB_disj hCB (by
        rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, ha.2.2.2.2.2.2.1, rfl⟩))
  have hOut_disj_K : Disjoint (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K := by
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩ hyK
    have ha := hAnn_props h1 h2 hv
    exact Set.disjoint_left.mp S.toThickened.disjoint_K (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, ha.2.2.2.2.2.2.1, rfl⟩)) hyK
  have hIn_disj_bout : Disjoint (D_tube.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_B.map) := by
    rw [Set.disjoint_left]; rintro y hy ⟨p, hpb⟩
    rcases hDtube_open_Wseam hy with hyW | hCB
    · exact Set.disjoint_left.mp hWseam_disj_bB hyW ⟨p, hpb⟩
    · rw [hb_B p] at hpb
      exact Set.disjoint_left.mp hCB_disj hCB (by
        rw [← hpb, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (hbB_mem_Kbase3 p).1, rfl⟩))
  obtain ⟨D, hD_rng, hD_open⟩ := attachSmoothAnnulus4D D_tube hUout_open hOut_sub hFout_cd hFout_bij
    hFout_inj hAgree_in hAgree_out hDisj_in_out hOut_disj_K hIn_disj_bout
    (hWseam_disj_bB.mono_left hOut_open_Wseam) V_seam hVseam_open hVseam_btube
    (hVamb_K.mono_left inter_subset_left) (hWseam_disj_bB.mono_left inter_subset_right)
  refine ⟨D, ?_, ?_, ?_⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨_, ⟨w, hw, rfl⟩⟩)
    · exact hDtube_rng_inv hyIn
    · have ha := hAnn_props h1 h2 hv
      exact Or.inl ⟨_, ⟨htor_sub_W ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨hV, _⟩)
    · exact hDtube_rng_M hyIn
    · have ha := hAnn_props h1 h2 hv
      exact Or.inl (Or.inl ⟨_, ha.2.2.2.2.2.2.1, rfl⟩)
    · exact Or.inr hV
  · refine hD_open.trans ?_
    rintro y ((hyIn | hyOut) | ⟨_, hyW⟩)
    · exact hDtube_open_Wseam hyIn
    · exact Or.inl (hOut_open_Wseam hyOut)
    · exact Or.inl hyW

end TopCollarAndRoofCapB

end Poincare4DModern.Core
