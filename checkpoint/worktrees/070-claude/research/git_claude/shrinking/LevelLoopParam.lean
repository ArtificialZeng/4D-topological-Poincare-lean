import LevelLoop

/-!
# A parametrization of the original level loop (CL-003-LEVELLOOPPARAM)

The original polygonal loop `levelLoop` (`LevelLoop.lean`, twelve pieces: four strands, four hook legs, two bars,
two connectors) is a simple closed curve: `exists_levelLoop_param` gives a continuous injective map
`Real.Angle → Real.Angle × ℂ` with range exactly `levelLoop`.

Construction: the traversal of the packet (`coord/dispatch/claude-level-tube/BRIEF.md`), starting at `(1/8, lq)`:
piece `j` is affine on `σ ∈ [j - 1, j]`; the chain `g` is continuous on `ℝ`; `g 0 = g 12`; the circle map is
`AddCircle.liftIco` of `u ↦ g (6 u / π)`.  Injectivity: an explicit left inverse `hInv` on the image of `[0, 12)`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Real

/-! ### The twelve pieces -/

/-- Slope of the strand pieces. -/
def LPs : ℝ := π - 3 / 8

def P1 (σ : ℝ) : Real.Angle × ℂ := lpt (1 / 8) (((1 - 2 * σ) / 4 : ℝ) : ℂ)
def P2 (σ : ℝ) : Real.Angle × ℂ := lpt (1 / 8 - (σ - 1) / 2) (-lq)
def P3 (σ : ℝ) : Real.Angle × ℂ := lpt (-(3 / 8) - (σ - 2) * LPs) (-lq)
def P4 (σ : ℝ) : Real.Angle × ℂ := lpt (π - (σ - 3) * LPs) (-lq)
def P5 (σ : ℝ) : Real.Angle × ℂ := lpt (3 / 8) ((1 - (5 - σ)) • (-liq) + (5 - σ) • (-lq))
def P6 (σ : ℝ) : Real.Angle × ℂ := lpt (3 / 8 - (σ - 5) / 2) (-liq)
def P7 (σ : ℝ) : Real.Angle × ℂ := lpt (-(1 / 8)) (((-(1 / 4) + (σ - 6) / 2 : ℝ) : ℂ) * Complex.I)
def P8 (σ : ℝ) : Real.Angle × ℂ := lpt (-(1 / 8) + (σ - 7) / 2) liq
def P9 (σ : ℝ) : Real.Angle × ℂ := lpt (3 / 8) ((1 - (σ - 8)) • liq + (σ - 8) • lq)
def P10 (σ : ℝ) : Real.Angle × ℂ := lpt (3 / 8 + (σ - 9) * LPs) lq
def P11 (σ : ℝ) : Real.Angle × ℂ := lpt (-π + (σ - 10) * LPs) lq
def P12 (σ : ℝ) : Real.Angle × ℂ := lpt (-(3 / 8) + (σ - 11) / 2) lq

theorem LPs_pos : 0 < LPs := by unfold LPs; linarith [Real.two_le_pi]

theorem continuous_lpt' {f : ℝ → ℝ} {g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun σ => lpt (f σ) (g σ) :=
  (Real.Angle.continuous_coe.comp hf).prodMk hg

theorem continuous_P1 : Continuous P1 :=
  continuous_lpt' continuous_const (Complex.continuous_ofReal.comp
    ((continuous_const.sub (continuous_const.mul continuous_id)).div_const _))
theorem continuous_P2 : Continuous P2 :=
  continuous_lpt' (continuous_const.sub ((continuous_id.sub continuous_const).div_const _)) continuous_const
theorem continuous_P3 : Continuous P3 :=
  continuous_lpt' (continuous_const.sub ((continuous_id.sub continuous_const).mul continuous_const)) continuous_const
theorem continuous_P4 : Continuous P4 :=
  continuous_lpt' (continuous_const.sub ((continuous_id.sub continuous_const).mul continuous_const)) continuous_const
theorem continuous_P5 : Continuous P5 :=
  continuous_lpt' continuous_const (((continuous_const.sub (continuous_const.sub continuous_id)).smul continuous_const).add
    ((continuous_const.sub continuous_id).smul continuous_const))
theorem continuous_P6 : Continuous P6 :=
  continuous_lpt' (continuous_const.sub ((continuous_id.sub continuous_const).div_const _)) continuous_const
theorem continuous_P7 : Continuous P7 :=
  continuous_lpt' continuous_const ((Complex.continuous_ofReal.comp
    (continuous_const.add ((continuous_id.sub continuous_const).div_const _))).mul continuous_const)
theorem continuous_P8 : Continuous P8 :=
  continuous_lpt' (continuous_const.add ((continuous_id.sub continuous_const).div_const _)) continuous_const
theorem continuous_P9 : Continuous P9 :=
  continuous_lpt' continuous_const (((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
    ((continuous_id.sub continuous_const).smul continuous_const))
theorem continuous_P10 : Continuous P10 :=
  continuous_lpt' (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)) continuous_const
theorem continuous_P11 : Continuous P11 :=
  continuous_lpt' (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)) continuous_const
theorem continuous_P12 : Continuous P12 :=
  continuous_lpt' (continuous_const.add ((continuous_id.sub continuous_const).div_const _)) continuous_const

/-! ### Junctions -/

theorem coe_neg_pi' : ((-π : ℝ) : Real.Angle) = ((π : ℝ) : Real.Angle) := by
  rw [Real.Angle.coe_neg, Real.Angle.neg_coe_pi]

theorem lq_eq : lq = (((1 / 4 : ℝ)) : ℂ) := rfl

theorem j1 : P1 1 = P2 1 := by
  unfold P1 P2 lpt; refine Prod.ext (by norm_num) ?_; simp [lq]; norm_num
theorem j2 : P2 2 = P3 2 := by unfold P2 P3 lpt; refine Prod.ext (by norm_num) rfl
theorem j3 : P3 3 = P4 3 := by
  unfold P3 P4 lpt; refine Prod.ext ?_ rfl
  show ((-(3 / 8) - (3 - 2) * LPs : ℝ) : Real.Angle) = ((π - (3 - 3) * LPs : ℝ) : Real.Angle)
  rw [show -(3 / 8) - (3 - 2) * LPs = -π by unfold LPs; ring, show π - (3 - 3) * LPs = π by ring, coe_neg_pi']
theorem j4 : P4 4 = P5 4 := by
  unfold P4 P5 lpt; refine Prod.ext ?_ ?_
  · show ((π - (4 - 3) * LPs : ℝ) : Real.Angle) = ((3 / 8 : ℝ) : Real.Angle)
    rw [show π - (4 - 3) * LPs = 3 / 8 by unfold LPs; ring]
  · show -lq = (1 - (5 - 4)) • (-liq) + (5 - 4 : ℝ) • (-lq)
    norm_num
theorem j5 : P5 5 = P6 5 := by
  unfold P5 P6 lpt; refine Prod.ext (by norm_num) ?_
  show (1 - (5 - 5)) • (-liq) + (5 - 5 : ℝ) • (-lq) = -liq
  norm_num
theorem j6 : P6 6 = P7 6 := by
  unfold P6 P7 lpt; refine Prod.ext (by norm_num) ?_
  show -liq = (((-(1 / 4) + (6 - 6) / 2 : ℝ) : ℂ) * Complex.I)
  simp [liq]
theorem j7 : P7 7 = P8 7 := by
  unfold P7 P8 lpt; refine Prod.ext (by norm_num) ?_
  show (((-(1 / 4) + (7 - 6) / 2 : ℝ) : ℂ) * Complex.I) = liq
  simp [liq]; norm_num
theorem j8 : P8 8 = P9 8 := by
  unfold P8 P9 lpt; refine Prod.ext (by norm_num) ?_
  show liq = (1 - (8 - 8)) • liq + (8 - 8 : ℝ) • lq
  norm_num
theorem j9 : P9 9 = P10 9 := by
  unfold P9 P10 lpt; refine Prod.ext (by norm_num) ?_
  show (1 - (9 - 8)) • liq + (9 - 8 : ℝ) • lq = lq
  norm_num
theorem j10 : P10 10 = P11 10 := by
  unfold P10 P11 lpt; refine Prod.ext ?_ rfl
  show ((3 / 8 + (10 - 9) * LPs : ℝ) : Real.Angle) = ((-π + (10 - 10) * LPs : ℝ) : Real.Angle)
  rw [show 3 / 8 + (10 - 9) * LPs = π by unfold LPs; ring, show -π + (10 - 10) * LPs = -π by ring, coe_neg_pi']
theorem j11 : P11 11 = P12 11 := by
  unfold P11 P12 lpt; refine Prod.ext ?_ rfl
  show ((-π + (11 - 10) * LPs : ℝ) : Real.Angle) = ((-(3 / 8) + (11 - 11) / 2 : ℝ) : Real.Angle)
  congr 1; unfold LPs; ring
theorem j12 : P12 12 = P1 0 := by
  unfold P12 P1 lpt; refine Prod.ext (by norm_num) ?_
  simp [lq]

/-! ### The chain -/

def g12 : ℝ → Real.Angle × ℂ := P12
def g11 (σ : ℝ) : Real.Angle × ℂ := if σ ≤ 11 then P11 σ else g12 σ
def g10 (σ : ℝ) : Real.Angle × ℂ := if σ ≤ 10 then P10 σ else g11 σ
def g9 (σ : ℝ) : Real.Angle × ℂ := if σ ≤ 9 then P9 σ else g10 σ
def g8 (σ : ℝ) : Real.Angle × ℂ := if σ ≤ 8 then P8 σ else g9 σ
def g7 (σ : ℝ) : Real.Angle × ℂ := if σ ≤ 7 then P7 σ else g8 σ
def g6 (σ : ℝ) : Real.Angle × ℂ := if σ ≤ 6 then P6 σ else g7 σ
def g5 (σ : ℝ) : Real.Angle × ℂ := if σ ≤ 5 then P5 σ else g6 σ
def g4 (σ : ℝ) : Real.Angle × ℂ := if σ ≤ 4 then P4 σ else g5 σ
def g3 (σ : ℝ) : Real.Angle × ℂ := if σ ≤ 3 then P3 σ else g4 σ
def g2 (σ : ℝ) : Real.Angle × ℂ := if σ ≤ 2 then P2 σ else g3 σ
/-- **The traversal** of the original loop, `σ ∈ [0, 12]`. -/
def gL (σ : ℝ) : Real.Angle × ℂ := if σ ≤ 1 then P1 σ else g2 σ

theorem continuous_step {P G : ℝ → Real.Angle × ℂ} {j : ℝ} (hP : Continuous P) (hG : Continuous G)
    (hj : P j = G j) : Continuous fun σ => if σ ≤ j then P σ else G σ :=
  continuous_if_le continuous_id continuous_const hP.continuousOn hG.continuousOn (fun σ hσ => by
    have h : σ = j := hσ
    rw [h]; exact hj)

theorem g11_eq_P11 {σ : ℝ} (h : σ ≤ 11) : g11 σ = P11 σ := by unfold g11; simp only [h, ↓reduceIte]
theorem g10_eq {σ : ℝ} (h : σ ≤ 10) : g10 σ = P10 σ := by unfold g10; simp only [h, ↓reduceIte]
theorem g9_eq {σ : ℝ} (h : σ ≤ 9) : g9 σ = P9 σ := by unfold g9; simp only [h, ↓reduceIte]
theorem g8_eq {σ : ℝ} (h : σ ≤ 8) : g8 σ = P8 σ := by unfold g8; simp only [h, ↓reduceIte]
theorem g7_eq {σ : ℝ} (h : σ ≤ 7) : g7 σ = P7 σ := by unfold g7; simp only [h, ↓reduceIte]
theorem g6_eq {σ : ℝ} (h : σ ≤ 6) : g6 σ = P6 σ := by unfold g6; simp only [h, ↓reduceIte]
theorem g5_eq {σ : ℝ} (h : σ ≤ 5) : g5 σ = P5 σ := by unfold g5; simp only [h, ↓reduceIte]
theorem g4_eq {σ : ℝ} (h : σ ≤ 4) : g4 σ = P4 σ := by unfold g4; simp only [h, ↓reduceIte]
theorem g3_eq {σ : ℝ} (h : σ ≤ 3) : g3 σ = P3 σ := by unfold g3; simp only [h, ↓reduceIte]
theorem g2_eq {σ : ℝ} (h : σ ≤ 2) : g2 σ = P2 σ := by unfold g2; simp only [h, ↓reduceIte]

theorem continuous_g11 : Continuous g11 := continuous_step continuous_P11 continuous_P12 j11
theorem continuous_g10 : Continuous g10 :=
  continuous_step continuous_P10 continuous_g11 (by rw [g11_eq_P11 (by norm_num)]; exact j10)
theorem continuous_g9 : Continuous g9 :=
  continuous_step continuous_P9 continuous_g10 (by rw [g10_eq (by norm_num)]; exact j9)
theorem continuous_g8 : Continuous g8 :=
  continuous_step continuous_P8 continuous_g9 (by rw [g9_eq (by norm_num)]; exact j8)
theorem continuous_g7 : Continuous g7 :=
  continuous_step continuous_P7 continuous_g8 (by rw [g8_eq (by norm_num)]; exact j7)
theorem continuous_g6 : Continuous g6 :=
  continuous_step continuous_P6 continuous_g7 (by rw [g7_eq (by norm_num)]; exact j6)
theorem continuous_g5 : Continuous g5 :=
  continuous_step continuous_P5 continuous_g6 (by rw [g6_eq (by norm_num)]; exact j5)
theorem continuous_g4 : Continuous g4 :=
  continuous_step continuous_P4 continuous_g5 (by rw [g5_eq (by norm_num)]; exact j4)
theorem continuous_g3 : Continuous g3 :=
  continuous_step continuous_P3 continuous_g4 (by rw [g4_eq (by norm_num)]; exact j3)
theorem continuous_g2 : Continuous g2 :=
  continuous_step continuous_P2 continuous_g3 (by rw [g3_eq (by norm_num)]; exact j2)
theorem continuous_gL : Continuous gL :=
  continuous_step continuous_P1 continuous_g2 (by rw [g2_eq (by norm_num)]; exact j1)

/-! ### The chain on each piece -/

theorem gL_1 {σ : ℝ} (h : σ ≤ 1) : gL σ = P1 σ := by unfold gL; simp only [h, ↓reduceIte]
theorem gL_2 {σ : ℝ} (h1 : 1 < σ) (h2 : σ ≤ 2) : gL σ = P2 σ := by
  unfold gL; simp only [not_le.2 h1, ↓reduceIte]; exact g2_eq h2
theorem gL_3 {σ : ℝ} (h1 : 2 < σ) (h2 : σ ≤ 3) : gL σ = P3 σ := by
  unfold gL g2; simp only [not_le.2 (show 1 < σ by linarith), not_le.2 h1, ↓reduceIte]; exact g3_eq h2
theorem gL_4 {σ : ℝ} (h1 : 3 < σ) (h2 : σ ≤ 4) : gL σ = P4 σ := by
  unfold gL g2 g3
  simp only [not_le.2 (show 1 < σ by linarith), not_le.2 (show 2 < σ by linarith), not_le.2 h1, ↓reduceIte]
  exact g4_eq h2
theorem gL_5 {σ : ℝ} (h1 : 4 < σ) (h2 : σ ≤ 5) : gL σ = P5 σ := by
  unfold gL g2 g3 g4
  simp only [not_le.2 (show 1 < σ by linarith), not_le.2 (show 2 < σ by linarith),
    not_le.2 (show 3 < σ by linarith), not_le.2 h1, ↓reduceIte]
  exact g5_eq h2
theorem gL_6 {σ : ℝ} (h1 : 5 < σ) (h2 : σ ≤ 6) : gL σ = P6 σ := by
  unfold gL g2 g3 g4 g5
  simp only [not_le.2 (show 1 < σ by linarith), not_le.2 (show 2 < σ by linarith),
    not_le.2 (show 3 < σ by linarith), not_le.2 (show 4 < σ by linarith), not_le.2 h1, ↓reduceIte]
  exact g6_eq h2
theorem gL_7 {σ : ℝ} (h1 : 6 < σ) (h2 : σ ≤ 7) : gL σ = P7 σ := by
  unfold gL g2 g3 g4 g5 g6
  simp only [not_le.2 (show 1 < σ by linarith), not_le.2 (show 2 < σ by linarith),
    not_le.2 (show 3 < σ by linarith), not_le.2 (show 4 < σ by linarith), not_le.2 (show 5 < σ by linarith),
    not_le.2 h1, ↓reduceIte]
  exact g7_eq h2
theorem gL_8 {σ : ℝ} (h1 : 7 < σ) (h2 : σ ≤ 8) : gL σ = P8 σ := by
  unfold gL g2 g3 g4 g5 g6 g7
  simp only [not_le.2 (show 1 < σ by linarith), not_le.2 (show 2 < σ by linarith),
    not_le.2 (show 3 < σ by linarith), not_le.2 (show 4 < σ by linarith), not_le.2 (show 5 < σ by linarith),
    not_le.2 (show 6 < σ by linarith), not_le.2 h1, ↓reduceIte]
  exact g8_eq h2
theorem gL_9 {σ : ℝ} (h1 : 8 < σ) (h2 : σ ≤ 9) : gL σ = P9 σ := by
  unfold gL g2 g3 g4 g5 g6 g7 g8
  simp only [not_le.2 (show 1 < σ by linarith), not_le.2 (show 2 < σ by linarith),
    not_le.2 (show 3 < σ by linarith), not_le.2 (show 4 < σ by linarith), not_le.2 (show 5 < σ by linarith),
    not_le.2 (show 6 < σ by linarith), not_le.2 (show 7 < σ by linarith), not_le.2 h1, ↓reduceIte]
  exact g9_eq h2
theorem gL_10 {σ : ℝ} (h1 : 9 < σ) (h2 : σ ≤ 10) : gL σ = P10 σ := by
  unfold gL g2 g3 g4 g5 g6 g7 g8 g9
  simp only [not_le.2 (show 1 < σ by linarith), not_le.2 (show 2 < σ by linarith),
    not_le.2 (show 3 < σ by linarith), not_le.2 (show 4 < σ by linarith), not_le.2 (show 5 < σ by linarith),
    not_le.2 (show 6 < σ by linarith), not_le.2 (show 7 < σ by linarith), not_le.2 (show 8 < σ by linarith),
    not_le.2 h1, ↓reduceIte]
  exact g10_eq h2
theorem gL_11 {σ : ℝ} (h1 : 10 < σ) (h2 : σ ≤ 11) : gL σ = P11 σ := by
  unfold gL g2 g3 g4 g5 g6 g7 g8 g9 g10
  simp only [not_le.2 (show 1 < σ by linarith), not_le.2 (show 2 < σ by linarith),
    not_le.2 (show 3 < σ by linarith), not_le.2 (show 4 < σ by linarith), not_le.2 (show 5 < σ by linarith),
    not_le.2 (show 6 < σ by linarith), not_le.2 (show 7 < σ by linarith), not_le.2 (show 8 < σ by linarith),
    not_le.2 (show 9 < σ by linarith), not_le.2 h1, ↓reduceIte]
  exact g11_eq_P11 h2
theorem gL_12 {σ : ℝ} (h1 : 11 < σ) : gL σ = P12 σ := by
  unfold gL g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  simp only [not_le.2 (show 1 < σ by linarith), not_le.2 (show 2 < σ by linarith),
    not_le.2 (show 3 < σ by linarith), not_le.2 (show 4 < σ by linarith), not_le.2 (show 5 < σ by linarith),
    not_le.2 (show 6 < σ by linarith), not_le.2 (show 7 < σ by linarith), not_le.2 (show 8 < σ by linarith),
    not_le.2 (show 9 < σ by linarith), not_le.2 (show 10 < σ by linarith), not_le.2 h1, ↓reduceIte]
  rfl

theorem gL_1' {σ : ℝ} (h : σ ∈ Icc (0 : ℝ) 1) : gL σ = P1 σ := gL_1 h.2
theorem gL_2' {σ : ℝ} (h : σ ∈ Icc (1 : ℝ) 2) : gL σ = P2 σ := by
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · rw [← h1, gL_1 le_rfl]; exact j1
  · exact gL_2 h1 h.2
theorem gL_3' {σ : ℝ} (h : σ ∈ Icc (2 : ℝ) 3) : gL σ = P3 σ := by
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · rw [← h1, gL_2 (by norm_num) le_rfl]; exact j2
  · exact gL_3 h1 h.2
theorem gL_4' {σ : ℝ} (h : σ ∈ Icc (3 : ℝ) 4) : gL σ = P4 σ := by
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · rw [← h1, gL_3 (by norm_num) le_rfl]; exact j3
  · exact gL_4 h1 h.2
theorem gL_5' {σ : ℝ} (h : σ ∈ Icc (4 : ℝ) 5) : gL σ = P5 σ := by
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · rw [← h1, gL_4 (by norm_num) le_rfl]; exact j4
  · exact gL_5 h1 h.2
theorem gL_6' {σ : ℝ} (h : σ ∈ Icc (5 : ℝ) 6) : gL σ = P6 σ := by
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · rw [← h1, gL_5 (by norm_num) le_rfl]; exact j5
  · exact gL_6 h1 h.2
theorem gL_7' {σ : ℝ} (h : σ ∈ Icc (6 : ℝ) 7) : gL σ = P7 σ := by
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · rw [← h1, gL_6 (by norm_num) le_rfl]; exact j6
  · exact gL_7 h1 h.2
theorem gL_8' {σ : ℝ} (h : σ ∈ Icc (7 : ℝ) 8) : gL σ = P8 σ := by
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · rw [← h1, gL_7 (by norm_num) le_rfl]; exact j7
  · exact gL_8 h1 h.2
theorem gL_9' {σ : ℝ} (h : σ ∈ Icc (8 : ℝ) 9) : gL σ = P9 σ := by
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · rw [← h1, gL_8 (by norm_num) le_rfl]; exact j8
  · exact gL_9 h1 h.2
theorem gL_10' {σ : ℝ} (h : σ ∈ Icc (9 : ℝ) 10) : gL σ = P10 σ := by
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · rw [← h1, gL_9 (by norm_num) le_rfl]; exact j9
  · exact gL_10 h1 h.2
theorem gL_11' {σ : ℝ} (h : σ ∈ Icc (10 : ℝ) 11) : gL σ = P11 σ := by
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · rw [← h1, gL_10 (by norm_num) le_rfl]; exact j10
  · exact gL_11 h1 h.2
theorem gL_12' {σ : ℝ} (h : σ ∈ Icc (11 : ℝ) 12) : gL σ = P12 σ := by
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · rw [← h1, gL_11 (by norm_num) le_rfl]; exact j11
  · exact gL_12 h1

/-! ### The image is the original loop -/

theorem mem_levelLoop_iff (y : Real.Angle × ℂ) : y ∈ levelLoop ↔
    y ∈ lStrandR lq ∨ y ∈ lStrandR (-lq) ∨ y ∈ lStrandL lq ∨ y ∈ lStrandL (-lq) ∨ y ∈ lHookALeg lq ∨
      y ∈ lHookALeg (-lq) ∨ y ∈ lHookABar ∨ y ∈ lHookBLeg liq ∨ y ∈ lHookBLeg (-liq) ∨ y ∈ lHookBBar ∨
        y ∈ lConn liq lq ∨ y ∈ lConn (-liq) (-lq) := by
  simp only [levelLoop, mem_union, or_assoc]

theorem gL_mem {σ : ℝ} (h : σ ∈ Ico (0 : ℝ) 12) : gL σ ∈ levelLoop := by
  have hp := Real.two_le_pi
  have hL : LPs = π - 3 / 8 := rfl
  rw [mem_levelLoop_iff]
  rcases le_or_gt σ 1 with h1 | h1
  · rw [gL_1 h1]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨(1 - 2 * σ) / 4, ⟨by linarith [h.1], by linarith [h.1]⟩, rfl⟩))))))
  rcases le_or_gt σ 2 with h2 | h2
  · rw [gL_2 h1 h2]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨1 / 8 - (σ - 1) / 2, ⟨by linarith, by linarith⟩, rfl⟩)))))
  rcases le_or_gt σ 3 with h3 | h3
  · rw [gL_3 h2 h3]
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨-(3 / 8) - (σ - 2) * LPs, ⟨?_, ?_⟩, rfl⟩)))
    · nlinarith [LPs_pos]
    · nlinarith [LPs_pos]
  rcases le_or_gt σ 4 with h4 | h4
  · rw [gL_4 h3 h4]
    refine Or.inr (Or.inl ⟨π - (σ - 3) * LPs, ⟨?_, ?_⟩, rfl⟩)
    · nlinarith [LPs_pos]
    · nlinarith [LPs_pos]
  rcases le_or_gt σ 5 with h5 | h5
  · rw [gL_5 h4 h5]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨5 - σ, ⟨by linarith, by linarith⟩, rfl⟩))))))))))
  rcases le_or_gt σ 6 with h6 | h6
  · rw [gL_6 h5 h6]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨3 / 8 - (σ - 5) / 2, ⟨by linarith, by linarith⟩, rfl⟩))))))))
  rcases le_or_gt σ 7 with h7 | h7
  · rw [gL_7 h6 h7]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨-(1 / 4) + (σ - 6) / 2, ⟨by linarith, by linarith⟩, rfl⟩)))))))))
  rcases le_or_gt σ 8 with h8 | h8
  · rw [gL_8 h7 h8]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨-(1 / 8) + (σ - 7) / 2, ⟨by linarith, by linarith⟩, rfl⟩)))))))
  rcases le_or_gt σ 9 with h9 | h9
  · rw [gL_9 h8 h9]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨σ - 8, ⟨by linarith, by linarith⟩, rfl⟩))))))))))
  rcases le_or_gt σ 10 with h10 | h10
  · rw [gL_10 h9 h10]
    refine Or.inl ⟨3 / 8 + (σ - 9) * LPs, ⟨?_, ?_⟩, rfl⟩
    · nlinarith [LPs_pos]
    · nlinarith [LPs_pos]
  rcases le_or_gt σ 11 with h11 | h11
  · rw [gL_11 h10 h11]
    refine Or.inr (Or.inr (Or.inl ⟨-π + (σ - 10) * LPs, ⟨?_, ?_⟩, rfl⟩))
    · nlinarith [LPs_pos]
    · nlinarith [LPs_pos]
  · rw [gL_12 h11]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨-(3 / 8) + (σ - 11) / 2, ⟨by linarith, by linarith [h.2]⟩, rfl⟩))))

theorem gL_surj {y : Real.Angle × ℂ} (hy : y ∈ levelLoop) : ∃ σ ∈ Ico (0 : ℝ) 12, gL σ = y := by
  have hp := Real.two_le_pi
  have hL := LPs_pos
  have hLe : LPs = π - 3 / 8 := rfl
  rw [mem_levelLoop_iff] at hy
  rcases hy with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ |
    ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · -- strand R at lq: P10
    have hσ1 : 0 ≤ (t - 3 / 8) / LPs := div_nonneg (by linarith [ht.1]) hL.le
    have hσ2 : (t - 3 / 8) / LPs ≤ 1 := (div_le_one hL).2 (by linarith [ht.2])
    refine ⟨9 + (t - 3 / 8) / LPs, ⟨by linarith, by linarith⟩, ?_⟩
    rw [gL_10' ⟨by linarith, by linarith⟩]
    unfold P10
    rw [show 3 / 8 + (9 + (t - 3 / 8) / LPs - 9) * LPs = t by field_simp; ring]
  · -- strand R at -lq: P4
    have hσ1 : 0 ≤ (π - t) / LPs := div_nonneg (by linarith [ht.2]) hL.le
    have hσ2 : (π - t) / LPs ≤ 1 := (div_le_one hL).2 (by linarith [ht.1])
    refine ⟨3 + (π - t) / LPs, ⟨by linarith, by linarith⟩, ?_⟩
    rw [gL_4' ⟨by linarith, by linarith⟩]
    unfold P4
    rw [show π - (3 + (π - t) / LPs - 3) * LPs = t by field_simp; ring]
  · -- strand L at lq: P11
    have hσ1 : 0 ≤ (t + π) / LPs := div_nonneg (by linarith [ht.1]) hL.le
    have hσ2 : (t + π) / LPs ≤ 1 := (div_le_one hL).2 (by linarith [ht.2])
    refine ⟨10 + (t + π) / LPs, ⟨by linarith, by linarith⟩, ?_⟩
    rw [gL_11' ⟨by linarith, by linarith⟩]
    unfold P11
    rw [show -π + (10 + (t + π) / LPs - 10) * LPs = t by field_simp; ring]
  · -- strand L at -lq: P3
    have hσ1 : 0 ≤ (-(3 / 8) - t) / LPs := div_nonneg (by linarith [ht.2]) hL.le
    have hσ2 : (-(3 / 8) - t) / LPs ≤ 1 := (div_le_one hL).2 (by linarith [ht.1])
    refine ⟨2 + (-(3 / 8) - t) / LPs, ⟨by linarith, by linarith⟩, ?_⟩
    rw [gL_3' ⟨by linarith, by linarith⟩]
    unfold P3
    rw [show -(3 / 8) - (2 + (-(3 / 8) - t) / LPs - 2) * LPs = t by field_simp; ring]
  · -- hook-A leg at lq: P12, or the base point
    rcases eq_or_lt_of_le ht.2 with h | h
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
      rw [gL_1 (by norm_num), h, ← j12]
      unfold P12; norm_num
    · refine ⟨11 + 2 * (t + 3 / 8), ⟨by linarith [ht.1], by linarith⟩, ?_⟩
      rw [gL_12' ⟨by linarith [ht.1], by linarith⟩]
      unfold P12
      rw [show -(3 / 8) + (11 + 2 * (t + 3 / 8) - 11) / 2 = t by ring]
  · -- hook-A leg at -lq: P2
    refine ⟨1 + 2 * (1 / 8 - t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [gL_2' ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    unfold P2
    rw [show 1 / 8 - (1 + 2 * (1 / 8 - t) - 1) / 2 = t by ring]
  · -- hook-A bar: P1
    refine ⟨(1 - 4 * t) / 2, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [gL_1' ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    unfold P1
    rw [show (1 - 2 * ((1 - 4 * t) / 2)) / 4 = t by ring]
  · -- hook-B leg at liq: P8
    refine ⟨7 + 2 * (t + 1 / 8), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [gL_8' ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    unfold P8
    rw [show -(1 / 8) + (7 + 2 * (t + 1 / 8) - 7) / 2 = t by ring]
  · -- hook-B leg at -liq: P6
    refine ⟨5 + 2 * (3 / 8 - t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [gL_6' ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    unfold P6
    rw [show 3 / 8 - (5 + 2 * (3 / 8 - t) - 5) / 2 = t by ring]
  · -- hook-B bar: P7
    refine ⟨6 + 2 * (t + 1 / 4), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [gL_7' ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    unfold P7
    rw [show -(1 / 4) + (6 + 2 * (t + 1 / 4) - 6) / 2 = t by ring]
  · -- connector at +: P9
    refine ⟨8 + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [gL_9' ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    unfold P9
    rw [show 8 + t - 8 = t by ring]
  · -- connector at -: P5
    refine ⟨5 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [gL_5' ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    unfold P5
    rw [show 5 - (5 - t) = t by ring]

theorem gL_image : gL '' Ico (0 : ℝ) 12 = levelLoop := by
  ext y
  constructor
  · rintro ⟨σ, hσ, rfl⟩; exact gL_mem hσ
  · intro hy; obtain ⟨σ, hσ, h⟩ := gL_surj hy; exact ⟨σ, hσ, h⟩

/-! ### The explicit left inverse -/

def C1 (q : Real.Angle × ℂ) : Prop := q.1.toReal = 1 / 8 ∧ q.2.im = 0 ∧ |q.2.re| ≤ 1 / 4
def C2 (q : Real.Angle × ℂ) : Prop := q.1.toReal = -(1 / 8) ∧ q.2.re = 0 ∧ |q.2.im| ≤ 1 / 4
def C3 (q : Real.Angle × ℂ) : Prop :=
  q.1.toReal = 3 / 8 ∧ q.2.re + q.2.im = 1 / 4 ∧ 0 ≤ q.2.re ∧ q.2.re ≤ 1 / 4
def C4 (q : Real.Angle × ℂ) : Prop :=
  q.1.toReal = 3 / 8 ∧ q.2.re + q.2.im = -(1 / 4) ∧ -(1 / 4) ≤ q.2.re ∧ q.2.re ≤ 0

open Classical in
/-- **The left inverse** of the traversal on its image (a decision tree on the point). -/
def hInv (q : Real.Angle × ℂ) : ℝ :=
  if C1 q then (1 - 4 * q.2.re) / 2
  else if C2 q then 6 + 2 * (q.2.im + 1 / 4)
  else if C3 q then 8 + 4 * q.2.re
  else if C4 q then 5 + 4 * q.2.re
  else if q.2 = lq then
    (if 3 / 8 < q.1.toReal then 9 + (q.1.toReal - 3 / 8) / LPs
      else if q.1.toReal ≤ -(3 / 8) then 10 + (q.1.toReal + π) / LPs else 11 + 2 * (q.1.toReal + 3 / 8))
  else if q.2 = -lq then
    (if 3 / 8 ≤ q.1.toReal then 3 + (π - q.1.toReal) / LPs
      else if q.1.toReal < -(3 / 8) then 2 + (-(3 / 8) - q.1.toReal) / LPs else 1 + 2 * (1 / 8 - q.1.toReal))
  else if q.2 = -liq then 5 + 2 * (3 / 8 - q.1.toReal)
  else 7 + 2 * (q.1.toReal + 1 / 8)

section Branches
variable {q : Real.Angle × ℂ}

theorem hInv_1 (h : C1 q) : hInv q = (1 - 4 * q.2.re) / 2 := by unfold hInv; simp only [h, ↓reduceIte]
theorem hInv_2 (h1 : ¬C1 q) (h : C2 q) : hInv q = 6 + 2 * (q.2.im + 1 / 4) := by
  unfold hInv; simp only [h1, h, ↓reduceIte]
theorem hInv_3 (h1 : ¬C1 q) (h2 : ¬C2 q) (h : C3 q) : hInv q = 8 + 4 * q.2.re := by
  unfold hInv; simp only [h1, h2, h, ↓reduceIte]
theorem hInv_4 (h1 : ¬C1 q) (h2 : ¬C2 q) (h3 : ¬C3 q) (h : C4 q) : hInv q = 5 + 4 * q.2.re := by
  unfold hInv; simp only [h1, h2, h3, h, ↓reduceIte]
theorem hInv_5 (h1 : ¬C1 q) (h2 : ¬C2 q) (h3 : ¬C3 q) (h4 : ¬C4 q) (h : q.2 = lq) :
    hInv q = (if 3 / 8 < q.1.toReal then 9 + (q.1.toReal - 3 / 8) / LPs
      else if q.1.toReal ≤ -(3 / 8) then 10 + (q.1.toReal + π) / LPs else 11 + 2 * (q.1.toReal + 3 / 8)) := by
  unfold hInv; simp only [h1, h2, h3, h4, eq_true h, ↓reduceIte]
theorem hInv_6 (h1 : ¬C1 q) (h2 : ¬C2 q) (h3 : ¬C3 q) (h4 : ¬C4 q) (h5 : q.2 ≠ lq) (h : q.2 = -lq) :
    hInv q = (if 3 / 8 ≤ q.1.toReal then 3 + (π - q.1.toReal) / LPs
      else if q.1.toReal < -(3 / 8) then 2 + (-(3 / 8) - q.1.toReal) / LPs else 1 + 2 * (1 / 8 - q.1.toReal)) := by
  unfold hInv; simp only [h1, h2, h3, h4, h5, eq_true h, ↓reduceIte]
theorem hInv_7 (h1 : ¬C1 q) (h2 : ¬C2 q) (h3 : ¬C3 q) (h4 : ¬C4 q) (h5 : q.2 ≠ lq) (h6 : q.2 ≠ -lq)
    (h : q.2 = -liq) : hInv q = 5 + 2 * (3 / 8 - q.1.toReal) := by
  unfold hInv; simp only [h1, h2, h3, h4, h5, h6, eq_true h, ↓reduceIte]
theorem hInv_8 (h1 : ¬C1 q) (h2 : ¬C2 q) (h3 : ¬C3 q) (h4 : ¬C4 q) (h5 : q.2 ≠ lq) (h6 : q.2 ≠ -lq)
    (h7 : q.2 ≠ -liq) : hInv q = 7 + 2 * (q.1.toReal + 1 / 8) := by
  unfold hInv; simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

end Branches

theorem toReal_lpt {t : ℝ} {w : ℂ} (h1 : -π < t) (h2 : t ≤ π) : (lpt t w).1.toReal = t :=
  Real.Angle.toReal_coe_eq_self_iff.2 ⟨h1, h2⟩

theorem lq_re : lq.re = 1 / 4 := by simp [lq]
theorem lq_im : lq.im = 0 := by simp [lq]
theorem liq_re : liq.re = 0 := by simp [liq]
theorem liq_im : liq.im = 1 / 4 := by simp [liq]

theorem neg_lq_ne_lq : -lq ≠ lq := fun h => by
  have := congrArg Complex.re h; rw [Complex.neg_re, lq_re] at this; norm_num at this
theorem liq_ne_lq : liq ≠ lq := fun h => by
  have := congrArg Complex.re h; rw [liq_re, lq_re] at this; norm_num at this
theorem neg_liq_ne_lq : -liq ≠ lq := fun h => by
  have := congrArg Complex.re h; rw [Complex.neg_re, liq_re, lq_re] at this; norm_num at this
theorem neg_liq_ne_neg_lq : -liq ≠ -lq := fun h => by
  have := congrArg Complex.re h; rw [Complex.neg_re, Complex.neg_re, liq_re, lq_re] at this; norm_num at this
theorem liq_ne_neg_lq : liq ≠ -lq := fun h => by
  have := congrArg Complex.re h; rw [Complex.neg_re, liq_re, lq_re] at this; norm_num at this
theorem liq_ne_neg_liq : liq ≠ -liq := fun h => by
  have := congrArg Complex.im h; rw [Complex.neg_im, liq_im] at this; norm_num at this

theorem hInv_P1 {σ : ℝ} (h : σ ∈ Icc (0 : ℝ) 1) : hInv (P1 σ) = σ := by
  have hp := Real.two_le_pi
  have hθ : (P1 σ).1.toReal = 1 / 8 := toReal_lpt (by linarith) (by linarith)
  have hre : (P1 σ).2.re = (1 - 2 * σ) / 4 := Complex.ofReal_re _
  have him : (P1 σ).2.im = 0 := Complex.ofReal_im _
  rw [hInv_1 ⟨hθ, him, by rw [hre, abs_le]; constructor <;> linarith [h.1, h.2]⟩, hre]
  ring

section Neg
variable {q : Real.Angle × ℂ} {v : ℝ}

theorem nC1_θ (hθ : q.1.toReal = v) (hv : v ≠ 1 / 8) : ¬C1 q := fun h => by
  unfold C1 at h; exact hv (hθ.symm.trans h.1)
theorem nC1_im (him : q.2.im = v) (hv : v ≠ 0) : ¬C1 q := fun h => by
  unfold C1 at h; exact hv (him.symm.trans h.2.1)
theorem nC2_θ (hθ : q.1.toReal = v) (hv : v ≠ -(1 / 8)) : ¬C2 q := fun h => by
  unfold C2 at h; exact hv (hθ.symm.trans h.1)
theorem nC2_re (hre : q.2.re = v) (hv : v ≠ 0) : ¬C2 q := fun h => by
  unfold C2 at h; exact hv (hre.symm.trans h.2.1)
theorem nC3_θ (hθ : q.1.toReal = v) (hv : v ≠ 3 / 8) : ¬C3 q := fun h => by
  unfold C3 at h; exact hv (hθ.symm.trans h.1)
theorem nC3_sum (hs : q.2.re + q.2.im = v) (hv : v ≠ 1 / 4) : ¬C3 q := fun h => by
  unfold C3 at h; exact hv (hs.symm.trans h.2.1)
theorem nC4_θ (hθ : q.1.toReal = v) (hv : v ≠ 3 / 8) : ¬C4 q := fun h => by
  unfold C4 at h; exact hv (hθ.symm.trans h.1)
theorem nC4_sum (hs : q.2.re + q.2.im = v) (hv : v ≠ -(1 / 4)) : ¬C4 q := fun h => by
  unfold C4 at h; exact hv (hs.symm.trans h.2.1)

end Neg

theorem hInv_P2 {σ : ℝ} (h : σ ∈ Ioc (1 : ℝ) 2) : hInv (P2 σ) = σ := by
  have hp := Real.two_le_pi
  have hθ : (P2 σ).1.toReal = 1 / 8 - (σ - 1) / 2 := toReal_lpt (by linarith [h.2]) (by linarith [h.1])
  have hw : (P2 σ).2 = -lq := rfl
  have hre : (P2 σ).2.re = -(1 / 4) := by rw [hw, Complex.neg_re, lq_re]
  rw [hInv_6 (nC1_θ hθ (ne_of_lt (by linarith [h.1]))) (nC2_re hre (by norm_num))
    (nC3_θ hθ (ne_of_lt (by linarith [h.1]))) (nC4_θ hθ (ne_of_lt (by linarith [h.1])))
    (by rw [hw]; exact neg_lq_ne_lq) hw, hθ]
  simp only [show ¬(3 / 8 ≤ 1 / 8 - (σ - 1) / 2) by linarith [h.1],
    show ¬(1 / 8 - (σ - 1) / 2 < -(3 / 8)) by linarith [h.2], ↓reduceIte]
  ring

theorem hInv_P3 {σ : ℝ} (h : σ ∈ Ioc (2 : ℝ) 3) : hInv (P3 σ) = σ := by
  have hp := Real.two_le_pi
  have hL := LPs_pos
  have hLe : LPs = π - 3 / 8 := rfl
  have hw : (P3 σ).2 = -lq := rfl
  have hneq : (P3 σ).2 ≠ lq := by rw [hw]; exact neg_lq_ne_lq
  rcases eq_or_lt_of_le h.2 with h3 | h3
  · have hθ : (P3 σ).1.toReal = π := by
      show (((-(3 / 8) - (σ - 2) * LPs : ℝ)) : Real.Angle).toReal = π
      rw [h3, show -(3 / 8) - (3 - 2) * LPs = -π by rw [hLe]; ring, coe_neg_pi', Real.Angle.toReal_pi]
    rw [hInv_6 (nC1_θ hθ (ne_of_gt (by linarith))) (nC2_θ hθ (ne_of_gt (by linarith)))
      (nC3_θ hθ (ne_of_gt (by linarith))) (nC4_θ hθ (ne_of_gt (by linarith))) hneq hw, hθ]
    simp only [show 3 / 8 ≤ π by linarith, ↓reduceIte]
    rw [sub_self, zero_div, add_zero, h3]
  · have hu : (σ - 2) * LPs < LPs := by nlinarith
    have hu0 : 0 < (σ - 2) * LPs := mul_pos (by linarith [h.1]) hL
    have hθ : (P3 σ).1.toReal = -(3 / 8) - (σ - 2) * LPs :=
      toReal_lpt (by linarith [hu, hLe]) (by linarith)
    have hθ1 : -(3 / 8) - (σ - 2) * LPs < -(3 / 8) := by linarith
    rw [hInv_6 (nC1_θ hθ (ne_of_lt (by linarith))) (nC2_θ hθ (ne_of_lt (by linarith)))
      (nC3_θ hθ (ne_of_lt (by linarith))) (nC4_θ hθ (ne_of_lt (by linarith))) hneq hw, hθ]
    simp only [show ¬(3 / 8 ≤ -(3 / 8) - (σ - 2) * LPs) by linarith, hθ1, ↓reduceIte]
    field_simp
    ring

theorem hInv_P4 {σ : ℝ} (h : σ ∈ Ioc (3 : ℝ) 4) : hInv (P4 σ) = σ := by
  have hp := Real.two_le_pi
  have hL := LPs_pos
  have hLe : LPs = π - 3 / 8 := rfl
  have hw : (P4 σ).2 = -lq := rfl
  have hre : (P4 σ).2.re = -(1 / 4) := by rw [hw, Complex.neg_re, lq_re]
  have him : (P4 σ).2.im = 0 := by rw [hw, Complex.neg_im, lq_im, neg_zero]
  have hsum : (P4 σ).2.re + (P4 σ).2.im = -(1 / 4) := by rw [hre, him]; ring
  have hu : (σ - 3) * LPs ≤ LPs := by nlinarith [h.2]
  have hu0 : 0 < (σ - 3) * LPs := mul_pos (by linarith [h.1]) hL
  have hθ : (P4 σ).1.toReal = π - (σ - 3) * LPs := toReal_lpt (by linarith [hu, hLe]) (by linarith)
  rcases eq_or_lt_of_le h.2 with h4 | h4
  · have hθ4 : (P4 σ).1.toReal = 3 / 8 := by rw [hθ, h4, hLe]; ring
    rw [hInv_4 (nC1_θ hθ4 (by norm_num)) (nC2_θ hθ4 (by norm_num)) (nC3_sum hsum (by norm_num))
      ⟨hθ4, hsum, by rw [hre], by rw [hre]; norm_num⟩, hre, h4]
    norm_num
  · have hu1 : (σ - 3) * LPs < LPs := by nlinarith
    have hθ3 : 3 / 8 < π - (σ - 3) * LPs := by linarith [hu1, hLe]
    rw [hInv_6 (nC1_θ hθ (ne_of_gt (by linarith))) (nC2_θ hθ (ne_of_gt (by linarith)))
      (nC3_θ hθ (ne_of_gt hθ3)) (nC4_θ hθ (ne_of_gt hθ3)) (by rw [hw]; exact neg_lq_ne_lq) hw, hθ]
    simp only [show 3 / 8 ≤ π - (σ - 3) * LPs by linarith, ↓reduceIte]
    field_simp
    ring

theorem hInv_P5 {σ : ℝ} (h : σ ∈ Ioc (4 : ℝ) 5) : hInv (P5 σ) = σ := by
  have hθ : (P5 σ).1.toReal = 3 / 8 := toReal_lpt (by linarith [Real.pi_pos]) (by linarith [Real.two_le_pi])
  have hre : (P5 σ).2.re = -(5 - σ) / 4 := by
    show ((1 - (5 - σ)) • (-liq) + (5 - σ) • (-lq)).re = _
    rw [Complex.add_re, Complex.smul_re, Complex.smul_re, Complex.neg_re, Complex.neg_re, liq_re, lq_re,
      smul_eq_mul, smul_eq_mul]
    ring
  have him : (P5 σ).2.im = -(σ - 4) / 4 := by
    show ((1 - (5 - σ)) • (-liq) + (5 - σ) • (-lq)).im = _
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im, Complex.neg_im, Complex.neg_im, liq_im, lq_im,
      smul_eq_mul, smul_eq_mul]
    ring
  have hsum : (P5 σ).2.re + (P5 σ).2.im = -(1 / 4) := by rw [hre, him]; ring
  rw [hInv_4 (nC1_θ hθ (by norm_num)) (nC2_θ hθ (by norm_num)) (nC3_sum hsum (by norm_num))
    ⟨hθ, hsum, by rw [hre]; linarith [h.1], by rw [hre]; linarith [h.2]⟩, hre]
  ring

theorem hInv_P6 {σ : ℝ} (h : σ ∈ Ioc (5 : ℝ) 6) : hInv (P6 σ) = σ := by
  have hp := Real.two_le_pi
  have hθ : (P6 σ).1.toReal = 3 / 8 - (σ - 5) / 2 := toReal_lpt (by linarith [h.2]) (by linarith [h.1])
  have hw : (P6 σ).2 = -liq := rfl
  have hre : (P6 σ).2.re = 0 := by rw [hw, Complex.neg_re, liq_re, neg_zero]
  have him : (P6 σ).2.im = -(1 / 4) := by rw [hw, Complex.neg_im, liq_im]
  have n1 : ¬C1 (P6 σ) := nC1_im him (by norm_num)
  rcases eq_or_lt_of_le h.2 with h6 | h6
  · have hθ6 : (P6 σ).1.toReal = -(1 / 8) := by rw [hθ, h6]; ring
    rw [hInv_2 n1 ⟨hθ6, hre, by rw [him]; norm_num⟩, him, h6]
    ring
  · rw [hInv_7 n1 (nC2_θ hθ (ne_of_gt (by linarith))) (nC3_θ hθ (ne_of_lt (by linarith [h.1])))
      (nC4_θ hθ (ne_of_lt (by linarith [h.1]))) (by rw [hw]; exact neg_liq_ne_lq)
      (by rw [hw]; exact neg_liq_ne_neg_lq) hw, hθ]
    ring

theorem hInv_P7 {σ : ℝ} (h : σ ∈ Ioc (6 : ℝ) 7) : hInv (P7 σ) = σ := by
  have hθ : (P7 σ).1.toReal = -(1 / 8) := toReal_lpt (by linarith [Real.two_le_pi]) (by linarith [Real.pi_pos])
  have hre : (P7 σ).2.re = 0 := by
    show ((((-(1 / 4) + (σ - 6) / 2 : ℝ) : ℂ) * Complex.I)).re = 0
    simp
  have him : (P7 σ).2.im = -(1 / 4) + (σ - 6) / 2 := by
    show ((((-(1 / 4) + (σ - 6) / 2 : ℝ) : ℂ) * Complex.I)).im = _
    simp
  rw [hInv_2 (nC1_θ hθ (by norm_num)) ⟨hθ, hre, by rw [him, abs_le]; constructor <;> linarith [h.1, h.2]⟩, him]
  ring

theorem hInv_P8 {σ : ℝ} (h : σ ∈ Ioc (7 : ℝ) 8) : hInv (P8 σ) = σ := by
  have hp := Real.two_le_pi
  have hθ : (P8 σ).1.toReal = -(1 / 8) + (σ - 7) / 2 := toReal_lpt (by linarith [h.1]) (by linarith [h.2])
  have hw : (P8 σ).2 = liq := rfl
  have hre : (P8 σ).2.re = 0 := by rw [hw, liq_re]
  have him : (P8 σ).2.im = 1 / 4 := by rw [hw, liq_im]
  have hsum : (P8 σ).2.re + (P8 σ).2.im = 1 / 4 := by rw [hre, him]; ring
  have n1 : ¬C1 (P8 σ) := nC1_im him (by norm_num)
  have n2 : ¬C2 (P8 σ) := nC2_θ hθ (ne_of_gt (by linarith [h.1]))
  rcases eq_or_lt_of_le h.2 with h8 | h8
  · have hθ8 : (P8 σ).1.toReal = 3 / 8 := by rw [hθ, h8]; ring
    rw [hInv_3 n1 n2 ⟨hθ8, hsum, by rw [hre], by rw [hre]; norm_num⟩, hre, h8]
    ring
  · rw [hInv_8 n1 n2 (nC3_θ hθ (ne_of_lt (by linarith))) (nC4_θ hθ (ne_of_lt (by linarith)))
      (by rw [hw]; exact liq_ne_lq) (by rw [hw]; exact liq_ne_neg_lq) (by rw [hw]; exact liq_ne_neg_liq), hθ]
    ring

theorem hInv_P9 {σ : ℝ} (h : σ ∈ Ioc (8 : ℝ) 9) : hInv (P9 σ) = σ := by
  have hθ : (P9 σ).1.toReal = 3 / 8 := toReal_lpt (by linarith [Real.pi_pos]) (by linarith [Real.two_le_pi])
  have hre : (P9 σ).2.re = (σ - 8) / 4 := by
    show ((1 - (σ - 8)) • liq + (σ - 8) • lq).re = _
    rw [Complex.add_re, Complex.smul_re, Complex.smul_re, liq_re, lq_re, smul_eq_mul, smul_eq_mul]
    ring
  have him : (P9 σ).2.im = (1 - (σ - 8)) / 4 := by
    show ((1 - (σ - 8)) • liq + (σ - 8) • lq).im = _
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im, liq_im, lq_im, smul_eq_mul, smul_eq_mul]
    ring
  rw [hInv_3 (nC1_θ hθ (by norm_num)) (nC2_θ hθ (by norm_num))
    ⟨hθ, by rw [hre, him]; ring, by rw [hre]; linarith [h.1], by rw [hre]; linarith [h.2]⟩, hre]
  ring

theorem hInv_lq_branch {q : Real.Angle × ℂ} (hw : q.2 = lq) (hθ3 : q.1.toReal ≠ 3 / 8)
    (hθ1 : q.1.toReal ≠ 1 / 8) :
    hInv q = (if 3 / 8 < q.1.toReal then 9 + (q.1.toReal - 3 / 8) / LPs
      else if q.1.toReal ≤ -(3 / 8) then 10 + (q.1.toReal + π) / LPs else 11 + 2 * (q.1.toReal + 3 / 8)) := by
  have hre : q.2.re = 1 / 4 := by rw [hw, lq_re]
  exact hInv_5 (nC1_θ rfl hθ1) (nC2_re hre (by norm_num)) (nC3_θ rfl hθ3) (nC4_θ rfl hθ3) hw

theorem hInv_P10 {σ : ℝ} (h : σ ∈ Ioc (9 : ℝ) 10) : hInv (P10 σ) = σ := by
  have hp := Real.two_le_pi
  have hL := LPs_pos
  have hLe : LPs = π - 3 / 8 := rfl
  have hu : (σ - 9) * LPs ≤ LPs := by nlinarith [h.2]
  have hu0 : 0 < (σ - 9) * LPs := mul_pos (by linarith [h.1]) hL
  have hθ : (P10 σ).1.toReal = 3 / 8 + (σ - 9) * LPs := toReal_lpt (by linarith) (by linarith [hu, hLe])
  rw [hInv_lq_branch rfl (by rw [hθ]; linarith) (by rw [hθ]; linarith), hθ]
  simp only [show 3 / 8 < 3 / 8 + (σ - 9) * LPs by linarith, ↓reduceIte]
  field_simp
  ring

theorem hInv_P11 {σ : ℝ} (h : σ ∈ Ioc (10 : ℝ) 11) : hInv (P11 σ) = σ := by
  have hp := Real.two_le_pi
  have hL := LPs_pos
  have hLe : LPs = π - 3 / 8 := rfl
  have hu : (σ - 10) * LPs ≤ LPs := by nlinarith [h.2]
  have hu0 : 0 < (σ - 10) * LPs := mul_pos (by linarith [h.1]) hL
  have hθ : (P11 σ).1.toReal = -π + (σ - 10) * LPs := toReal_lpt (by linarith) (by linarith [hu, hLe])
  have hle : -π + (σ - 10) * LPs ≤ -(3 / 8) := by linarith [hu, hLe]
  rw [hInv_lq_branch rfl (by rw [hθ]; linarith) (by rw [hθ]; linarith), hθ]
  simp only [show ¬(3 / 8 < -π + (σ - 10) * LPs) by linarith, hle, ↓reduceIte]
  field_simp
  ring

theorem hInv_P12 {σ : ℝ} (h : σ ∈ Ioo (11 : ℝ) 12) : hInv (P12 σ) = σ := by
  have hp := Real.two_le_pi
  have hθ : (P12 σ).1.toReal = -(3 / 8) + (σ - 11) / 2 := toReal_lpt (by linarith [h.1]) (by linarith [h.2])
  rw [hInv_lq_branch rfl (by rw [hθ]; linarith [h.2]) (by rw [hθ]; linarith [h.2]), hθ]
  simp only [show ¬(3 / 8 < -(3 / 8) + (σ - 11) / 2) by linarith [h.2],
    show ¬(-(3 / 8) + (σ - 11) / 2 ≤ -(3 / 8)) by linarith [h.1], ↓reduceIte]
  ring

/-- **The left inverse property.** -/
theorem hInv_gL {σ : ℝ} (h : σ ∈ Ico (0 : ℝ) 12) : hInv (gL σ) = σ := by
  rcases le_or_gt σ 1 with h1 | h1
  · rw [gL_1 h1]; exact hInv_P1 ⟨h.1, h1⟩
  rcases le_or_gt σ 2 with h2 | h2
  · rw [gL_2 h1 h2]; exact hInv_P2 ⟨h1, h2⟩
  rcases le_or_gt σ 3 with h3 | h3
  · rw [gL_3 h2 h3]; exact hInv_P3 ⟨h2, h3⟩
  rcases le_or_gt σ 4 with h4 | h4
  · rw [gL_4 h3 h4]; exact hInv_P4 ⟨h3, h4⟩
  rcases le_or_gt σ 5 with h5 | h5
  · rw [gL_5 h4 h5]; exact hInv_P5 ⟨h4, h5⟩
  rcases le_or_gt σ 6 with h6 | h6
  · rw [gL_6 h5 h6]; exact hInv_P6 ⟨h5, h6⟩
  rcases le_or_gt σ 7 with h7 | h7
  · rw [gL_7 h6 h7]; exact hInv_P7 ⟨h6, h7⟩
  rcases le_or_gt σ 8 with h8 | h8
  · rw [gL_8 h7 h8]; exact hInv_P8 ⟨h7, h8⟩
  rcases le_or_gt σ 9 with h9 | h9
  · rw [gL_9 h8 h9]; exact hInv_P9 ⟨h8, h9⟩
  rcases le_or_gt σ 10 with h10 | h10
  · rw [gL_10 h9 h10]; exact hInv_P10 ⟨h9, h10⟩
  rcases le_or_gt σ 11 with h11 | h11
  · rw [gL_11 h10 h11]; exact hInv_P11 ⟨h10, h11⟩
  · rw [gL_12 h11]; exact hInv_P12 ⟨h11, h.2⟩

theorem gL_injOn : InjOn gL (Ico (0 : ℝ) 12) := fun σ hσ σ' hσ' h => by
  rw [← hInv_gL hσ, ← hInv_gL hσ', h]

/-! ### The circle map -/

instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The traversal in the circle parameter `u ∈ [0, 2π]`. -/
def fL (u : ℝ) : Real.Angle × ℂ := gL (6 * u / π)

theorem fL_periodic : fL 0 = fL (2 * π) := by
  unfold fL
  rw [show 6 * 0 / π = (0 : ℝ) by ring, show 6 * (2 * π) / π = (12 : ℝ) by field_simp; ring,
    gL_1 (by norm_num), gL_12 (by norm_num), j12]

theorem continuous_fL : Continuous fL :=
  continuous_gL.comp ((continuous_const.mul continuous_id).div_const _)

/-- **The parametrization of the original loop.** -/
def γL : C(Real.Angle, Real.Angle × ℂ) :=
  ⟨AddCircle.liftIco (2 * π) 0 fL, AddCircle.liftIco_zero_continuous fL_periodic continuous_fL.continuousOn⟩

theorem γL_coe {a : ℝ} (ha : a ∈ Ico (0 : ℝ) (2 * π)) : γL (a : Real.Angle) = fL a := by
  show AddCircle.liftIco (2 * π) 0 fL (a : AddCircle (2 * π)) = fL a
  exact AddCircle.liftIco_coe_apply (by rwa [zero_add])

theorem exists_Ico_rep (x : Real.Angle) : ∃ a ∈ Ico (0 : ℝ) (2 * π), (a : Real.Angle) = x := by
  have h1 := Real.Angle.neg_pi_lt_toReal x
  have h2 := Real.Angle.toReal_le_pi x
  have hp := Real.pi_pos
  rcases le_or_gt 0 x.toReal with h | h
  · exact ⟨x.toReal, ⟨h, by linarith⟩, x.coe_toReal⟩
  · refine ⟨x.toReal + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, x.coe_toReal]

theorem scale_mem {a : ℝ} (ha : a ∈ Ico (0 : ℝ) (2 * π)) : 6 * a / π ∈ Ico (0 : ℝ) 12 := by
  have hp := Real.pi_pos
  refine ⟨div_nonneg (by linarith [ha.1]) hp.le, ?_⟩
  rw [div_lt_iff₀ hp]
  linarith [ha.2]

/-- **The original level loop is a simple closed curve** (CL-003-LEVELLOOPPARAM terminal). -/
theorem exists_levelLoop_param :
    ∃ γ : ContinuousMap Real.Angle (Real.Angle × ℂ), Function.Injective γ ∧ Set.range γ = levelLoop := by
  have hp := Real.pi_pos
  refine ⟨γL, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, ha, rfl⟩ := exists_Ico_rep x
    obtain ⟨b, hb, rfl⟩ := exists_Ico_rep y
    rw [γL_coe ha, γL_coe hb] at hxy
    have h := gL_injOn (scale_mem ha) (scale_mem hb) hxy
    have hab : a = b := by
      field_simp at h
      linarith
    rw [hab]
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, ha, rfl⟩ := exists_Ico_rep x
      rw [γL_coe ha]
      exact gL_mem (scale_mem ha)
    · intro hy
      obtain ⟨σ, hσ, rfl⟩ := gL_surj hy
      have ha : π * σ / 6 ∈ Ico (0 : ℝ) (2 * π) := by
        refine ⟨div_nonneg (mul_nonneg hp.le hσ.1) (by norm_num), ?_⟩
        rw [div_lt_iff₀ (by norm_num)]
        nlinarith [hσ.2]
      refine ⟨((π * σ / 6 : ℝ) : Real.Angle), ?_⟩
      rw [γL_coe ha]
      unfold fL
      congr 1
      field_simp

#print axioms Poincare4D.BingShrinking.Whitehead.exists_levelLoop_param

end Poincare4D.BingShrinking.Whitehead
