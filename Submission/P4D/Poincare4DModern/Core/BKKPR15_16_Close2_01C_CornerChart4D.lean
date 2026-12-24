import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_01B_Psi2AndCollarEmbed4D
import Submission.P4D.Poincare4DModern.DiffTop.FourManifoldOperations

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Close-2 Part 01C: Exact `C^∞` Parabola Corner Chart `close2CornerEmbedUnit`

Provides the exact closed-form `C^∞` diffeomorphism from the open ball `Metric.ball (0 : Euc4) (1 / 2)`
around either double point `(0, ±1, 0, 0)` of `parabSheetF ∩ parabSheetG`:
  `close2CornerEmbedUnit side w := (w 3, ±√(1 - (w 0 + w 2)), w 2 - w 0, w 1)`
mapping:
- `0 ↦ (0, ±1, 0, 0)` (exact double point),
- `PlaneA ↔ Set.range parabSheetF` (exact),
- `PlaneB ↔ Set.range parabSheetG` (exact),
- `ModelWhitneyQuarter ↔ parabLens4D` (exact!),
- and any scaled point `ε_c • z` (`0 < ε_c ≤ 1/16`, `‖z‖ ≤ 4`) with
  `|z 1| ≥ 1/32 ∨ |z 3| ≥ 1/32 ∨ (1/2 ≤ z 0 ∧ 1/2 ≤ z 2)` stays at distance `≥ ε_c / 32`
  from `parabLensBdry4D` (hence strictly outside `Metric.thickening r_e parabLensBdry4D`
  whenever `r_e < ε_c / 32`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff

section CornerChartModel

/-- Open domain `{w : Euc4 | w 0 + w 2 < 1}` of `close2CornerEmbedUnit`, containing `Metric.ball 0 (1 / 2)`. -/
def close2CornerUnitDom : Set Euc4 :=
  {w : Euc4 | w 0 + w 2 < 1}

/-- Open image half-space `{(y 1 > 0)}` (for `side = true`) or `{(y 1 < 0)}` (for `side = false`). -/
def close2CornerImageDom (side : Bool) : Set Euc4 :=
  {y : Euc4 | if side then 0 < y 1 else y 1 < 0}

/-- Exact closed-form `C^∞` corner chart sending `0 ↦ (0, ±1, 0, 0)`,
`PlaneA ↔ parabSheetF`, `PlaneB ↔ parabSheetG`, and `ModelWhitneyQuarter ↔ parabLens4D`. -/
def close2CornerEmbedUnit (side : Bool) (w : Euc4) : Euc4 :=
  mkEuc4 (w 3) ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))) (w 2 - w 0) (w 1)

/-- Exact closed-form `C^∞` inverse of `close2CornerEmbedUnit side` on `close2CornerImageDom side`. -/
def close2CornerInvUnit (y : Euc4) : Euc4 :=
  mkEuc4 (((1 - y 1 ^ 2) - y 2) / 2) (y 3) (((1 - y 1 ^ 2) + y 2) / 2) (y 0)

lemma isOpen_close2CornerUnitDom : IsOpen close2CornerUnitDom := by
  have hp : ∀ i : Fin 4, Continuous (fun w : Euc4 => w i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact isOpen_lt ((hp 0).add (hp 2)) continuous_const

lemma isOpen_close2CornerImageDom (side : Bool) : IsOpen (close2CornerImageDom side) := by
  have hp1 : Continuous (fun y : Euc4 => y 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
  cases side
  · exact isOpen_lt hp1 continuous_const
  · exact isOpen_lt continuous_const hp1

lemma ball_half_subset_close2CornerUnitDom :
    Metric.ball (0 : Euc4) (1 / 2) ⊆ close2CornerUnitDom := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  have h0 : |w 0| < 1 / 2 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le w (0 : Fin 4)) hw
  have h2 : |w 2| < 1 / 2 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le w (2 : Fin 4)) hw
  change w 0 + w 2 < 1
  linarith [(abs_lt.mp h0).2, (abs_lt.mp h2).2]

lemma scaled_closedBall4_subset_ball_half {ε_c : ℝ} (hε0 : 0 < ε_c) (hε : ε_c ≤ 1 / 16)
    {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 4) :
    ε_c • z ∈ Metric.ball (0 : Euc4) (1 / 2) := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
  rw [mem_closedBall_zero_iff] at hz
  nlinarith only [hε0, hε, hz, norm_nonneg z]

lemma close2CornerEmbedUnit_mapsTo (side : Bool) :
    Set.MapsTo (close2CornerEmbedUnit side) close2CornerUnitDom (close2CornerImageDom side) := by
  intro w hw
  have hrad : 0 < 1 - (w 0 + w 2) := by change w 0 + w 2 < 1 at hw; linarith
  have hsq : 0 < Real.sqrt (1 - (w 0 + w 2)) := Real.sqrt_pos.mpr hrad
  cases side
  · change (-1 : ℝ) * Real.sqrt (1 - (w 0 + w 2)) < 0; linarith
  · change 0 < (1 : ℝ) * Real.sqrt (1 - (w 0 + w 2)); linarith

lemma close2CornerInvUnit_mapsTo (side : Bool) :
    Set.MapsTo close2CornerInvUnit (close2CornerImageDom side) close2CornerUnitDom := by
  intro y hy
  have hy1_sq : 0 < y 1 ^ 2 := by
    cases side
    · change y 1 < 0 at hy; nlinarith only [hy]
    · change 0 < y 1 at hy; nlinarith only [hy]
  change ((1 - y 1 ^ 2) - y 2) / 2 + ((1 - y 1 ^ 2) + y 2) / 2 < 1
  linarith only [hy1_sq]

lemma close2CornerInvUnit_left (side : Bool) {w : Euc4} (hw : w ∈ close2CornerUnitDom) :
    close2CornerInvUnit (close2CornerEmbedUnit side w) = w := by
  have hrad : 0 ≤ 1 - (w 0 + w 2) := by change w 0 + w 2 < 1 at hw; linarith
  have hsq : ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))) ^ 2 = 1 - (w 0 + w 2) := by
    cases side <;> simp [Real.sq_sqrt hrad]
  apply euc4_ext
  · change ((1 - ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))) ^ 2) - (w 2 - w 0)) / 2 = w 0
    rw [hsq]; ring
  · rfl
  · change ((1 - ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))) ^ 2) + (w 2 - w 0)) / 2 = w 2
    rw [hsq]; ring
  · rfl

lemma close2CornerInvUnit_right (side : Bool) {y : Euc4} (hy : y ∈ close2CornerImageDom side) :
    close2CornerEmbedUnit side (close2CornerInvUnit y) = y := by
  apply euc4_ext
  · rfl
  · change (if side then (1 : ℝ) else -1) *
        Real.sqrt (1 - (((1 - y 1 ^ 2) - y 2) / 2 + ((1 - y 1 ^ 2) + y 2) / 2)) = y 1
    have harg : 1 - (((1 - y 1 ^ 2) - y 2) / 2 + ((1 - y 1 ^ 2) + y 2) / 2) = y 1 ^ 2 := by ring
    rw [harg]
    cases side
    · change y 1 < 0 at hy
      simp only [Bool.false_eq_true, ↓reduceIte, Real.sqrt_sq_eq_abs, abs_of_neg hy]; ring
    · change 0 < y 1 at hy
      simp only [↓reduceIte, Real.sqrt_sq hy.le, one_mul]
  · change ((1 - y 1 ^ 2) + y 2) / 2 - ((1 - y 1 ^ 2) - y 2) / 2 = y 2; ring
  · rfl

lemma contDiffOn_close2CornerEmbedUnit (side : Bool) :
    ContDiffOn ℝ ∞ (close2CornerEmbedUnit side) close2CornerUnitDom := by
  intro w hw
  have hrad : 1 - (w 0 + w 2) ≠ 0 := by change w 0 + w 2 < 1 at hw; linarith
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun u : Euc4 => u i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h1 : ContDiffAt ℝ ∞ (fun u : Euc4 =>
      (if side then (1 : ℝ) else -1) * Real.sqrt (1 - (u 0 + u 2))) w :=
    contDiffAt_const.mul ((contDiff_const.sub ((hp 0).add (hp 2))).contDiffAt.sqrt hrad)
  have hpi : ContDiffAt ℝ ∞ (fun u : Euc4 => fun i : Fin 4 => close2CornerEmbedUnit side u i) w := by
    rw [contDiffAt_pi]; intro i; fin_cases i
    · exact (hp 3).contDiffAt
    · exact h1
    · exact ((hp 2).sub (hp 0)).contDiffAt
    · exact (hp 1).contDiffAt
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp w hpi).contDiffWithinAt

lemma contDiff_close2CornerInvUnit : ContDiff ℝ ∞ close2CornerInvUnit := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun y : Euc4 => y i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_mkEuc4
    (((contDiff_const.sub ((hp 1).pow 2)).sub (hp 2)).div_const 2)
    (hp 3)
    (((contDiff_const.sub ((hp 1).pow 2)).add (hp 2)).div_const 2)
    (hp 0)

lemma injOn_close2CornerEmbedUnit (side : Bool) :
    Set.InjOn (close2CornerEmbedUnit side) close2CornerUnitDom := by
  intro w₁ hw₁ w₂ hw₂ hEq
  have := congrArg close2CornerInvUnit hEq
  rwa [close2CornerInvUnit_left side hw₁, close2CornerInvUnit_left side hw₂] at this

lemma bijective_fderiv_close2CornerEmbedUnit (side : Bool) {w : Euc4}
    (hw : w ∈ close2CornerUnitDom) :
    Function.Bijective (fderiv ℝ (close2CornerEmbedUnit side) w) := by
  have hdiff_f : DifferentiableAt ℝ (close2CornerEmbedUnit side) w :=
    ((contDiffOn_close2CornerEmbedUnit side).contDiffAt
      (isOpen_close2CornerUnitDom.mem_nhds hw)).differentiableAt (by simp)
  have hdiff_g : DifferentiableAt ℝ close2CornerInvUnit (close2CornerEmbedUnit side w) :=
    contDiff_close2CornerInvUnit.differentiable (by simp) _
  have hcomp := hdiff_g.hasFDerivAt.comp w hdiff_f.hasFDerivAt
  have hev : close2CornerInvUnit ∘ close2CornerEmbedUnit side =ᶠ[𝓝 w] id :=
    Filter.mem_of_superset (isOpen_close2CornerUnitDom.mem_nhds hw) fun u hu =>
      close2CornerInvUnit_left side hu
  have hid := hcomp.congr_of_eventuallyEq hev.symm |>.unique (hasFDerivAt_id w)
  have hinj : Function.Injective (fderiv ℝ (close2CornerEmbedUnit side) w) := by
    intro v₁ v₂ hEq
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hid
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hid
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [hEq] at h1
    exact h1.symm.trans h2
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma close2CornerEmbedUnit_zero (side : Bool) :
    close2CornerEmbedUnit side 0 = mkEuc4 0 (if side then 1 else -1) 0 0 := by
  apply euc4_ext <;> cases side <;> simp [close2CornerEmbedUnit]

lemma close2CornerEmbedUnit_mem_parabSheetF_iff (side : Bool) {w : Euc4}
    (hw : w ∈ close2CornerUnitDom) :
    close2CornerEmbedUnit side w ∈ Set.range parabSheetF ↔ w ∈ PlaneA := by
  have hrad : 0 ≤ 1 - (w 0 + w 2) := by change w 0 + w 2 < 1 at hw; linarith
  have hsq : ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))) ^ 2 = 1 - (w 0 + w 2) := by
    cases side <;> simp [Real.sq_sqrt hrad]
  have hxF : ∀ y : Euc4, y ∈ Set.range parabSheetF ↔ y 0 = 0 ∧ y 2 = y 1 ^ 2 - 1 := fun y => by
    constructor
    · rintro ⟨p, hp⟩; rw [← hp]; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h2⟩; exact ⟨WithLp.toLp 2 ![y 1, y 3], by ext i; fin_cases i <;> simp [parabSheetF, h0, h2]⟩
  rw [hxF]
  change (w 3 = 0 ∧ w 2 - w 0 = ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))) ^ 2 - 1) ↔
    (w 2 = 0 ∧ w 3 = 0)
  rw [hsq]
  constructor
  · rintro ⟨h3, h2⟩; exact ⟨by linarith, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨h3, by linarith⟩

lemma close2CornerEmbedUnit_mem_parabSheetG_iff (side : Bool) {w : Euc4}
    (hw : w ∈ close2CornerUnitDom) :
    close2CornerEmbedUnit side w ∈ Set.range parabSheetG ↔ w ∈ PlaneB := by
  have hrad : 0 ≤ 1 - (w 0 + w 2) := by change w 0 + w 2 < 1 at hw; linarith
  have hsq : ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))) ^ 2 = 1 - (w 0 + w 2) := by
    cases side <;> simp [Real.sq_sqrt hrad]
  have hxG : ∀ y : Euc4, y ∈ Set.range parabSheetG ↔ y 3 = 0 ∧ y 2 = 1 - y 1 ^ 2 := fun y => by
    constructor
    · rintro ⟨p, hp⟩; rw [← hp]; exact ⟨rfl, rfl⟩
    · rintro ⟨h3, h2⟩; exact ⟨WithLp.toLp 2 ![y 0, y 1], by ext i; fin_cases i <;> simp [parabSheetG, h3, h2]⟩
  rw [hxG]
  change (w 1 = 0 ∧ w 2 - w 0 = 1 - ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))) ^ 2) ↔
    (w 0 = 0 ∧ w 1 = 0)
  rw [hsq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨h1, by linarith⟩

lemma close2CornerEmbedUnit_mem_parabLens4D_iff (side : Bool) {w : Euc4}
    (hw : w ∈ close2CornerUnitDom) :
    close2CornerEmbedUnit side w ∈ parabLens4D ↔ w ∈ ModelWhitneyQuarter := by
  have hrad : 0 ≤ 1 - (w 0 + w 2) := by change w 0 + w 2 < 1 at hw; linarith
  have hsq : ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))) ^ 2 = 1 - (w 0 + w 2) := by
    cases side <;> simp [Real.sq_sqrt hrad]
  change (w 3 = 0 ∧ w 1 = 0 ∧
      |(if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))| ≤ 1 ∧
      ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))) ^ 2 - 1 ≤ w 2 - w 0 ∧
      w 2 - w 0 ≤ 1 - ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))) ^ 2) ↔
    (0 ≤ w 0 ∧ w 1 = 0 ∧ 0 ≤ w 2 ∧ w 3 = 0)
  rw [hsq]
  constructor
  · rintro ⟨h3, h1, _, hlo, hhi⟩
    exact ⟨by linarith, h1, by linarith, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h3, h1, ?_, by linarith, by linarith⟩
    have habs : |(if side then (1 : ℝ) else -1) * Real.sqrt (1 - (w 0 + w 2))| =
        Real.sqrt (1 - (w 0 + w 2)) := by
      cases side <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [habs]
    exact Real.sqrt_le_one.mpr (by linarith)

/-- **Uniform Collar-Avoidance Distance Bound for the Corner Chart**:
For `0 < ε_c ≤ 1 / 16` and `z ∈ Metric.closedBall 0 4`, whenever
`|z 1| ≥ 1/32 ∨ |z 3| ≥ 1/32 ∨ (1/2 ≤ z 0 ∧ 1/2 ≤ z 2)`, the point
`close2CornerEmbedUnit side (ε_c • z)` stays at distance `≥ ε_c / 32` from `parabLensBdry4D`! -/
theorem close2CornerEmbedUnit_dist_parabLensBdry4D (side : Bool)
    {ε_c : ℝ} (hε0 : 0 < ε_c) (hε : ε_c ≤ 1 / 16)
    {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 4)
    (hfar : 1 / 32 ≤ |z 1| ∨ 1 / 32 ≤ |z 3| ∨ (1 / 2 ≤ z 0 ∧ 1 / 2 ≤ z 2))
    {q : Euc4} (hq : q ∈ parabLensBdry4D) :
    ε_c / 32 ≤ dist (close2CornerEmbedUnit side (ε_c • z)) q := by
  set y := close2CornerEmbedUnit side (ε_c • z)
  have hmem : ε_c • z ∈ close2CornerUnitDom :=
    ball_half_subset_close2CornerUnitDom (scaled_closedBall4_subset_ball_half hε0 hε hz)
  have hy0 : y 0 = ε_c * z 3 := rfl
  have hy2 : y 2 = ε_c * (z 2 - z 0) := by change ε_c * z 2 - ε_c * z 0 = _; ring
  have hy3 : y 3 = ε_c * z 1 := rfl
  have hy1_sq : y 1 ^ 2 = 1 - ε_c * (z 0 + z 2) := by
    change ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2))) ^ 2 = _
    have hrad : 0 ≤ 1 - (ε_c * z 0 + ε_c * z 2) := by
      change ε_c * z 0 + ε_c * z 2 < 1 at hmem; linarith
    cases side <;> simp [Real.sq_sqrt hrad] <;> ring
  have hcoord : ∀ i : Fin 4, |y i - q i| ≤ dist y q := fun i => by
    rw [dist_eq_norm]
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - q) i
  rcases hfar with h1 | h3 | ⟨hz0, hz2⟩
  · have hq3 : q 3 = 0 := hq.2.1
    have := hcoord 3
    rw [hy3, hq3, sub_zero, abs_mul, abs_of_pos hε0] at this
    nlinarith only [this, h1, hε0]
  · have hq0 : q 0 = 0 := hq.1
    have := hcoord 0
    rw [hy0, hq0, sub_zero, abs_mul, abs_of_pos hε0] at this
    nlinarith only [this, h3, hε0]
  · have hq1_le : |q 1| ≤ 1 := hq.2.2.1
    have hq_sum : q 1 ^ 2 + |q 2| = 1 := by
      have hq1_sq : q 1 ^ 2 ≤ 1 := by rw [← sq_abs (q 1)]; nlinarith only [hq1_le, abs_nonneg (q 1)]
      rcases hq.2.2.2 with hF | hG
      · rw [hF, abs_of_nonpos (by linarith only [hq1_sq])]; ring
      · rw [hG, abs_of_nonneg (by linarith only [hq1_sq])]; ring
    have hy1_le : |y 1| ≤ 1 := by
      have : y 1 ^ 2 ≤ 1 := by rw [hy1_sq]; nlinarith only [hε0, hz0, hz2]
      rw [← sq_abs (y 1)] at this; nlinarith only [this, abs_nonneg (y 1)]
    have hy_gap : ε_c ≤ 1 - (y 1 ^ 2 + |y 2|) := by
      rw [hy1_sq, hy2, abs_mul, abs_of_pos hε0]
      have hmin : 1 ≤ (z 0 + z 2) - |z 2 - z 0| := by
        rcases le_or_gt 0 (z 2 - z 0) with h | h
        · rw [abs_of_nonneg h]; linarith only [hz0]
        · rw [abs_of_neg h]; linarith only [hz2]
      nlinarith only [hε0, hmin]
    have hdiff1 : q 1 ^ 2 - y 1 ^ 2 ≤ 2 * |y 1 - q 1| := by
      have hfac : q 1 ^ 2 - y 1 ^ 2 = -(q 1 + y 1) * (y 1 - q 1) := by ring
      have hab : |q 1 + y 1| ≤ 2 := (abs_add_le (q 1) (y 1)).trans (by linarith only [hq1_le, hy1_le])
      have hle : q 1 ^ 2 - y 1 ^ 2 ≤ |q 1 ^ 2 - y 1 ^ 2| := le_abs_self _
      rw [hfac, abs_mul, abs_neg] at hle
      have hprod : |q 1 + y 1| * |y 1 - q 1| ≤ 2 * |y 1 - q 1| :=
        mul_le_mul_of_nonneg_right hab (abs_nonneg _)
      linarith only [hle, hprod]
    have hdiff2 : |q 2| - |y 2| ≤ |y 2 - q 2| := by
      have := abs_sub_abs_le_abs_sub (q 2) (y 2)
      rw [abs_sub_comm] at this
      exact this
    have hc1 := hcoord 1
    have hc2 := hcoord 2
    linarith only [hy_gap, hq_sum, hdiff1, hdiff2, hc1, hc2, hε0]

theorem close2CornerEmbedUnit_not_mem_thickening (side : Bool)
    {ε_c r_e : ℝ} (hε0 : 0 < ε_c) (hε : ε_c ≤ 1 / 16) (hr : r_e < ε_c / 32)
    {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 4)
    (hfar : 1 / 32 ≤ |z 1| ∨ 1 / 32 ≤ |z 3| ∨ (1 / 2 ≤ z 0 ∧ 1 / 2 ≤ z 2)) :
    close2CornerEmbedUnit side (ε_c • z) ∉ Metric.thickening r_e parabLensBdry4D := by
  intro hmem
  rw [Metric.mem_thickening_iff] at hmem
  obtain ⟨q, hq, hlt⟩ := hmem
  linarith [close2CornerEmbedUnit_dist_parabLensBdry4D side hε0 hε hz hfar hq, hlt]

end CornerChartModel

end Poincare4DModern.Core
