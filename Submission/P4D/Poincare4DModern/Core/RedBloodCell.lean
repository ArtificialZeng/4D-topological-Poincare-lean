import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Decomposition.RecursivelyStarlike

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

open scoped Topology
open Poincare4DModern.Decomposition

namespace Poincare4DModern.Core

/-!
# Red Blood Cells Are Recursively Starlike-Equivalent (BKKPR Lemma 9.11 / Lemma 26.3)

This module constructs an explicit elementary model of a 4-dimensional *red blood cell*
`ModelRBC = ModelRBCDisc ∪ ModelRBCTorus ⊆ OpenUnitBall 4` (`D² ∪_{S¹ × {*}} S¹ × D³`) and proves:

* `modelRBCTorus_homeomorph_S1_prod_D3`: explicit homeomorphism
  `ModelRBCTorus ≃ₜ UnitSphere 2 × (Set.Icc (-1 : ℝ) 1 × ClosedUnitBall 2)`.
* `isStarlikeAt_zero_modelRBCDisc`: the core 2-disc `ModelRBCDisc` is starlike at `0`.
* `rbcCollapse` and `rbcQuotHomeo`: an explicit algebraic proper quotient map `Euc 4 → Euc 4`
  collapsing `ModelRBCDisc` to `0` and inducing `(singletonDecomp ModelRBCDisc).QuotSpace ≃ₜ Euc 4`.
* `isStarlikeAt_zero_rbcCollapse_modelRBC`: the collapsed image `rbcCollapse '' ModelRBC` is
  starlike at `0`.
* `isRecursivelyStarlikeEquiv_modelRBC`: `ModelRBC` is recursively starlike-equivalent of
  filtration length `1`.
* `isRecursivelyStarlikeEquiv_of_isRedBloodCell` (**BKKPR Lemma 9.11 / Lemma 26.3**): every
  embedded red blood cell `E ⊆ X` is recursively starlike-equivalent of filtration length `1`.
* `null_redBloodCell_decomposition_shrinks`: every null decomposition of `D² × D²` into red blood
  cells disjoint from `C ∪ ∂(D² × D²)` shrinks to a homeomorphism agreeing with the quotient map
  on `C ∪ ∂(D² × D²)`.
-/

/-! ## Section 1: Radial Coordinates on `Euc 4` and the Standard Model Red Blood Cell -/

/-- Radial distance in the `(x 0, x 1)` coordinate plane of `Euc 4`. -/
noncomputable def rXY (x : Euc 4) : ℝ :=
  Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2)

/-- Radial distance in the `(x 2, x 3)` coordinate plane of `Euc 4`. -/
noncomputable def sZW (x : Euc 4) : ℝ :=
  Real.sqrt ((x 2) ^ 2 + (x 3) ^ 2)

/-- Helper constructor for points of `Euc 4` from their four real coordinates. -/
def mkEuc4 (x0 x1 x2 x3 : ℝ) : Euc 4 :=
  WithLp.toLp 2 ![x0, x1, x2, x3]

/-- Helper constructor for points of `Euc 2` from their two real coordinates. -/
def mkEuc2 (x0 x1 : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![x0, x1]

@[simp] lemma mkEuc4_apply_0 (x0 x1 x2 x3 : ℝ) : mkEuc4 x0 x1 x2 x3 0 = x0 := rfl
@[simp] lemma mkEuc4_apply_1 (x0 x1 x2 x3 : ℝ) : mkEuc4 x0 x1 x2 x3 1 = x1 := rfl
@[simp] lemma mkEuc4_apply_2 (x0 x1 x2 x3 : ℝ) : mkEuc4 x0 x1 x2 x3 2 = x2 := rfl
@[simp] lemma mkEuc4_apply_3 (x0 x1 x2 x3 : ℝ) : mkEuc4 x0 x1 x2 x3 3 = x3 := rfl

@[simp] lemma mkEuc2_apply_0 (x0 x1 : ℝ) : mkEuc2 x0 x1 0 = x0 := rfl
@[simp] lemma mkEuc2_apply_1 (x0 x1 : ℝ) : mkEuc2 x0 x1 1 = x1 := rfl

private lemma euc4_ext {x y : Euc 4}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma euc2_ext {x y : Euc 2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

private lemma continuous_euc4_coord (i : Fin 4) : Continuous (fun x : Euc 4 => x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i

private lemma continuous_euc2_coord (i : Fin 2) : Continuous (fun x : Euc 2 => x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i

private lemma continuous_mkEuc4 {α : Type*} [TopologicalSpace α]
    {f0 f1 f2 f3 : α → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous (fun a => mkEuc4 (f0 a) (f1 a) (f2 a) (f3 a)) := by
  unfold mkEuc4
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma continuous_mkEuc2 {α : Type*} [TopologicalSpace α]
    {f0 f1 : α → ℝ} (h0 : Continuous f0) (h1 : Continuous f1) :
    Continuous (fun a => mkEuc2 (f0 a) (f1 a)) := by
  unfold mkEuc2
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1

lemma euc2_norm_sq (u : Euc 2) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

lemma rXY_nonneg (x : Euc 4) : 0 ≤ rXY x := Real.sqrt_nonneg _

lemma sZW_nonneg (x : Euc 4) : 0 ≤ sZW x := Real.sqrt_nonneg _

lemma rXY_sq (x : Euc 4) : (rXY x) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma sZW_sq (x : Euc 4) : (sZW x) ^ 2 = (x 2) ^ 2 + (x 3) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma norm_sq_eq_rXY_sq_add_sZW_sq (x : Euc 4) :
    ‖x‖ ^ 2 = (rXY x) ^ 2 + (sZW x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, rXY_sq, sZW_sq]
  simp [Real.norm_eq_abs]
  ring

lemma rXY_le_norm (x : Euc 4) : rXY x ≤ ‖x‖ := by
  have hsq : (rXY x) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_rXY_sq_add_sZW_sq]
    nlinarith [sq_nonneg (sZW x)]
  nlinarith [rXY_nonneg x, norm_nonneg x]

lemma sZW_le_norm (x : Euc 4) : sZW x ≤ ‖x‖ := by
  have hsq : (sZW x) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_rXY_sq_add_sZW_sq]
    nlinarith [sq_nonneg (rXY x)]
  nlinarith [sZW_nonneg x, norm_nonneg x]

lemma rXY_eq_zero_iff (x : Euc 4) : rXY x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · intro h
    have hsq : (x 0) ^ 2 + (x 1) ^ 2 = 0 := by
      rw [← rXY_sq, h, sq, zero_mul]
    exact ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
           by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  · rintro ⟨h0, h1⟩
    simp [rXY, h0, h1]

lemma sZW_eq_zero_iff (x : Euc 4) : sZW x = 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro h
    have hsq : (x 2) ^ 2 + (x 3) ^ 2 = 0 := by
      rw [← sZW_sq, h, sq, zero_mul]
    exact ⟨by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)],
           by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]⟩
  · rintro ⟨h2, h3⟩
    simp [sZW, h2, h3]

@[simp] lemma rXY_zero : rXY (0 : Euc 4) = 0 := by simp [rXY]

@[simp] lemma sZW_zero : sZW (0 : Euc 4) = 0 := by simp [sZW]

lemma rXY_smul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : Euc 4) :
    rXY (t • x) = t * rXY x := by
  unfold rXY
  have hcoord : (t • x) 0 ^ 2 + (t • x) 1 ^ 2 = t ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by
    change (t * x 0) ^ 2 + (t * x 1) ^ 2 = t ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2)
    ring
  rw [hcoord, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

lemma sZW_smul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : Euc 4) :
    sZW (t • x) = t * sZW x := by
  unfold sZW
  have hcoord : (t • x) 2 ^ 2 + (t • x) 3 ^ 2 = t ^ 2 * ((x 2) ^ 2 + (x 3) ^ 2) := by
    change (t * x 2) ^ 2 + (t * x 3) ^ 2 = t ^ 2 * ((x 2) ^ 2 + (x 3) ^ 2)
    ring
  rw [hcoord, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

lemma continuous_rXY : Continuous rXY := by
  unfold rXY
  exact (((continuous_euc4_coord 0).pow 2).add ((continuous_euc4_coord 1).pow 2)).sqrt

lemma continuous_sZW : Continuous sZW := by
  unfold sZW
  exact (((continuous_euc4_coord 2).pow 2).add ((continuous_euc4_coord 3).pow 2)).sqrt

/-- Radius `a = 1/4` of the core 2-disc of the model red blood cell. -/
noncomputable def rbcA : ℝ := 1 / 4

/-- Thickness parameter `ρ = 1/8` of the solid torus rim of the model red blood cell. -/
noncomputable def rbcRho : ℝ := 1 / 8

lemma rbcA_pos : 0 < rbcA := by unfold rbcA; norm_num

lemma rbcRho_pos : 0 < rbcRho := by unfold rbcRho; norm_num

/-- The flat 2-disc `D²` of radius `1/4` in the `(x 0, x 1)`-plane of `ℝ⁴`. -/
def ModelRBCDisc : Set (Euc 4) :=
  {x : Euc 4 | rXY x ≤ rbcA ∧ x 2 = 0 ∧ x 3 = 0}

/-- The solid 4-torus `S¹ × D³` attached to `ModelRBCDisc` along `S¹ × {0}`. -/
def ModelRBCTorus : Set (Euc 4) :=
  {x : Euc 4 | rbcA ≤ rXY x ∧ rXY x ≤ rbcA + rbcRho ∧ sZW x ≤ rbcRho}

/-- The standard model red blood cell `D² ∪_{S¹ × {*}} (S¹ × D³) ⊆ OpenUnitBall 4`. -/
def ModelRBC : Set (Euc 4) :=
  ModelRBCDisc ∪ ModelRBCTorus

lemma zero_mem_modelRBCDisc : (0 : Euc 4) ∈ ModelRBCDisc := by
  refine ⟨?_, rfl, rfl⟩
  rw [rXY_zero]
  exact rbcA_pos.le

lemma modelRBCDisc_subset_modelRBC : ModelRBCDisc ⊆ ModelRBC :=
  Set.subset_union_left

lemma modelRBCTorus_subset_modelRBC : ModelRBCTorus ⊆ ModelRBC :=
  Set.subset_union_right

lemma zero_mem_modelRBC : (0 : Euc 4) ∈ ModelRBC :=
  modelRBCDisc_subset_modelRBC zero_mem_modelRBCDisc

lemma isClosed_modelRBCDisc : IsClosed ModelRBCDisc := by
  have h1 : IsClosed {x : Euc 4 | rXY x ≤ rbcA} :=
    isClosed_le continuous_rXY continuous_const
  have h2 : IsClosed {x : Euc 4 | x 2 = 0} :=
    isClosed_eq (continuous_euc4_coord 2) continuous_const
  have h3 : IsClosed {x : Euc 4 | x 3 = 0} :=
    isClosed_eq (continuous_euc4_coord 3) continuous_const
  exact h1.inter (h2.inter h3)

lemma isClosed_modelRBCTorus : IsClosed ModelRBCTorus := by
  have h1 : IsClosed {x : Euc 4 | rbcA ≤ rXY x} :=
    isClosed_le continuous_const continuous_rXY
  have h2 : IsClosed {x : Euc 4 | rXY x ≤ rbcA + rbcRho} :=
    isClosed_le continuous_rXY continuous_const
  have h3 : IsClosed {x : Euc 4 | sZW x ≤ rbcRho} :=
    isClosed_le continuous_sZW continuous_const
  exact h1.inter (h2.inter h3)

lemma isClosed_modelRBC : IsClosed ModelRBC :=
  isClosed_modelRBCDisc.union isClosed_modelRBCTorus

lemma modelRBCDisc_subset_ball_half : ModelRBCDisc ⊆ Metric.ball (0 : Euc 4) (1 / 2) := by
  intro x ⟨hr, h2, h3⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hs : sZW x = 0 := (sZW_eq_zero_iff x).mpr ⟨h2, h3⟩
  have hsq : ‖x‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [norm_sq_eq_rXY_sq_add_sZW_sq, hs]
    unfold rbcA at hr
    nlinarith [rXY_nonneg x]
  nlinarith [norm_nonneg x]

lemma modelRBCTorus_subset_ball_half : ModelRBCTorus ⊆ Metric.ball (0 : Euc 4) (1 / 2) := by
  intro x ⟨_, hr, hs⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [norm_sq_eq_rXY_sq_add_sZW_sq]
    unfold rbcA rbcRho at hr
    unfold rbcRho at hs
    nlinarith [rXY_nonneg x, sZW_nonneg x]
  nlinarith [norm_nonneg x]

lemma modelRBC_subset_ball_half : ModelRBC ⊆ Metric.ball (0 : Euc 4) (1 / 2) :=
  Set.union_subset modelRBCDisc_subset_ball_half modelRBCTorus_subset_ball_half

lemma modelRBC_subset_openUnitBall : ModelRBC ⊆ OpenUnitBall 4 :=
  modelRBC_subset_ball_half.trans (Metric.ball_subset_ball (by norm_num))

lemma modelRBCDisc_subset_openUnitBall : ModelRBCDisc ⊆ OpenUnitBall 4 :=
  modelRBCDisc_subset_modelRBC.trans modelRBC_subset_openUnitBall

lemma isCompact_modelRBCDisc : IsCompact ModelRBCDisc :=
  (isCompact_closedBall (0 : Euc 4) 1).of_isClosed_subset isClosed_modelRBCDisc
    (modelRBCDisc_subset_openUnitBall.trans Metric.ball_subset_closedBall)

lemma isCompact_modelRBCTorus : IsCompact ModelRBCTorus :=
  (isCompact_closedBall (0 : Euc 4) 1).of_isClosed_subset isClosed_modelRBCTorus
    ((modelRBCTorus_subset_modelRBC.trans modelRBC_subset_openUnitBall).trans
      Metric.ball_subset_closedBall)

lemma isCompact_modelRBC : IsCompact ModelRBC :=
  isCompact_modelRBCDisc.union isCompact_modelRBCTorus

/-- Explicit homeomorphism showing that `ModelRBCTorus` is a solid 4-torus `S¹ × (D¹ × D²)`. -/
noncomputable def modelRBCTorus_homeomorph_S1_prod_D3 :
    ModelRBCTorus ≃ₜ (UnitSphere 2 × (Set.Icc (-1 : ℝ) 1 × ClosedUnitBall 2)) :=
  let toFun : ModelRBCTorus → UnitSphere 2 × (Set.Icc (-1 : ℝ) 1 × ClosedUnitBall 2) :=
    fun x =>
      let r := rXY x.1
      have hr_pos : 0 < r := lt_of_lt_of_le rbcA_pos x.2.1
      let u : UnitSphere 2 :=
        ⟨mkEuc2 (x.1 0 / r) (x.1 1 / r), by
          rw [Metric.mem_sphere, dist_zero_right]
          have hsq : ‖mkEuc2 (x.1 0 / r) (x.1 1 / r)‖ ^ 2 = 1 := by
            rw [euc2_norm_sq, mkEuc2_apply_0, mkEuc2_apply_1]
            have hne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
            have hr2 : (x.1 0) ^ 2 + (x.1 1) ^ 2 = r ^ 2 := (rXY_sq x.1).symm
            calc
              (x.1 0 / r) ^ 2 + (x.1 1 / r) ^ 2
                  = ((x.1 0) ^ 2 + (x.1 1) ^ 2) / r ^ 2 := by ring
              _ = r ^ 2 / r ^ 2 := by rw [hr2]
              _ = 1 := div_self hne
          nlinarith [norm_nonneg (mkEuc2 (x.1 0 / r) (x.1 1 / r))]⟩
      let t : Set.Icc (-1 : ℝ) 1 :=
        ⟨2 * ((r - rbcA) / rbcRho) - 1, by
          have h1 : 0 ≤ (r - rbcA) / rbcRho := div_nonneg (sub_nonneg.mpr x.2.1) rbcRho_pos.le
          have h2 : (r - rbcA) / rbcRho ≤ 1 :=
            (div_le_one rbcRho_pos).mpr (by linarith [x.2.2.1])
          constructor <;> linarith⟩
      let v : ClosedUnitBall 2 :=
        ⟨mkEuc2 (x.1 2 / rbcRho) (x.1 3 / rbcRho), by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hsq : ‖mkEuc2 (x.1 2 / rbcRho) (x.1 3 / rbcRho)‖ ^ 2 ≤ 1 := by
            rw [euc2_norm_sq, mkEuc2_apply_0, mkEuc2_apply_1]
            have hne : 0 < rbcRho ^ 2 := sq_pos_of_pos rbcRho_pos
            have hs2 : (x.1 2) ^ 2 + (x.1 3) ^ 2 = (sZW x.1) ^ 2 := (sZW_sq x.1).symm
            have hle : (sZW x.1) ^ 2 ≤ rbcRho ^ 2 := by
              nlinarith [sZW_nonneg x.1, x.2.2.2, rbcRho_pos]
            calc
              (x.1 2 / rbcRho) ^ 2 + (x.1 3 / rbcRho) ^ 2
                  = ((x.1 2) ^ 2 + (x.1 3) ^ 2) / rbcRho ^ 2 := by ring
              _ = (sZW x.1) ^ 2 / rbcRho ^ 2 := by rw [hs2]
              _ ≤ 1 := (div_le_one hne).mpr hle
          nlinarith [norm_nonneg (mkEuc2 (x.1 2 / rbcRho) (x.1 3 / rbcRho))]⟩
      (u, (t, v))
  let invFun : UnitSphere 2 × (Set.Icc (-1 : ℝ) 1 × ClosedUnitBall 2) → ModelRBCTorus :=
    fun p =>
      let u := p.1
      let t := p.2.1
      let v := p.2.2
      let r : ℝ := rbcA + ((t.1 + 1) / 2) * rbcRho
      have hr_ge : rbcA ≤ r := by
        dsimp [r]
        have ht : 0 ≤ (t.1 + 1) / 2 := by linarith [t.2.1]
        nlinarith [rbcRho_pos]
      have hr_le : r ≤ rbcA + rbcRho := by
        dsimp [r]
        have ht : (t.1 + 1) / 2 ≤ 1 := by linarith [t.2.2]
        nlinarith [rbcRho_pos]
      have hr_pos : 0 < r := lt_of_lt_of_le rbcA_pos hr_ge
      let x : Euc 4 := mkEuc4 (r * u.1 0) (r * u.1 1) (rbcRho * v.1 0) (rbcRho * v.1 1)
      have hu_sq : (u.1 0) ^ 2 + (u.1 1) ^ 2 = 1 := by
        rw [← euc2_norm_sq, norm_unitSphere u, one_pow]
      have hv_sq : (v.1 0) ^ 2 + (v.1 1) ^ 2 ≤ 1 := by
        rw [← euc2_norm_sq]
        have hv : ‖(v : Euc 2)‖ ≤ 1 := by
          have h := v.2
          rw [Metric.mem_closedBall, dist_zero_right] at h
          exact h
        nlinarith [norm_nonneg (v : Euc 2)]
      have hrXY : rXY x = r := by
        unfold rXY
        simp only [x, mkEuc4_apply_0, mkEuc4_apply_1]
        have h : (r * u.1 0) ^ 2 + (r * u.1 1) ^ 2 = r ^ 2 := by
          calc
            (r * u.1 0) ^ 2 + (r * u.1 1) ^ 2 = r ^ 2 * ((u.1 0) ^ 2 + (u.1 1) ^ 2) := by ring
            _ = r ^ 2 * 1 := by rw [hu_sq]
            _ = r ^ 2 := mul_one _
        rw [h, Real.sqrt_sq hr_pos.le]
      have hsZW : sZW x ≤ rbcRho := by
        unfold sZW
        simp only [x, mkEuc4_apply_2, mkEuc4_apply_3]
        have h : (rbcRho * v.1 0) ^ 2 + (rbcRho * v.1 1) ^ 2 ≤ rbcRho ^ 2 := by
          have : (rbcRho * v.1 0) ^ 2 + (rbcRho * v.1 1) ^ 2 =
              rbcRho ^ 2 * ((v.1 0) ^ 2 + (v.1 1) ^ 2) := by ring
          rw [this]
          nlinarith [sq_nonneg rbcRho]
        exact (Real.sqrt_le_iff).mpr ⟨rbcRho_pos.le, h⟩
      ⟨x, ⟨hrXY ▸ hr_ge, hrXY ▸ hr_le, hsZW⟩⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext
    have hr_pos : 0 < rXY x.1 := lt_of_lt_of_le rbcA_pos x.2.1
    have hr_eq : rbcA + ((2 * ((rXY x.1 - rbcA) / rbcRho) - 1 + 1) / 2) * rbcRho = rXY x.1 := by
      have hne : rbcRho ≠ 0 := rbcRho_pos.ne'
      field_simp [hne]
      ring
    apply euc4_ext
    · change (rbcA + ((2 * ((rXY x.1 - rbcA) / rbcRho) - 1 + 1) / 2) * rbcRho) *
          (x.1 0 / rXY x.1) = x.1 0
      rw [hr_eq, mul_div_cancel₀ _ hr_pos.ne']
    · change (rbcA + ((2 * ((rXY x.1 - rbcA) / rbcRho) - 1 + 1) / 2) * rbcRho) *
          (x.1 1 / rXY x.1) = x.1 1
      rw [hr_eq, mul_div_cancel₀ _ hr_pos.ne']
    · change rbcRho * (x.1 2 / rbcRho) = x.1 2
      exact mul_div_cancel₀ _ rbcRho_pos.ne'
    · change rbcRho * (x.1 3 / rbcRho) = x.1 3
      exact mul_div_cancel₀ _ rbcRho_pos.ne'
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨u, t, v⟩
    let r : ℝ := rbcA + ((t.1 + 1) / 2) * rbcRho
    have hr_ge : rbcA ≤ r := by
      dsimp [r]
      have ht : 0 ≤ (t.1 + 1) / 2 := by linarith [t.2.1]
      nlinarith [rbcRho_pos]
    have hr_pos : 0 < r := lt_of_lt_of_le rbcA_pos hr_ge
    have hu_sq : (u.1 0) ^ 2 + (u.1 1) ^ 2 = 1 := by
      rw [← euc2_norm_sq, norm_unitSphere u, one_pow]
    have hrXY : rXY (invFun (u, t, v)).1 = r := by
      change Real.sqrt ((r * u.1 0) ^ 2 + (r * u.1 1) ^ 2) = r
      have h : (r * u.1 0) ^ 2 + (r * u.1 1) ^ 2 = r ^ 2 := by
        calc
          (r * u.1 0) ^ 2 + (r * u.1 1) ^ 2 = r ^ 2 * ((u.1 0) ^ 2 + (u.1 1) ^ 2) := by ring
          _ = r ^ 2 * 1 := by rw [hu_sq]
          _ = r ^ 2 := mul_one _
      rw [h, Real.sqrt_sq hr_pos.le]
    apply Prod.ext
    · apply Subtype.ext
      apply euc2_ext
      · change (r * u.1 0) / rXY (invFun (u, t, v)).1 = u.1 0
        rw [hrXY, mul_div_cancel_left₀ _ hr_pos.ne']
      · change (r * u.1 1) / rXY (invFun (u, t, v)).1 = u.1 1
        rw [hrXY, mul_div_cancel_left₀ _ hr_pos.ne']
    · apply Prod.ext
      · apply Subtype.ext
        change 2 * ((rXY (invFun (u, t, v)).1 - rbcA) / rbcRho) - 1 = t.1
        rw [hrXY]
        dsimp [r]
        have hne : rbcRho ≠ 0 := rbcRho_pos.ne'
        field_simp [hne]
        ring
      · apply Subtype.ext
        apply euc2_ext
        · change (rbcRho * v.1 0) / rbcRho = v.1 0
          exact mul_div_cancel_left₀ _ rbcRho_pos.ne'
        · change (rbcRho * v.1 1) / rbcRho = v.1 1
          exact mul_div_cancel_left₀ _ rbcRho_pos.ne'
  have hcont_to : Continuous toFun := by
    have hr_cont : Continuous (fun x : ModelRBCTorus => rXY x.1) :=
      continuous_rXY.comp continuous_subtype_val
    have hr_ne : ∀ x : ModelRBCTorus, rXY x.1 ≠ 0 := fun x =>
      (lt_of_lt_of_le rbcA_pos x.2.1).ne'
    have hu_cont : Continuous (fun x : ModelRBCTorus => (toFun x).1) := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_mkEuc2
        (((continuous_euc4_coord 0).comp continuous_subtype_val).div hr_cont hr_ne)
        (((continuous_euc4_coord 1).comp continuous_subtype_val).div hr_cont hr_ne)
    have ht_cont : Continuous (fun x : ModelRBCTorus => (toFun x).2.1) := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_const.mul ((hr_cont.sub continuous_const).div_const rbcRho)).sub
        continuous_const
    have hv_cont : Continuous (fun x : ModelRBCTorus => (toFun x).2.2) := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_mkEuc2
        (((continuous_euc4_coord 2).comp continuous_subtype_val).div_const rbcRho)
        (((continuous_euc4_coord 3).comp continuous_subtype_val).div_const rbcRho)
    exact hu_cont.prodMk (ht_cont.prodMk hv_cont)
  have hcont_inv : Continuous invFun := by
    refine Continuous.subtype_mk ?_ _
    have hr_cont :
        Continuous (fun p : UnitSphere 2 × (Set.Icc (-1 : ℝ) 1 × ClosedUnitBall 2) =>
          rbcA + ((p.2.1.1 + 1) / 2) * rbcRho) :=
      continuous_const.add
        ((((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).add
            continuous_const).div_const 2).mul continuous_const)
    have hu0 : Continuous (fun p : UnitSphere 2 × (Set.Icc (-1 : ℝ) 1 × ClosedUnitBall 2) =>
        p.1.1 0) :=
      (continuous_euc2_coord 0).comp (continuous_subtype_val.comp continuous_fst)
    have hu1 : Continuous (fun p : UnitSphere 2 × (Set.Icc (-1 : ℝ) 1 × ClosedUnitBall 2) =>
        p.1.1 1) :=
      (continuous_euc2_coord 1).comp (continuous_subtype_val.comp continuous_fst)
    have hv0 : Continuous (fun p : UnitSphere 2 × (Set.Icc (-1 : ℝ) 1 × ClosedUnitBall 2) =>
        p.2.2.1 0) :=
      (continuous_euc2_coord 0).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hv1 : Continuous (fun p : UnitSphere 2 × (Set.Icc (-1 : ℝ) 1 × ClosedUnitBall 2) =>
        p.2.2.1 1) :=
      (continuous_euc2_coord 1).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    exact continuous_mkEuc4
      (hr_cont.mul hu0) (hr_cont.mul hu1)
      (continuous_const.mul hv0) (continuous_const.mul hv1)
  { toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv }

/-- The core 2-disc `ModelRBCDisc` is starlike at `0`. -/
theorem isStarlikeAt_zero_modelRBCDisc : IsStarlikeAt (0 : Euc 4) ModelRBCDisc := by
  refine ⟨isCompact_modelRBCDisc, modelRBCDisc_subset_openUnitBall, zero_mem_modelRBCDisc, ?_⟩
  intro x ⟨hr, h2, h3⟩ t ⟨ht0, ht1⟩
  rw [zero_add, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [rXY_smul_of_nonneg ht0]
    nlinarith [rXY_nonneg x]
  · change t * x 2 = 0
    simp [h2]
  · change t * x 3 = 0
    simp [h3]

/-! ## Section 2: Explicit Algebraic Collapse Map `rbcCollapse : Euc 4 → Euc 4` -/

/-- Radial profile function collapsing `[0, rbcA]` to `0` when `s = 0` and expanding strictly
monotonically for all `s > 0`. -/
noncomputable def rbcPhi (r s : ℝ) : ℝ :=
  if r ≤ rbcA then (s ^ 2 / (s ^ 2 + 1)) * r
  else (s ^ 2 / (s ^ 2 + 1)) * rbcA + (r - rbcA)

lemma rbcPhi_eq_min_max (r s : ℝ) :
    rbcPhi r s = (s ^ 2 / (s ^ 2 + 1)) * min r rbcA + max (r - rbcA) 0 := by
  unfold rbcPhi
  split_ifs with h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · have hge : rbcA ≤ r := le_of_not_ge h
    rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]

lemma continuous_rbcPhi : Continuous (fun p : ℝ × ℝ => rbcPhi p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => rbcPhi p.1 p.2) =
      fun p : ℝ × ℝ => (p.2 ^ 2 / (p.2 ^ 2 + 1)) * min p.1 rbcA + max (p.1 - rbcA) 0 := by
    ext p
    exact rbcPhi_eq_min_max p.1 p.2
  rw [heq]
  have hden : ∀ p : ℝ × ℝ, p.2 ^ 2 + 1 ≠ 0 := fun p => by positivity
  have hlam : Continuous (fun p : ℝ × ℝ => p.2 ^ 2 / (p.2 ^ 2 + 1)) :=
    (continuous_snd.pow 2).div ((continuous_snd.pow 2).add continuous_const) hden
  exact (hlam.mul (continuous_fst.min continuous_const)).add
    ((continuous_fst.sub continuous_const).max continuous_const)

lemma rbcPhi_nonneg {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : 0 ≤ rbcPhi r s := by
  unfold rbcPhi
  have hlam : 0 ≤ s ^ 2 / (s ^ 2 + 1) := by positivity
  split_ifs with h
  · exact mul_nonneg hlam hr
  · have hge : 0 ≤ r - rbcA := by linarith
    exact add_nonneg (mul_nonneg hlam rbcA_pos.le) hge

@[simp] lemma rbcPhi_zero_left (s : ℝ) : rbcPhi 0 s = 0 := by
  unfold rbcPhi
  rw [ite_eq_left rbcA_pos.le, mul_zero]

lemma rbcPhi_le_self {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : rbcPhi r s ≤ r := by
  unfold rbcPhi
  have hlam_le : s ^ 2 / (s ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  split_ifs with h
  · nlinarith
  · nlinarith [rbcA_pos]

lemma sub_rbcA_le_rbcPhi {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : r - rbcA ≤ rbcPhi r s := by
  unfold rbcPhi
  have hlam : 0 ≤ s ^ 2 / (s ^ 2 + 1) := by positivity
  split_ifs with h
  · have h1 : r - rbcA ≤ 0 := sub_nonpos.mpr h
    have h2 : 0 ≤ (s ^ 2 / (s ^ 2 + 1)) * r := mul_nonneg hlam hr
    linarith
  · have h1 : 0 ≤ (s ^ 2 / (s ^ 2 + 1)) * rbcA := mul_nonneg hlam rbcA_pos.le
    linarith

lemma rbcPhi_of_ge_rbcA {r : ℝ} (hr : rbcA ≤ r) (s : ℝ) :
    rbcPhi r s = (s ^ 2 / (s ^ 2 + 1)) * rbcA + (r - rbcA) := by
  unfold rbcPhi
  split_ifs with h
  · have heq : r = rbcA := le_antisymm h hr
    rw [heq, sub_self, add_zero]
  · rfl

lemma rbcPhi_strictMono_of_ne_zero {s : ℝ} (hs : s ≠ 0) : StrictMono (fun r => rbcPhi r s) := by
  intro r₁ r₂ hlt
  have hlam : 0 < s ^ 2 / (s ^ 2 + 1) := div_pos (sq_pos_of_ne_zero hs) (by positivity)
  dsimp only
  unfold rbcPhi
  split_ifs with h1 h2 h2
  · exact mul_lt_mul_of_pos_left hlt hlam
  · have hle : (s ^ 2 / (s ^ 2 + 1)) * r₁ ≤ (s ^ 2 / (s ^ 2 + 1)) * rbcA :=
      mul_le_mul_of_nonneg_left h1 hlam.le
    linarith
  · linarith
  · linarith

/-- Radial scaling factor in the `(x 0, x 1)`-plane for `rbcCollapse`. -/
noncomputable def rbcScale (x : Euc 4) : ℝ :=
  if rXY x = 0 then 0 else rbcPhi (rXY x) (sZW x) / rXY x

/-- Explicit algebraic quotient map `Euc 4 → Euc 4` collapsing `ModelRBCDisc` to `0`. -/
noncomputable def rbcCollapse (x : Euc 4) : Euc 4 :=
  mkEuc4 (rbcScale x * x 0) (rbcScale x * x 1) (x 2) (x 3)

@[simp] lemma rbcCollapse_zero : rbcCollapse (0 : Euc 4) = 0 := by
  apply euc4_ext <;> simp [rbcCollapse, rbcScale]

lemma rbcScale_nonneg (x : Euc 4) : 0 ≤ rbcScale x := by
  unfold rbcScale
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (rbcPhi_nonneg (rXY_nonneg x) (sZW x)) (rXY_nonneg x)

lemma rXY_rbcCollapse (x : Euc 4) : rXY (rbcCollapse x) = rbcPhi (rXY x) (sZW x) := by
  by_cases hr : rXY x = 0
  · have h01 : x 0 = 0 ∧ x 1 = 0 := (rXY_eq_zero_iff x).mp hr
    rw [hr, rbcPhi_zero_left]
    simp [rbcCollapse, rbcScale, rXY, h01.1, h01.2]
  · change Real.sqrt ((rbcScale x * x 0) ^ 2 + (rbcScale x * x 1) ^ 2) = rbcPhi (rXY x) (sZW x)
    have hsq : (rbcScale x * x 0) ^ 2 + (rbcScale x * x 1) ^ 2 =
        (rbcPhi (rXY x) (sZW x)) ^ 2 := by
      have hsc : rbcScale x = rbcPhi (rXY x) (sZW x) / rXY x := ite_eq_right hr
      rw [hsc]
      have hr2 : (x 0) ^ 2 + (x 1) ^ 2 = (rXY x) ^ 2 := (rXY_sq x).symm
      calc
        (rbcPhi (rXY x) (sZW x) / rXY x * x 0) ^ 2 +
            (rbcPhi (rXY x) (sZW x) / rXY x * x 1) ^ 2
            = (rbcPhi (rXY x) (sZW x) / rXY x) ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
        _ = (rbcPhi (rXY x) (sZW x) / rXY x) ^ 2 * (rXY x) ^ 2 := by rw [hr2]
        _ = (rbcPhi (rXY x) (sZW x)) ^ 2 := by
              rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr)]
    rw [hsq, Real.sqrt_sq (rbcPhi_nonneg (rXY_nonneg x) (sZW x))]

lemma sZW_rbcCollapse (x : Euc 4) : sZW (rbcCollapse x) = sZW x := rfl

lemma norm_rbcCollapse_le (x : Euc 4) : ‖rbcCollapse x‖ ≤ ‖x‖ := by
  have hsq : ‖rbcCollapse x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_rXY_sq_add_sZW_sq, norm_sq_eq_rXY_sq_add_sZW_sq,
      rXY_rbcCollapse, sZW_rbcCollapse]
    have h1 := rbcPhi_nonneg (rXY_nonneg x) (sZW x)
    have h2 := rbcPhi_le_self (rXY_nonneg x) (sZW x)
    nlinarith [rXY_nonneg x]
  nlinarith [norm_nonneg (rbcCollapse x), norm_nonneg x]

lemma norm_le_norm_rbcCollapse_add (x : Euc 4) : ‖x‖ ≤ ‖rbcCollapse x‖ + rbcA := by
  have hphi_le : rbcPhi (rXY x) (sZW x) ≤ ‖rbcCollapse x‖ := by
    rw [← rXY_rbcCollapse]
    exact rXY_le_norm (rbcCollapse x)
  have hr_le : rXY x ≤ rbcPhi (rXY x) (sZW x) + rbcA := by
    linarith [sub_rbcA_le_rbcPhi (rXY_nonneg x) (sZW x)]
  have hsq : ‖x‖ ^ 2 ≤ (‖rbcCollapse x‖ + rbcA) ^ 2 := by
    rw [norm_sq_eq_rXY_sq_add_sZW_sq]
    have h2 : ‖rbcCollapse x‖ ^ 2 = (rbcPhi (rXY x) (sZW x)) ^ 2 + (sZW x) ^ 2 := by
      rw [norm_sq_eq_rXY_sq_add_sZW_sq, rXY_rbcCollapse, sZW_rbcCollapse]
    nlinarith [rXY_nonneg x, rbcPhi_nonneg (rXY_nonneg x) (sZW x), rbcA_pos, norm_nonneg (rbcCollapse x)]
  nlinarith [norm_nonneg x, norm_nonneg (rbcCollapse x), rbcA_pos]

private lemma continuousAt_rbcCollapse_coord0 (x₀ : Euc 4) :
    ContinuousAt (fun x : Euc 4 => rbcScale x * x 0) x₀ := by
  by_cases hr : rXY x₀ = 0
  · have h01 : x₀ 0 = 0 ∧ x₀ 1 = 0 := (rXY_eq_zero_iff x₀).mp hr
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [Real.dist_eq]
    have hval0 : rbcScale x₀ * x₀ 0 = 0 := by simp [rbcScale, hr]
    rw [hval0, sub_zero]
    have habs : |rbcScale x * x 0| ≤ rXY (rbcCollapse x) := by
      have hsq : (rbcScale x * x 0) ^ 2 ≤ (rXY (rbcCollapse x)) ^ 2 := by
        rw [rXY_sq]
        simp only [rbcCollapse, mkEuc4_apply_0, mkEuc4_apply_1]
        nlinarith [sq_nonneg (rbcScale x * x 1)]
      have hsq' : |rbcScale x * x 0| ^ 2 ≤ (rXY (rbcCollapse x)) ^ 2 := by
        rw [sq_abs]
        exact hsq
      nlinarith [abs_nonneg (rbcScale x * x 0), rXY_nonneg (rbcCollapse x)]
    have hle_r : rXY (rbcCollapse x) ≤ rXY x := by
      rw [rXY_rbcCollapse]
      exact rbcPhi_le_self (rXY_nonneg x) (sZW x)
    have hr_le_dist : rXY x ≤ dist x x₀ := by
      rw [dist_eq_norm]
      have hsq : (rXY x) ^ 2 ≤ ‖x - x₀‖ ^ 2 := by
        rw [rXY_sq, norm_sq_eq_rXY_sq_add_sZW_sq, rXY_sq]
        have hd0 : (x - x₀) 0 = x 0 := by change x 0 - x₀ 0 = x 0; simp [h01.1]
        have hd1 : (x - x₀) 1 = x 1 := by change x 1 - x₀ 1 = x 1; simp [h01.2]
        rw [hd0, hd1]
        nlinarith [sq_nonneg (sZW (x - x₀))]
      nlinarith [rXY_nonneg x, norm_nonneg (x - x₀)]
    exact lt_of_le_of_lt (le_trans habs (le_trans hle_r hr_le_dist)) hx
  · have hopen : IsOpen {x : Euc 4 | rXY x ≠ 0} :=
      isOpen_ne.preimage continuous_rXY
    have hcont_aux :
        ContinuousAt (fun x : Euc 4 => (rbcPhi (rXY x) (sZW x) / rXY x) * x 0) x₀ := by
      have hphi : Continuous (fun x : Euc 4 => rbcPhi (rXY x) (sZW x)) :=
        continuous_rbcPhi.comp (continuous_rXY.prodMk continuous_sZW)
      exact ((hphi.continuousAt.div continuous_rXY.continuousAt hr).mul
        (continuous_euc4_coord 0).continuousAt)
    refine hcont_aux.congr ?_
    filter_upwards [hopen.mem_nhds hr] with x hx
    simp [rbcScale, hx]

private lemma continuousAt_rbcCollapse_coord1 (x₀ : Euc 4) :
    ContinuousAt (fun x : Euc 4 => rbcScale x * x 1) x₀ := by
  by_cases hr : rXY x₀ = 0
  · have h01 : x₀ 0 = 0 ∧ x₀ 1 = 0 := (rXY_eq_zero_iff x₀).mp hr
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [Real.dist_eq]
    have hval0 : rbcScale x₀ * x₀ 1 = 0 := by simp [rbcScale, hr]
    rw [hval0, sub_zero]
    have habs : |rbcScale x * x 1| ≤ rXY (rbcCollapse x) := by
      have hsq : (rbcScale x * x 1) ^ 2 ≤ (rXY (rbcCollapse x)) ^ 2 := by
        rw [rXY_sq]
        simp only [rbcCollapse, mkEuc4_apply_0, mkEuc4_apply_1]
        nlinarith [sq_nonneg (rbcScale x * x 0)]
      have hsq' : |rbcScale x * x 1| ^ 2 ≤ (rXY (rbcCollapse x)) ^ 2 := by
        rw [sq_abs]
        exact hsq
      nlinarith [abs_nonneg (rbcScale x * x 1), rXY_nonneg (rbcCollapse x)]
    have hle_r : rXY (rbcCollapse x) ≤ rXY x := by
      rw [rXY_rbcCollapse]
      exact rbcPhi_le_self (rXY_nonneg x) (sZW x)
    have hr_le_dist : rXY x ≤ dist x x₀ := by
      rw [dist_eq_norm]
      have hsq : (rXY x) ^ 2 ≤ ‖x - x₀‖ ^ 2 := by
        rw [rXY_sq, norm_sq_eq_rXY_sq_add_sZW_sq, rXY_sq]
        have hd0 : (x - x₀) 0 = x 0 := by change x 0 - x₀ 0 = x 0; simp [h01.1]
        have hd1 : (x - x₀) 1 = x 1 := by change x 1 - x₀ 1 = x 1; simp [h01.2]
        rw [hd0, hd1]
        nlinarith [sq_nonneg (sZW (x - x₀))]
      nlinarith [rXY_nonneg x, norm_nonneg (x - x₀)]
    exact lt_of_le_of_lt (le_trans habs (le_trans hle_r hr_le_dist)) hx
  · have hopen : IsOpen {x : Euc 4 | rXY x ≠ 0} :=
      isOpen_ne.preimage continuous_rXY
    have hcont_aux :
        ContinuousAt (fun x : Euc 4 => (rbcPhi (rXY x) (sZW x) / rXY x) * x 1) x₀ := by
      have hphi : Continuous (fun x : Euc 4 => rbcPhi (rXY x) (sZW x)) :=
        continuous_rbcPhi.comp (continuous_rXY.prodMk continuous_sZW)
      exact ((hphi.continuousAt.div continuous_rXY.continuousAt hr).mul
        (continuous_euc4_coord 1).continuousAt)
    refine hcont_aux.congr ?_
    filter_upwards [hopen.mem_nhds hr] with x hx
    simp [rbcScale, hx]

lemma continuous_rbcCollapse : Continuous rbcCollapse :=
  continuous_mkEuc4
    (continuous_iff_continuousAt.mpr continuousAt_rbcCollapse_coord0)
    (continuous_iff_continuousAt.mpr continuousAt_rbcCollapse_coord1)
    (continuous_euc4_coord 2)
    (continuous_euc4_coord 3)

lemma rbcCollapse_eq_zero_of_mem_disc {x : Euc 4} (hx : x ∈ ModelRBCDisc) :
    rbcCollapse x = 0 := by
  rcases hx with ⟨hr, h2, h3⟩
  have hs : sZW x = 0 := (sZW_eq_zero_iff x).mpr ⟨h2, h3⟩
  have hphi : rbcPhi (rXY x) (sZW x) = 0 := by
    rw [hs]
    unfold rbcPhi
    rw [ite_eq_left hr]
    simp
  have hsc : rbcScale x = 0 := by
    unfold rbcScale
    split_ifs
    · rfl
    · rw [hphi, zero_div]
  apply euc4_ext
  · simp [rbcCollapse, hsc]
  · simp [rbcCollapse, hsc]
  · simp [rbcCollapse, h2]
  · simp [rbcCollapse, h3]

/-- Exact fiber characterization of `rbcCollapse`: it collapses `ModelRBCDisc` to a single point
and is injective everywhere else. -/
theorem rbcCollapse_eq_iff (x y : Euc 4) :
    rbcCollapse x = rbcCollapse y ↔ x = y ∨ (x ∈ ModelRBCDisc ∧ y ∈ ModelRBCDisc) := by
  constructor
  · intro hxy
    have h2 : x 2 = y 2 := by
      have := congrArg (fun z : Euc 4 => z 2) hxy
      simpa [rbcCollapse] using this
    have h3 : x 3 = y 3 := by
      have := congrArg (fun z : Euc 4 => z 3) hxy
      simpa [rbcCollapse] using this
    have hs_eq : sZW x = sZW y := by simp [sZW, h2, h3]
    have hphi_eq : rbcPhi (rXY x) (sZW x) = rbcPhi (rXY y) (sZW x) := by
      have h1 := congrArg rXY hxy
      rw [rXY_rbcCollapse, rXY_rbcCollapse, ← hs_eq] at h1
      exact h1
    by_cases hs : sZW x = 0
    · have hx23 : x 2 = 0 ∧ x 3 = 0 := (sZW_eq_zero_iff x).mp hs
      have hy23 : y 2 = 0 ∧ y 3 = 0 := ⟨h2 ▸ hx23.1, h3 ▸ hx23.2⟩
      rw [hs] at hphi_eq
      by_cases hrx : rXY x ≤ rbcA <;> by_cases hry : rXY y ≤ rbcA
      · exact Or.inr ⟨⟨hrx, hx23.1, hx23.2⟩, ⟨hry, hy23.1, hy23.2⟩⟩
      · exfalso
        unfold rbcPhi at hphi_eq
        rw [ite_eq_left hrx, ite_eq_right hry] at hphi_eq
        simp at hphi_eq
        linarith
      · exfalso
        unfold rbcPhi at hphi_eq
        rw [ite_eq_right hrx, ite_eq_left hry] at hphi_eq
        simp at hphi_eq
        linarith
      · left
        have hr_eq : rXY x = rXY y := by
          unfold rbcPhi at hphi_eq
          rw [ite_eq_right hrx, ite_eq_right hry] at hphi_eq
          simp at hphi_eq
          linarith
        have hrx_pos : 0 < rXY x := lt_trans rbcA_pos (lt_of_not_ge hrx)
        have hphi_pos : 0 < rbcPhi (rXY x) (sZW x) := by
          rw [hs]
          unfold rbcPhi
          rw [ite_eq_right hrx]
          simp
          linarith
        have hsc_pos : 0 < rbcScale x := by
          unfold rbcScale
          rw [ite_eq_right hrx_pos.ne']
          exact div_pos hphi_pos hrx_pos
        have hsc_eq : rbcScale x = rbcScale y := by
          unfold rbcScale
          rw [hr_eq, hs_eq]
        have hc0 : rbcScale x * x 0 = rbcScale y * y 0 := by
          have := congrArg (fun z : Euc 4 => z 0) hxy
          simpa [rbcCollapse] using this
        have hc1 : rbcScale x * x 1 = rbcScale y * y 1 := by
          have := congrArg (fun z : Euc 4 => z 1) hxy
          simpa [rbcCollapse] using this
        rw [← hsc_eq] at hc0 hc1
        exact euc4_ext (mul_left_cancel₀ hsc_pos.ne' hc0)
          (mul_left_cancel₀ hsc_pos.ne' hc1) h2 h3
    · left
      have hr_eq : rXY x = rXY y := (rbcPhi_strictMono_of_ne_zero hs).injective hphi_eq
      by_cases hrx : rXY x = 0
      · have hx01 : x 0 = 0 ∧ x 1 = 0 := (rXY_eq_zero_iff x).mp hrx
        have hy01 : y 0 = 0 ∧ y 1 = 0 := (rXY_eq_zero_iff y).mp (hr_eq ▸ hrx)
        exact euc4_ext (hx01.1.trans hy01.1.symm) (hx01.2.trans hy01.2.symm) h2 h3
      · have hrx_pos : 0 < rXY x := lt_of_le_of_ne (rXY_nonneg x) (Ne.symm hrx)
        have hphi_pos : 0 < rbcPhi (rXY x) (sZW x) := by
          have h := rbcPhi_strictMono_of_ne_zero hs hrx_pos
          dsimp only at h
          rwa [rbcPhi_zero_left] at h
        have hsc_pos : 0 < rbcScale x := by
          unfold rbcScale
          rw [ite_eq_right hrx]
          exact div_pos hphi_pos hrx_pos
        have hsc_eq : rbcScale x = rbcScale y := by
          unfold rbcScale
          rw [hr_eq, hs_eq]
        have hc0 : rbcScale x * x 0 = rbcScale y * y 0 := by
          have := congrArg (fun z : Euc 4 => z 0) hxy
          simpa [rbcCollapse] using this
        have hc1 : rbcScale x * x 1 = rbcScale y * y 1 := by
          have := congrArg (fun z : Euc 4 => z 1) hxy
          simpa [rbcCollapse] using this
        rw [← hsc_eq] at hc0 hc1
        exact euc4_ext (mul_left_cancel₀ hsc_pos.ne' hc0)
          (mul_left_cancel₀ hsc_pos.ne' hc1) h2 h3
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [rbcCollapse_eq_zero_of_mem_disc hx, rbcCollapse_eq_zero_of_mem_disc hy]

lemma rbcCollapse_surjective : Function.Surjective rbcCollapse := by
  intro y
  set u := rXY y
  set s := sZW y
  by_cases hu : u = 0
  · refine ⟨y, ?_⟩
    have hy01 : y 0 = 0 ∧ y 1 = 0 := (rXY_eq_zero_iff y).mp hu
    apply euc4_ext
    · simp [rbcCollapse, hy01.1]
    · simp [rbcCollapse, hy01.2]
    · rfl
    · rfl
  · have hu_pos : 0 < u := lt_of_le_of_ne (rXY_nonneg y) (Ne.symm hu)
    have hpre_r : ∃ r : ℝ, 0 < r ∧ rbcPhi r s = u := by
      by_cases hs : s = 0
      · refine ⟨u + rbcA, by linarith [rbcA_pos], ?_⟩
        rw [hs]
        unfold rbcPhi
        rw [ite_eq_right (by linarith)]
        simp
      · set lam := s ^ 2 / (s ^ 2 + 1)
        have hlam_pos : 0 < lam := div_pos (sq_pos_of_ne_zero hs) (by positivity)
        by_cases hle : u ≤ lam * rbcA
        · refine ⟨u / lam, div_pos hu_pos hlam_pos, ?_⟩
          unfold rbcPhi
          have hr_le : u / lam ≤ rbcA := (div_le_iff₀ hlam_pos).mpr (by linarith)
          rw [ite_eq_left hr_le]
          exact mul_div_cancel₀ u hlam_pos.ne'
        · refine ⟨rbcA + (u - lam * rbcA), by linarith [rbcA_pos], ?_⟩
          unfold rbcPhi
          rw [ite_eq_right (by linarith)]
          dsimp [lam]
          ring
    rcases hpre_r with ⟨r, hr_pos, hphi_eq⟩
    let x : Euc 4 := mkEuc4 ((r / u) * y 0) ((r / u) * y 1) (y 2) (y 3)
    have hrx : rXY x = r := by
      unfold rXY
      simp only [x, mkEuc4_apply_0, mkEuc4_apply_1]
      have hsq : (r / u * y 0) ^ 2 + (r / u * y 1) ^ 2 = r ^ 2 := by
        have hy2 : (y 0) ^ 2 + (y 1) ^ 2 = u ^ 2 := (rXY_sq y).symm
        calc
          (r / u * y 0) ^ 2 + (r / u * y 1) ^ 2 = (r / u) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) := by ring
          _ = (r / u) ^ 2 * u ^ 2 := by rw [hy2]
          _ = r ^ 2 := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hu)]
      rw [hsq, Real.sqrt_sq hr_pos.le]
    have hsx : sZW x = s := rfl
    have hsc : rbcScale x = u / r := by
      unfold rbcScale
      rw [hrx, hsx, ite_eq_right hr_pos.ne', hphi_eq]
    refine ⟨x, ?_⟩
    apply euc4_ext
    · change rbcScale x * ((r / u) * y 0) = y 0
      rw [hsc]
      field_simp [hr_pos.ne', hu_pos.ne']
    · change rbcScale x * ((r / u) * y 1) = y 1
      rw [hsc]
      field_simp [hr_pos.ne', hu_pos.ne']
    · rfl
    · rfl

lemma isClosedMap_rbcCollapse : IsClosedMap rbcCollapse := by
  intro K hK
  rw [← closure_subset_iff_isClosed]
  intro y hy
  let B : Set (Euc 4) := Metric.closedBall (0 : Euc 4) (‖y‖ + 1 + rbcA)
  have hKB_compact : IsCompact (K ∩ B) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (hK.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have himg_closed : IsClosed (rbcCollapse '' (K ∩ B)) :=
    (hKB_compact.image continuous_rbcCollapse).isClosed
  have hy_cl : y ∈ closure (rbcCollapse '' (K ∩ B)) := by
    rw [mem_closure_iff]
    intro o ho hyo
    have ho' : IsOpen (o ∩ Metric.ball y 1) := ho.inter Metric.isOpen_ball
    have hyo' : y ∈ o ∩ Metric.ball y 1 := ⟨hyo, Metric.mem_ball_self zero_lt_one⟩
    rcases (mem_closure_iff.mp hy) (o ∩ Metric.ball y 1) ho' hyo' with
      ⟨z, ⟨hzo, hzball⟩, x, hxK, rfl⟩
    have hznorm : ‖rbcCollapse x‖ ≤ ‖y‖ + 1 := by
      have hdist : ‖rbcCollapse x - y‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hzball
      have htri : ‖rbcCollapse x‖ ≤ ‖rbcCollapse x - y‖ + ‖y‖ := by
        simpa [sub_add_cancel] using norm_add_le (rbcCollapse x - y) y
      linarith
    have hxB : x ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_le_norm_rbcCollapse_add x]
    exact ⟨rbcCollapse x, hzo, x, ⟨hxK, hxB⟩, rfl⟩
  rw [himg_closed.closure_eq] at hy_cl
  exact Set.image_mono Set.inter_subset_left hy_cl

theorem isQuotientMap_rbcCollapse : Topology.IsQuotientMap rbcCollapse :=
  isClosedMap_rbcCollapse.isQuotientMap continuous_rbcCollapse rbcCollapse_surjective

/-- Explicit homeomorphism `(Euc 4 / ModelRBCDisc) ≃ₜ Euc 4` induced by `rbcCollapse`. -/
noncomputable def rbcQuotHomeo : (singletonDecomp ModelRBCDisc).QuotSpace ≃ₜ Euc 4 :=
  homeomorphOfIsQuotientMap (singletonDecomp ModelRBCDisc).proj_isQuotientMap
    isQuotientMap_rbcCollapse fun x₁ x₂ => by
      rw [Decomposition.proj_eq_iff, singletonDecomp_rel_iff, rbcCollapse_eq_iff]

lemma rbcQuotHomeo_apply (x : Euc 4) :
    rbcQuotHomeo ((singletonDecomp ModelRBCDisc).proj x) = rbcCollapse x :=
  homeomorphOfIsQuotientMap_apply (singletonDecomp ModelRBCDisc).proj_isQuotientMap
    isQuotientMap_rbcCollapse _ x

/-! ## Section 3: Starlikeness of `rbcCollapse '' ModelRBC` -/

/-- Exact coordinate characterization of the collapsed model red blood cell `rbcCollapse '' ModelRBC`. -/
theorem mem_rbcCollapse_modelRBC_iff (y : Euc 4) :
    y ∈ rbcCollapse '' ModelRBC ↔
      y = 0 ∨ (sZW y ≤ rbcRho ∧
        (sZW y ^ 2 / (sZW y ^ 2 + 1)) * rbcA ≤ rXY y ∧
        rXY y ≤ (sZW y ^ 2 / (sZW y ^ 2 + 1)) * rbcA + rbcRho) := by
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl (rbcCollapse_eq_zero_of_mem_disc hx)
    · right
      rcases hx with ⟨hr_ge, hr_le, hs_le⟩
      rw [rXY_rbcCollapse, sZW_rbcCollapse, rbcPhi_of_ge_rbcA hr_ge]
      refine ⟨hs_le, ?_, ?_⟩ <;> linarith
  · rintro (rfl | ⟨hs_le, hlow, hhigh⟩)
    · exact ⟨0, zero_mem_modelRBC, rbcCollapse_zero⟩
    · set u := rXY y
      set s := sZW y
      by_cases hu : u = 0
      · have hlam0 : s ^ 2 / (s ^ 2 + 1) = 0 := by
          have h1 : 0 ≤ s ^ 2 / (s ^ 2 + 1) := by positivity
          have h2 : (s ^ 2 / (s ^ 2 + 1)) * rbcA ≤ 0 := by simpa [u, hu] using hlow
          nlinarith [rbcA_pos]
        have hs0 : s = 0 := by
          have hsq0 : s ^ 2 = 0 := by
            have hden : s ^ 2 + 1 ≠ 0 := by positivity
            exact (div_eq_zero_iff.mp hlam0).resolve_right hden
          exact sq_eq_zero_iff.mp hsq0
        have hy01 : y 0 = 0 ∧ y 1 = 0 := (rXY_eq_zero_iff y).mp hu
        have hy23 : y 2 = 0 ∧ y 3 = 0 := (sZW_eq_zero_iff y).mp hs0
        have hy0 : y = 0 := euc4_ext hy01.1 hy01.2 hy23.1 hy23.2
        rw [hy0]
        exact ⟨0, zero_mem_modelRBC, rbcCollapse_zero⟩
      · have hu_pos : 0 < u := lt_of_le_of_ne (rXY_nonneg y) (Ne.symm hu)
        set lam := s ^ 2 / (s ^ 2 + 1)
        set r := rbcA + (u - lam * rbcA)
        have hr_ge : rbcA ≤ r := by dsimp [r]; linarith
        have hr_le : r ≤ rbcA + rbcRho := by dsimp [r]; linarith
        have hr_pos : 0 < r := lt_of_lt_of_le rbcA_pos hr_ge
        let x : Euc 4 := mkEuc4 ((r / u) * y 0) ((r / u) * y 1) (y 2) (y 3)
        have hrx : rXY x = r := by
          unfold rXY
          simp only [x, mkEuc4_apply_0, mkEuc4_apply_1]
          have hy2 : (y 0) ^ 2 + (y 1) ^ 2 = u ^ 2 := (rXY_sq y).symm
          have hsq : (r / u * y 0) ^ 2 + (r / u * y 1) ^ 2 = r ^ 2 := by
            calc
              (r / u * y 0) ^ 2 + (r / u * y 1) ^ 2 = (r / u) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) := by
                ring
              _ = (r / u) ^ 2 * u ^ 2 := by rw [hy2]
              _ = r ^ 2 := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hu)]
          rw [hsq, Real.sqrt_sq hr_pos.le]
        have hsx : sZW x = s := rfl
        have hx_mem : x ∈ ModelRBCTorus := ⟨hrx ▸ hr_ge, hrx ▸ hr_le, hsx ▸ hs_le⟩
        have hphi : rbcPhi r s = u := by
          rw [rbcPhi_of_ge_rbcA hr_ge]
          dsimp [r, lam]
          ring
        have hsc : rbcScale x = u / r := by
          unfold rbcScale
          rw [hrx, hsx, ite_eq_right hr_pos.ne', hphi]
        refine ⟨x, modelRBCTorus_subset_modelRBC hx_mem, ?_⟩
        apply euc4_ext
        · change rbcScale x * ((r / u) * y 0) = y 0
          rw [hsc]
          field_simp [hr_pos.ne', hu_pos.ne']
        · change rbcScale x * ((r / u) * y 1) = y 1
          rw [hsc]
          field_simp [hr_pos.ne', hu_pos.ne']
        · rfl
        · rfl

/-- The collapsed model red blood cell `rbcCollapse '' ModelRBC` is starlike at `0`. -/
theorem isStarlikeAt_zero_rbcCollapse_modelRBC :
    IsStarlikeAt (0 : Euc 4) (rbcCollapse '' ModelRBC) := by
  refine ⟨isCompact_modelRBC.image continuous_rbcCollapse, ?_,
    ⟨0, zero_mem_modelRBC, rbcCollapse_zero⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx_ball : ‖x‖ < 1 := by
      simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using modelRBC_subset_openUnitBall hx
    simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using
      lt_of_le_of_lt (norm_rbcCollapse_le x) hx_ball
  · intro y hy t ⟨ht0, ht1⟩
    rw [zero_add, sub_zero]
    rw [mem_rbcCollapse_modelRBC_iff] at hy ⊢
    rcases hy with rfl | ⟨hs_le, hlow, hhigh⟩
    · left; simp
    · right
      set u := rXY y
      set s := sZW y
      have hs0 : 0 ≤ s := sZW_nonneg y
      have hs_le' : s ≤ 1 / 8 := by simpa [rbcRho] using hs_le
      have hs_sq_le : s ^ 2 ≤ 1 / 64 := by
        calc
          s ^ 2 = s * s := sq s
          _ ≤ (1 / 8) * (1 / 8) := mul_le_mul hs_le' hs_le' hs0 (by norm_num)
          _ = 1 / 64 := by norm_num
      have hts2_le : t * s ^ 2 ≤ 1 / 64 := by
        calc
          t * s ^ 2 ≤ 1 * (1 / 64) := mul_le_mul ht1 hs_sq_le (sq_nonneg s) zero_le_one
          _ = 1 / 64 := one_mul _
      have hts2_nonneg : 0 ≤ 1 - t * s ^ 2 := by linarith
      have hts2_le1 : 1 - t * s ^ 2 ≤ 1 := by
        have hpos : 0 ≤ t * s ^ 2 := mul_nonneg ht0 (sq_nonneg s)
        linarith
      rw [rXY_smul_of_nonneg ht0, sZW_smul_of_nonneg ht0]
      have hden1 : 0 < s ^ 2 + 1 := by positivity
      have hden2 : 0 < (t * s) ^ 2 + 1 := by positivity
      -- Core algebraic identity: `t * (s²/(s²+1)) - (ts)²/((ts)²+1) ≥ 0` and bounded by `(1-t)*ρ/a`.
      have hdiff_nonneg :
          (t * s) ^ 2 / ((t * s) ^ 2 + 1) ≤ t * (s ^ 2 / (s ^ 2 + 1)) := by
        have hcross : (t * s) ^ 2 * (s ^ 2 + 1) ≤ t * s ^ 2 * ((t * s) ^ 2 + 1) := by
          have hid :
              t * s ^ 2 * ((t * s) ^ 2 + 1) - (t * s) ^ 2 * (s ^ 2 + 1) =
                t * s ^ 2 * (1 - t) * (1 - t * s ^ 2) := by ring
          have hfac : 0 ≤ t * s ^ 2 * (1 - t) * (1 - t * s ^ 2) :=
            mul_nonneg (mul_nonneg (mul_nonneg ht0 (sq_nonneg s)) (by linarith)) hts2_nonneg
          linarith
        rw [← mul_div_assoc, div_le_div_iff₀ hden2 hden1]
        exact hcross
      have hdiff_upper :
          t * (s ^ 2 / (s ^ 2 + 1)) * rbcA - ((t * s) ^ 2 / ((t * s) ^ 2 + 1)) * rbcA ≤
            (1 - t) * rbcRho := by
        have hprod_pos : 0 < (s ^ 2 + 1) * ((t * s) ^ 2 + 1) := mul_pos hden1 hden2
        have hlhs_eq :
            t * (s ^ 2 / (s ^ 2 + 1)) * rbcA - ((t * s) ^ 2 / ((t * s) ^ 2 + 1)) * rbcA =
              (rbcA * (t * s ^ 2 * (1 - t) * (1 - t * s ^ 2))) /
                ((s ^ 2 + 1) * ((t * s) ^ 2 + 1)) := by
          field_simp [hden1.ne', hden2.ne']
          ring
        rw [hlhs_eq, div_le_iff₀ hprod_pos]
        have hprod_ge1 : 1 ≤ (s ^ 2 + 1) * ((t * s) ^ 2 + 1) := by
          calc
            (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ (s ^ 2 + 1) * ((t * s) ^ 2 + 1) :=
              mul_le_mul (by linarith [sq_nonneg s]) (by linarith [sq_nonneg (t * s)])
                zero_le_one (by positivity)
        have hsmall : rbcA * (t * s ^ 2 * (1 - t * s ^ 2)) ≤ rbcRho := by
          have h2 : t * s ^ 2 * (1 - t * s ^ 2) ≤ 1 / 64 := by
            calc
              t * s ^ 2 * (1 - t * s ^ 2) ≤ (1 / 64) * 1 :=
                mul_le_mul hts2_le hts2_le1 hts2_nonneg (by norm_num)
              _ = 1 / 64 := mul_one _
          unfold rbcA rbcRho
          linarith
        have hstep1 :
            rbcA * (t * s ^ 2 * (1 - t) * (1 - t * s ^ 2)) ≤ (1 - t) * rbcRho := by
          have : rbcA * (t * s ^ 2 * (1 - t) * (1 - t * s ^ 2)) =
              (1 - t) * (rbcA * (t * s ^ 2 * (1 - t * s ^ 2))) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hsmall (by linarith)
        have hstep2 :
            (1 - t) * rbcRho ≤ (1 - t) * rbcRho * ((s ^ 2 + 1) * ((t * s) ^ 2 + 1)) :=
          le_mul_of_one_le_right (mul_nonneg (by linarith) rbcRho_pos.le) hprod_ge1
        exact le_trans hstep1 hstep2
      refine ⟨?_, ?_, ?_⟩
      · calc
          t * s ≤ 1 * rbcRho := mul_le_mul ht1 hs_le hs0 zero_le_one
          _ = rbcRho := one_mul _
      · have h1 : ((t * s) ^ 2 / ((t * s) ^ 2 + 1)) * rbcA ≤
            t * ((s ^ 2 / (s ^ 2 + 1)) * rbcA) := by
          have := mul_le_mul_of_nonneg_right hdiff_nonneg rbcA_pos.le
          linarith
        exact le_trans h1 (mul_le_mul_of_nonneg_left hlow ht0)
      · have h1 : t * u ≤ t * ((s ^ 2 / (s ^ 2 + 1)) * rbcA + rbcRho) :=
          mul_le_mul_of_nonneg_left hhigh ht0
        linarith

/-! ## Section 4: Recursively Starlike-Equivalence of Red Blood Cells (BKKPR Lemma 9.11 / 26.3) -/

/-- The standard model red blood cell `ModelRBC ⊆ Euc 4` is recursively starlike-equivalent of
filtration length `1`. -/
theorem isRecursivelyStarlikeEquiv_modelRBC : IsRecursivelyStarlikeEquiv 1 ModelRBC := by
  let F : Fin 3 → Set (Euc 4) := ![ModelRBC, ModelRBCDisc, {0}]
  refine ⟨0, F, rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isClosed_modelRBC
    · exact isClosed_modelRBCDisc
    · exact isClosed_singleton
  · intro i
    fin_cases i
    · exact modelRBCDisc_subset_modelRBC
    · exact Set.singleton_subset_iff.mpr zero_mem_modelRBCDisc
  · intro i
    fin_cases i
    · change IsStarlikeEquivAt
        ((singletonDecomp ModelRBCDisc).proj 0)
        ((singletonDecomp ModelRBCDisc).proj '' ModelRBC)
      have hstar : IsStarlikeEquivAt (0 : Euc 4) (rbcCollapse '' ModelRBC) :=
        isStarlikeEquivAt_of_isStarlikeAt isStarlikeAt_zero_rbcCollapse_modelRBC
      have htrans := hstar.of_homeomorph rbcQuotHomeo.symm
      have ho : rbcQuotHomeo.symm 0 = (singletonDecomp ModelRBCDisc).proj 0 := by
        calc
          rbcQuotHomeo.symm 0 = rbcQuotHomeo.symm (rbcCollapse 0) := by rw [rbcCollapse_zero]
          _ = rbcQuotHomeo.symm (rbcQuotHomeo ((singletonDecomp ModelRBCDisc).proj 0)) := by
            rw [rbcQuotHomeo_apply]
          _ = (singletonDecomp ModelRBCDisc).proj 0 := rbcQuotHomeo.symm_apply_apply _
      have himg : rbcQuotHomeo.symm '' (rbcCollapse '' ModelRBC) =
          (singletonDecomp ModelRBCDisc).proj '' ModelRBC := by
        ext q
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          rw [← rbcQuotHomeo_apply x, rbcQuotHomeo.symm_apply_apply]
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          refine ⟨rbcCollapse x, ⟨x, hx, rfl⟩, ?_⟩
          rw [← rbcQuotHomeo_apply x, rbcQuotHomeo.symm_apply_apply]
      rwa [ho, himg] at htrans
    · change IsStarlikeEquivAt
        ((singletonDecomp {0}).proj 0)
        ((singletonDecomp {0}).proj '' ModelRBCDisc)
      have hstar : IsStarlikeEquivAt (0 : Euc 4) ModelRBCDisc :=
        isStarlikeEquivAt_of_isStarlikeAt isStarlikeAt_zero_modelRBCDisc
      let φ : Euc 4 ≃ₜ (singletonDecomp {(0 : Euc 4)}).QuotSpace :=
        quotSpace_singleton_homeomorph 0
      have htrans := hstar.of_homeomorph φ
      have ho : φ 0 = (singletonDecomp {(0 : Euc 4)}).proj 0 :=
        quotSpace_singleton_homeomorph_apply 0 0
      have himg : φ '' ModelRBCDisc = (singletonDecomp {(0 : Euc 4)}).proj '' ModelRBCDisc := by
        ext q
        simp [φ, quotSpace_singleton_homeomorph_apply]
      rwa [ho, himg] at htrans

/-- A subset `E` of a topological space `X` is a *red blood cell* if it admits a closed
neighborhood `N` with `E ⊆ interior N` and a topological embedding `f : N → Euc 4` mapping
`interior N` onto an open subset of `Euc 4` and sending `E` onto the standard model `ModelRBC`. -/
def IsRedBloodCell {X : Type*} [TopologicalSpace X] (E : Set X) : Prop :=
  ∃ (N : Set X) (f : N → Euc 4),
    IsClosed N ∧
    E ⊆ interior N ∧
    Topology.IsEmbedding f ∧
    IsOpen (f '' ((↑) ⁻¹' interior N)) ∧
    f '' ((↑) ⁻¹' E) = ModelRBC

lemma IsRedBloodCell.isCompact {X : Type*} [TopologicalSpace X] {E : Set X}
    (hE : IsRedBloodCell E) : IsCompact E := by
  rcases hE with ⟨N, f, _, hE_int, hf_emb, _, hf_E⟩
  have hpre_compact : IsCompact (((↑) : N → X) ⁻¹' E) :=
    hf_emb.isCompact_iff.mpr (hf_E ▸ isCompact_modelRBC)
  have heq : ((↑) : N → X) '' (((↑) : N → X) ⁻¹' E) = E := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx; exact ⟨⟨x, interior_subset (hE_int hx)⟩, hx, rfl⟩
  rw [← heq]
  exact hpre_compact.image continuous_subtype_val

lemma IsRedBloodCell.isClosed {X : Type*} [TopologicalSpace X] {E : Set X}
    (hE : IsRedBloodCell E) : IsClosed E := by
  rcases hE with ⟨N, f, hN_closed, hE_int, hf_emb, _, hf_E⟩
  have heq : E = ((↑) : N → X) '' (f ⁻¹' ModelRBC) := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨x, interior_subset (hE_int hx)⟩, ?_, rfl⟩
      rw [← hf_E]
      exact ⟨⟨x, interior_subset (hE_int hx)⟩, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      change f z ∈ ModelRBC at hz
      rw [← hf_E] at hz
      rcases hz with ⟨w, hwE, hwf⟩
      have hEq : w = z := hf_emb.injective hwf
      exact hEq ▸ hwE
  rw [heq]
  exact hN_closed.isClosedMap_subtype_val _ (isClosed_modelRBC.preimage hf_emb.continuous)

lemma IsRedBloodCell.nonempty {X : Type*} [TopologicalSpace X] {E : Set X}
    (hE : IsRedBloodCell E) : E.Nonempty := by
  rcases hE with ⟨N, f, _, _, _, _, hf_E⟩
  have h0 : (0 : Euc 4) ∈ f '' ((↑) ⁻¹' E) := hf_E ▸ zero_mem_modelRBC
  rcases h0 with ⟨z, hzE, _⟩
  exact ⟨z.1, hzE⟩

lemma isRedBloodCell_modelRBC : IsRedBloodCell ModelRBC := by
  let U : Set (Euc 4) := Set.univ
  refine ⟨U, Subtype.val, isClosed_univ, by simp [U], Topology.IsEmbedding.subtypeVal, ?_, ?_⟩
  · have heq : ((↑) : U → Euc 4) '' ((↑) ⁻¹' interior U) = Set.univ := by
      ext x
      simp [U]
    rw [heq]
    exact isOpen_univ
  · ext x
    simp [U]

lemma isRedBloodCell_modelRBC_closedUnitBall :
    IsRedBloodCell (((↑) : ClosedUnitBall 4 → Euc 4) ⁻¹' ModelRBC) := by
  let N : Set (ClosedUnitBall 4) :=
    ((↑) : ClosedUnitBall 4 → Euc 4) ⁻¹' Metric.closedBall (0 : Euc 4) (3 / 4)
  have hN_closed : IsClosed N := Metric.isClosed_closedBall.preimage continuous_subtype_val
  let V : Set (ClosedUnitBall 4) :=
    ((↑) : ClosedUnitBall 4 → Euc 4) ⁻¹' Metric.ball (0 : Euc 4) (3 / 4)
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage continuous_subtype_val
  have hV_sub_N : V ⊆ N := Set.preimage_mono Metric.ball_subset_closedBall
  have hE_int : ((↑) : ClosedUnitBall 4 → Euc 4) ⁻¹' ModelRBC ⊆ interior N :=
    (Set.preimage_mono (modelRBC_subset_ball_half.trans
      (Metric.ball_subset_ball (by norm_num)))).trans (interior_maximal hV_sub_N hV_open)
  let f : N → Euc 4 := fun x => x.1.1
  have hf_emb : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  refine ⟨N, f, hN_closed, hE_int, hf_emb, ?_, ?_⟩
  · obtain ⟨G, hG_open, hG_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := N))
    have heq : f '' (((↑) : N → ClosedUnitBall 4) ⁻¹' interior N) = G ∩ OpenUnitBall 4 := by
      ext y
      constructor
      · rintro ⟨x, hx_int, rfl⟩
        have hxG : x.1.1 ∈ G := by
          change x.1 ∈ ((↑) : ClosedUnitBall 4 → Euc 4) ⁻¹' G
          rwa [hG_eq]
        have hx_ball : x.1.1 ∈ OpenUnitBall 4 := by
          have hx34 : ‖x.1.1‖ ≤ 3 / 4 := by
            have h := x.2
            change x.1.1 ∈ Metric.closedBall (0 : Euc 4) (3 / 4) at h
            rwa [Metric.mem_closedBall, dist_zero_right] at h
          rw [OpenUnitBall, Metric.mem_ball, dist_zero_right]
          linarith
        exact ⟨hxG, hx_ball⟩
      · rintro ⟨hyG, hy_ball⟩
        let yB : ClosedUnitBall 4 := ⟨y, Metric.ball_subset_closedBall hy_ball⟩
        have hy_int : yB ∈ interior N := by
          rw [← hG_eq]
          exact hyG
        exact ⟨⟨yB, interior_subset hy_int⟩, hy_int, rfl⟩
    rw [heq]
    exact hG_open.inter Metric.isOpen_ball
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      have hy_half : y ∈ Metric.ball (0 : Euc 4) (1 / 2) := modelRBC_subset_ball_half hy
      have hy_ball : y ∈ ClosedUnitBall 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hy_half)
      have hy_34 : y ∈ Metric.closedBall (0 : Euc 4) (3 / 4) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hy_half)
      exact ⟨⟨⟨y, hy_ball⟩, hy_34⟩, hy, rfl⟩

lemma IsRedBloodCell.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) {E : Set X} (hE : IsRedBloodCell E) :
    IsRedBloodCell (g '' E) := by
  rcases hE with ⟨N, f, hN_closed, hE_int, hf_emb, hf_open, hf_E⟩
  let N' : Set Y := g '' N
  have hN'_closed : IsClosed N' := g.isClosed_image.mpr hN_closed
  have hint_eq : interior N' = g '' interior N := (g.image_interior N).symm
  have hE'_int : g '' E ⊆ interior N' := by
    rw [hint_eq]
    exact Set.image_mono hE_int
  let e : N ≃ₜ N' :=
    { toFun := fun x => ⟨g x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨g.symm y.1, by
        rcases y.2 with ⟨x, hxN, hx⟩
        simpa [← hx] using hxN⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (g.apply_symm_apply y.1)
      continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (g.symm.continuous.comp continuous_subtype_val).subtype_mk fun y => by
        rcases y.2 with ⟨x, hxN, hx⟩
        simpa [← hx] using hxN }
  let f' : N' → Euc 4 := f ∘ e.symm
  have hf'_img : ∀ S : Set X, S ⊆ N → f' '' ((↑) ⁻¹' (g '' S)) = f '' ((↑) ⁻¹' S) := by
    intro S hSN
    ext z
    constructor
    · rintro ⟨y, ⟨x, hxS, hxy⟩, rfl⟩
      have heq : e.symm y = ⟨x, hSN hxS⟩ := Subtype.ext (by
        change g.symm y.1 = x
        rw [← hxy, g.symm_apply_apply])
      exact ⟨⟨x, hSN hxS⟩, hxS, by simp [f', heq]⟩
    · rintro ⟨x, hxS, rfl⟩
      exact ⟨e x, ⟨x.1, hxS, rfl⟩, by simp [f']⟩
  refine ⟨N', f', hN'_closed, hE'_int, hf_emb.comp e.symm.isEmbedding, ?_, ?_⟩
  · rw [hint_eq, hf'_img (interior N) interior_subset]
    exact hf_open
  · rw [hf'_img E (hE_int.trans interior_subset)]
    exact hf_E

/-- Helper: an open subset `S` of a subspace `N ⊆ X` whose ambient image lies inside `interior N`
has open ambient image in `X`. -/
private lemma isOpen_subtype_val_image_of_subset_interior {X : Type*} [TopologicalSpace X]
    {N : Set X} {S : Set N} (hS : IsOpen S)
    (hsub : ((↑) : N → X) '' S ⊆ interior N) :
    IsOpen (((↑) : N → X) '' S) := by
  obtain ⟨G, hG_open, rfl⟩ := isOpen_induced_iff.mp hS
  have heq : ((↑) : N → X) '' (((↑) : N → X) ⁻¹' G) = G ∩ interior N := by
    ext x
    constructor
    · rintro ⟨z, hzG, rfl⟩
      exact ⟨hzG, hsub ⟨z, hzG, rfl⟩⟩
    · rintro ⟨hxG, hxint⟩
      exact ⟨⟨x, interior_subset hxint⟩, hxG, rfl⟩
  rw [heq]
  exact hG_open.inter isOpen_interior

/-- **BKKPR Lemma 9.11 / Lemma 26.3** (chart form): any set `E ⊆ X` mapped to `ModelRBC` by a
closed-neighborhood Euclidean chart `f : N → Euc 4` is recursively starlike-equivalent of
filtration length `1`. -/
theorem isRecursivelyStarlikeEquiv_of_rbc_chart
    {X : Type*} [TopologicalSpace X]
    {E N : Set X} {f : N → Euc 4}
    (hN_closed : IsClosed N)
    (hE_int : E ⊆ interior N)
    (hf_emb : Topology.IsEmbedding f)
    (hf_open : IsOpen (f '' ((↑) ⁻¹' interior N)))
    (hf_E : f '' ((↑) ⁻¹' E) = ModelRBC) :
    IsRecursivelyStarlikeEquiv 1 E := by
  have hE_sub_N : E ⊆ N := hE_int.trans interior_subset
  -- Ambient sets corresponding to `ModelRBCDisc` and `{0}`.
  let D : Set X := ((↑) : N → X) '' (f ⁻¹' ModelRBCDisc)
  have h0_mem : (0 : Euc 4) ∈ f '' ((↑) ⁻¹' E) := hf_E ▸ zero_mem_modelRBC
  obtain ⟨eN, heN_E, heN_f⟩ := h0_mem
  let e : X := eN.1
  have hD_sub_E : D ⊆ E := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : f z ∈ f '' ((↑) ⁻¹' E) := hf_E ▸ modelRBCDisc_subset_modelRBC hz
    rcases hz' with ⟨w, hwE, hwf⟩
    exact (hf_emb.injective hwf) ▸ hwE
  have he_mem_D : e ∈ D :=
    ⟨eN, by change f eN ∈ ModelRBCDisc; rw [heN_f]; exact zero_mem_modelRBCDisc, rfl⟩
  have hE_closed : IsClosed E :=
    IsRedBloodCell.isClosed ⟨N, f, hN_closed, hE_int, hf_emb, hf_open, hf_E⟩
  have hD_closed : IsClosed D :=
    hN_closed.isClosedMap_subtype_val _ (isClosed_modelRBCDisc.preimage hf_emb.continuous)
  have he_closed : IsClosed ({e} : Set X) := by
    have heq : ({e} : Set X) = ((↑) : N → X) '' (f ⁻¹' {0}) := by
      ext x
      constructor
      · rintro rfl
        exact ⟨eN, heN_f, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        have hEq : z = eN := hf_emb.injective (hz.trans heN_f.symm)
        exact congrArg Subtype.val hEq
    rw [heq]
    exact hN_closed.isClosedMap_subtype_val _ (isClosed_singleton.preimage hf_emb.continuous)
  -- Helper: pulling back subsets of `U_euc = f '' ((↑) ⁻¹' interior N)` into `interior N`.
  let U_euc : Set (Euc 4) := f '' ((↑) ⁻¹' interior N)
  have hRBC_sub_U : ModelRBC ⊆ U_euc := by
    rw [← hf_E]
    exact Set.image_mono (Set.preimage_mono hE_int)
  have hpull_sub_int : ∀ S : Set (Euc 4), S ⊆ U_euc →
      ((↑) : N → X) '' (f ⁻¹' S) ⊆ interior N := by
    rintro S hSU _ ⟨z, hzS, rfl⟩
    rcases hSU hzS with ⟨w, hw_int, hwf⟩
    exact (hf_emb.injective hwf) ▸ hw_int
  have hpull_img : ∀ S : Set (Euc 4), S ⊆ U_euc →
      f '' (((↑) : N → X) ⁻¹' (((↑) : N → X) '' (f ⁻¹' S))) = S := by
    intro S hSU
    ext y
    constructor
    · rintro ⟨z, ⟨w, hwS, hwz⟩, rfl⟩
      have hEq : w = z := Subtype.ext hwz
      exact hEq ▸ hwS
    · intro hyS
      rcases hSU hyS with ⟨z, _, rfl⟩
      exact ⟨z, ⟨z, hyS, rfl⟩, rfl⟩
  -- Step 1 (`i = 1`): `IsStarlikeEquivAt e D` via a starlike ball neighborhood of `ModelRBCDisc`.
  have hstar_D : IsStarlikeEquivAt e D := by
    let W_d : Set (Euc 4) := U_euc ∩ OpenUnitBall 4
    have hW_d_open : IsOpen W_d := hf_open.inter Metric.isOpen_ball
    have hDisc_sub_W : ModelRBCDisc ⊆ W_d :=
      Set.subset_inter (modelRBCDisc_subset_modelRBC.trans hRBC_sub_U) modelRBCDisc_subset_openUnitBall
    obtain ⟨r, hr_cont, _, _, hDisc_intB, hB_sub_W⟩ :=
      exists_starlikeBall_between isStarlikeAt_zero_modelRBCDisc hW_d_open hDisc_sub_W
    let B : Set (Euc 4) := starlikeBall 0 r
    have hB_closed : IsClosed B := isClosed_starlikeBall hr_cont
    have hB_sub_U : B ⊆ U_euc := hB_sub_W.trans Set.inter_subset_left
    have hB_sub_ball : B ⊆ OpenUnitBall 4 := hB_sub_W.trans Set.inter_subset_right
    let N' : Set X := ((↑) : N → X) '' (f ⁻¹' B)
    have hN'_sub_int : N' ⊆ interior N := hpull_sub_int B hB_sub_U
    have hN'_closed : IsClosed N' :=
      hN_closed.isClosedMap_subtype_val _ (hB_closed.preimage hf_emb.continuous)
    let V' : Set X := ((↑) : N → X) '' (f ⁻¹' interior B)
    have hV'_open : IsOpen V' :=
      isOpen_subtype_val_image_of_subset_interior
        (isOpen_interior.preimage hf_emb.continuous)
        (hpull_sub_int (interior B) (interior_subset.trans hB_sub_U))
    have hV'_sub_N' : V' ⊆ N' := Set.image_mono (Set.preimage_mono interior_subset)
    have hD_sub_intN' : D ⊆ interior N' :=
      (Set.image_mono (Set.preimage_mono hDisc_intB)).trans (interior_maximal hV'_sub_N' hV'_open)
    let ι : N' → N := fun x => ⟨x.1, interior_subset (hN'_sub_int x.2)⟩
    have hι_emb : Topology.IsEmbedding ι :=
      Topology.IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
        Topology.IsEmbedding.subtypeVal
    let f' : N' → Euc 4 := f ∘ ι
    have hf'_img : ∀ S : Set X, S ⊆ N' → f' '' ((↑) ⁻¹' S) = f '' ((↑) ⁻¹' S) := by
      intro S hSN'
      ext y
      constructor
      · rintro ⟨x, hxS, rfl⟩; exact ⟨ι x, hxS, rfl⟩
      · rintro ⟨x, hxS, rfl⟩; exact ⟨⟨x.1, hSN' hxS⟩, hxS, rfl⟩
    refine ⟨he_mem_D, 4, N', f', hD_sub_intN', hN'_closed, hf_emb.comp hι_emb, ?_, ?_, ?_⟩
    · rw [hf'_img (interior N') interior_subset]
      exact isOpen_image_of_subset_interior hf_emb hf_open isOpen_interior
        (interior_subset.trans hN'_sub_int)
    · rintro _ ⟨x, rfl⟩
      rcases x.2 with ⟨z, hzB, hzx⟩
      have hEq : z = ι x := Subtype.ext hzx
      exact hB_sub_ball (by change f (ι x) ∈ B; rw [← hEq]; exact hzB)
    · have hD_img : f' '' ((↑) ⁻¹' D) = ModelRBCDisc := by
        rw [hf'_img D (hD_sub_intN'.trans interior_subset)]
        exact hpull_img ModelRBCDisc (modelRBCDisc_subset_modelRBC.trans hRBC_sub_U)
      have he_eq : f' ⟨e, interior_subset (hD_sub_intN' he_mem_D)⟩ = 0 := by
        have hEq : ι ⟨e, interior_subset (hD_sub_intN' he_mem_D)⟩ = eN := Subtype.ext rfl
        change f (ι ⟨e, _⟩) = 0
        rw [hEq, heN_f]
      rw [hD_img, he_eq]
      exact isStarlikeAt_zero_modelRBCDisc
  -- Step 2 (`i = 0`): `IsStarlikeEquivAt (π e) (π '' E)` in `Q := (singletonDecomp D).QuotSpace`.
  let D_dec : Decomposition X := singletonDecomp D
  let Q := D_dec.QuotSpace
  let π : X → Q := D_dec.proj
  have hstar_E_quot : IsStarlikeEquivAt (π e) (π '' E) := by
    have hU_sat : rbcCollapse ⁻¹' (rbcCollapse '' U_euc) = U_euc := by
      ext z
      constructor
      · rintro ⟨u, huU, huz⟩
        rcases (rbcCollapse_eq_iff u z).mp huz with rfl | ⟨_, hzDisc⟩
        · exact huU
        · exact hRBC_sub_U (modelRBCDisc_subset_modelRBC hzDisc)
      · intro hzU
        exact ⟨z, hzU, rfl⟩
    have hU_col_open : IsOpen (rbcCollapse '' U_euc) := by
      rw [isOpen_iff_preimage_of_isQuotientMap isQuotientMap_rbcCollapse, hU_sat]
      exact hf_open
    let W_q : Set (Euc 4) := (rbcCollapse '' U_euc) ∩ OpenUnitBall 4
    have hW_q_open : IsOpen W_q := hU_col_open.inter Metric.isOpen_ball
    have hRBC_col_sub_W : rbcCollapse '' ModelRBC ⊆ W_q :=
      Set.subset_inter (Set.image_mono hRBC_sub_U) isStarlikeAt_zero_rbcCollapse_modelRBC.2.1
    obtain ⟨r, hr_cont, _, _, hRBC_intBq, hBq_sub_W⟩ :=
      exists_starlikeBall_between isStarlikeAt_zero_rbcCollapse_modelRBC hW_q_open hRBC_col_sub_W
    let B_q : Set (Euc 4) := starlikeBall 0 r
    have hBq_closed : IsClosed B_q := isClosed_starlikeBall hr_cont
    have hBq_sub_Ucol : B_q ⊆ rbcCollapse '' U_euc := hBq_sub_W.trans Set.inter_subset_left
    have hBq_sub_ball : B_q ⊆ OpenUnitBall 4 := hBq_sub_W.trans Set.inter_subset_right
    let B_pre : Set (Euc 4) := rbcCollapse ⁻¹' B_q
    have hBpre_closed : IsClosed B_pre := hBq_closed.preimage continuous_rbcCollapse
    have hBpre_compact : IsCompact B_pre := by
      refine (isCompact_closedBall (0 : Euc 4) (1 + rbcA)).of_isClosed_subset hBpre_closed ?_
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have hcz : ‖rbcCollapse z‖ < 1 := by
        simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using hBq_sub_ball hz
      linarith [norm_le_norm_rbcCollapse_add z]
    have hBpre_sub_U : B_pre ⊆ U_euc := fun z hz => hU_sat ▸ hBq_sub_Ucol hz
    let N_pre : Set X := ((↑) : N → X) '' (f ⁻¹' B_pre)
    have hNpre_sub_int : N_pre ⊆ interior N := hpull_sub_int B_pre hBpre_sub_U
    have hNpre_sub_N : N_pre ⊆ N := hNpre_sub_int.trans interior_subset
    have hNpre_closed : IsClosed N_pre :=
      hN_closed.isClosedMap_subtype_val _ (hBpre_closed.preimage hf_emb.continuous)
    have hNpre_compact : IsCompact N_pre := by
      have hpre_img : f '' (f ⁻¹' B_pre) = B_pre := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hy
          rcases hBpre_sub_U hy with ⟨z, _, rfl⟩
          exact ⟨z, hy, rfl⟩
      have hfpre_compact : IsCompact (f ⁻¹' B_pre) :=
        hf_emb.isCompact_iff.mpr (by rw [hpre_img]; exact hBpre_compact)
      exact hfpre_compact.image continuous_subtype_val
    have hE_sub_Bpre_img : E ⊆ N_pre := by
      intro x hxE
      refine ⟨⟨x, hE_sub_N hxE⟩, ?_, rfl⟩
      have hfx : f ⟨x, hE_sub_N hxE⟩ ∈ ModelRBC := by
        rw [← hf_E]
        exact ⟨⟨x, hE_sub_N hxE⟩, hxE, rfl⟩
      exact show rbcCollapse (f ⟨x, hE_sub_N hxE⟩) ∈ B_q from
        interior_subset (hRBC_intBq ⟨f ⟨x, hE_sub_N hxE⟩, hfx, rfl⟩)
    have hD_sub_Npre : D ⊆ N_pre := hD_sub_E.trans hE_sub_Bpre_img
    -- Open neighborhood `V_pre` of `E` inside `N_pre`, saturated with respect to `D`.
    let V_pre : Set X := ((↑) : N → X) '' (f ⁻¹' (rbcCollapse ⁻¹' interior B_q))
    have hVpre_open : IsOpen V_pre :=
      isOpen_subtype_val_image_of_subset_interior
        ((isOpen_interior.preimage continuous_rbcCollapse).preimage hf_emb.continuous)
        (hpull_sub_int _ ((Set.preimage_mono interior_subset).trans hBpre_sub_U))
    have hVpre_sub_Npre : V_pre ⊆ N_pre :=
      Set.image_mono (Set.preimage_mono (Set.preimage_mono interior_subset))
    have hE_sub_Vpre : E ⊆ V_pre := by
      intro x hxE
      refine ⟨⟨x, hE_sub_N hxE⟩, ?_, rfl⟩
      have hfx : f ⟨x, hE_sub_N hxE⟩ ∈ ModelRBC := by
        rw [← hf_E]
        exact ⟨⟨x, hE_sub_N hxE⟩, hxE, rfl⟩
      exact hRBC_intBq ⟨f ⟨x, hE_sub_N hxE⟩, hfx, rfl⟩
    have hD_sub_Vpre : D ⊆ V_pre := hD_sub_E.trans hE_sub_Vpre
    -- Push `N_pre` and `V_pre` into `Q`.
    let N_q : Set Q := π '' N_pre
    have hNq_pre : π ⁻¹' N_q = N_pre := by
      ext x
      constructor
      · rintro ⟨w, hw, hwx⟩
        rcases (singletonDecomp_rel_iff D).mp (D_dec.proj_eq_iff.mp hwx) with rfl | ⟨_, hxD⟩
        · exact hw
        · exact hD_sub_Npre hxD
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hNq_closed : IsClosed N_q := by
      rw [D_dec.isClosed_iff_preimage, hNq_pre]
      exact hNpre_closed
    have hNq_compact : IsCompact N_q := hNpre_compact.image D_dec.proj_continuous
    have : CompactSpace N_q := isCompact_iff_compactSpace.mp hNq_compact
    let V_q : Set Q := π '' V_pre
    have hVq_pre : π ⁻¹' V_q = V_pre := by
      ext x
      constructor
      · rintro ⟨w, hw, hwx⟩
        rcases (singletonDecomp_rel_iff D).mp (D_dec.proj_eq_iff.mp hwx) with rfl | ⟨_, hxD⟩
        · exact hw
        · exact hD_sub_Vpre hxD
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hVq_open : IsOpen V_q := by
      rw [D_dec.isOpen_iff_preimage, hVq_pre]
      exact hVpre_open
    have hE_q_int : π '' E ⊆ interior N_q :=
      (Set.image_mono hE_sub_Vpre).trans
        (interior_maximal (Set.image_mono hVpre_sub_Npre) hVq_open)
    -- Restricted quotient map `π_N : N_pre → N_q`.
    let π_N : N_pre → N_q := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
    have hπN_surj : Function.Surjective π_N := by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hπN_quot : Topology.IsQuotientMap π_N := by
      rw [Topology.isQuotientMap_iff_isClosed]
      refine ⟨hπN_surj, fun S => ?_⟩
      have h1 : IsClosed S ↔ IsClosed (((↑) : N_q → Q) '' S) :=
        ⟨fun hS => hNq_closed.isClosedMap_subtype_val S hS, fun hS => by
          have heq : S = ((↑) : N_q → Q) ⁻¹' (((↑) : N_q → Q) '' S) :=
            (Set.preimage_image_eq S Subtype.val_injective).symm
          rw [heq]
          exact hS.preimage continuous_subtype_val⟩
      have h2 : IsClosed (((↑) : N_q → Q) '' S) ↔
          IsClosed (π ⁻¹' (((↑) : N_q → Q) '' S)) :=
        D_dec.isClosed_iff_preimage _
      have hset : π ⁻¹' (((↑) : N_q → Q) '' S) = ((↑) : N_pre → X) '' (π_N ⁻¹' S) := by
        ext x
        constructor
        · rintro ⟨y, hyS, hyx⟩
          have hx_Npre : x ∈ N_pre := by
            rw [← hNq_pre]
            show π x ∈ N_q
            rw [← hyx]
            exact y.2
          refine ⟨⟨x, hx_Npre⟩, ?_, rfl⟩
          change π_N ⟨x, hx_Npre⟩ ∈ S
          have hEq : π_N ⟨x, hx_Npre⟩ = y := Subtype.ext hyx.symm
          rwa [hEq]
        · rintro ⟨x', hx', rfl⟩
          exact ⟨π_N x', hx', rfl⟩
      have h3 : IsClosed (((↑) : N_pre → X) '' (π_N ⁻¹' S)) ↔ IsClosed (π_N ⁻¹' S) :=
        ⟨fun h => by
          have heq : π_N ⁻¹' S = ((↑) : N_pre → X) ⁻¹' (((↑) : N_pre → X) '' (π_N ⁻¹' S)) :=
            (Set.preimage_image_eq _ Subtype.val_injective).symm
          rw [heq]
          exact h.preimage continuous_subtype_val,
         fun h => hNpre_closed.isClosedMap_subtype_val _ h⟩
      rw [h1, h2, hset, h3]
    -- Well-defined descended map `g : N_q → Euc 4`.
    let g : N_q → Euc 4 := fun y =>
      rbcCollapse (f ⟨Classical.choose y.2, hNpre_sub_N (Classical.choose_spec y.2).1⟩)
    have hf_disc_of_mem_D : ∀ z : N, z.1 ∈ D → f z ∈ ModelRBCDisc := by
      rintro z ⟨w, hwDisc, hwz⟩
      have hEq : w = z := Subtype.ext hwz
      exact hEq ▸ hwDisc
    have hg_apply : ∀ x : N_pre, g (π_N x) = rbcCollapse (f ⟨x.1, hNpre_sub_N x.2⟩) := by
      intro x
      dsimp [g]
      set z := Classical.choose (π_N x).2
      have hz_spec := Classical.choose_spec (π_N x).2
      have hrel := D_dec.proj_eq_iff.mp hz_spec.2
      rcases (singletonDecomp_rel_iff D).mp hrel with hEq | ⟨hzD, hxD⟩
      · congr 2
        exact Subtype.ext hEq
      · rw [rbcCollapse_eq_zero_of_mem_disc (hf_disc_of_mem_D ⟨z, hNpre_sub_N hz_spec.1⟩ hzD),
            rbcCollapse_eq_zero_of_mem_disc (hf_disc_of_mem_D ⟨x.1, hNpre_sub_N x.2⟩ hxD)]
    have hg_cont : Continuous g := by
      rw [hπN_quot.continuous_iff]
      have heq : g ∘ π_N = fun x : N_pre => rbcCollapse (f ⟨x.1, hNpre_sub_N x.2⟩) :=
        funext hg_apply
      rw [heq]
      exact continuous_rbcCollapse.comp
        (hf_emb.continuous.comp (continuous_subtype_val.subtype_mk _))
    have hg_inj : Function.Injective g := by
      intro y₁ y₂ hy
      obtain ⟨x₁, rfl⟩ := hπN_surj y₁
      obtain ⟨x₂, rfl⟩ := hπN_surj y₂
      rw [hg_apply x₁, hg_apply x₂, rbcCollapse_eq_iff] at hy
      apply Subtype.ext
      change π x₁.1 = π x₂.1
      rw [D_dec.proj_eq_iff, singletonDecomp_rel_iff]
      rcases hy with hfeq | ⟨h1, h2⟩
      · left
        exact congrArg (Subtype.val : N → X) (hf_emb.injective hfeq)
      · right
        exact ⟨⟨⟨x₁.1, hNpre_sub_N x₁.2⟩, h1, rfl⟩, ⟨⟨x₂.1, hNpre_sub_N x₂.2⟩, h2, rfl⟩⟩
    have hg_emb : Topology.IsEmbedding g := (hg_cont.isClosedEmbedding hg_inj).isEmbedding
    -- Assemble `IsStarlikeEquivAt (π e) (π '' E)`.
    refine ⟨⟨e, heN_E, rfl⟩, 4, N_q, g, hE_q_int, hNq_closed, hg_emb, ?_, ?_, ?_⟩
    · -- `g '' ((↑) ⁻¹' interior N_q)` is open in `Euc 4`.
      let O_X : Set X := π ⁻¹' interior N_q
      have hOX_open : IsOpen O_X := isOpen_interior.preimage D_dec.proj_continuous
      have hOX_sub_Npre : O_X ⊆ N_pre := fun x hx =>
        hNq_pre ▸ (interior_subset (s := N_q) hx)
      let O_euc : Set (Euc 4) := f '' (((↑) : N → X) ⁻¹' O_X)
      have hOeuc_open : IsOpen O_euc :=
        isOpen_image_of_subset_interior hf_emb hf_open hOX_open (hOX_sub_Npre.trans hNpre_sub_int)
      have hOeuc_sat : rbcCollapse ⁻¹' (rbcCollapse '' O_euc) = O_euc := by
        ext z'
        constructor
        · rintro ⟨_, ⟨w, hwOX, rfl⟩, hcol⟩
          rcases (rbcCollapse_eq_iff (f w) z').mp hcol with rfl | ⟨hwDisc, hz'Disc⟩
          · exact ⟨w, hwOX, rfl⟩
          · have hwD : w.1 ∈ D := ⟨w, hwDisc, rfl⟩
            have hz'E : z' ∈ f '' ((↑) ⁻¹' E) := hf_E ▸ modelRBCDisc_subset_modelRBC hz'Disc
            rcases hz'E with ⟨w', _, hfw'⟩
            have hw'D : w'.1 ∈ D :=
              ⟨w', by change f w' ∈ ModelRBCDisc; rw [hfw']; exact hz'Disc, rfl⟩
            have hπ_eq : π w'.1 = π w.1 :=
              D_dec.proj_eq_iff.mpr ((singletonDecomp_rel_iff D).mpr (Or.inr ⟨hw'D, hwD⟩))
            have hw'OX : w'.1 ∈ O_X := by
              change π w'.1 ∈ interior N_q
              rw [hπ_eq]
              exact hwOX
            exact ⟨w', hw'OX, hfw'⟩
        · intro hz'
          exact ⟨z', hz', rfl⟩
      have hcol_open : IsOpen (rbcCollapse '' O_euc) := by
        rw [isOpen_iff_preimage_of_isQuotientMap isQuotientMap_rbcCollapse, hOeuc_sat]
        exact hOeuc_open
      have heq : g '' (((↑) : N_q → Q) ⁻¹' interior N_q) = rbcCollapse '' O_euc := by
        ext z
        constructor
        · rintro ⟨y, hy_int, rfl⟩
          obtain ⟨x, rfl⟩ := hπN_surj y
          rw [hg_apply x]
          exact ⟨f ⟨x.1, hNpre_sub_N x.2⟩, ⟨⟨x.1, hNpre_sub_N x.2⟩, hy_int, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, hwOX, rfl⟩, rfl⟩
          let x : N_pre := ⟨w.1, hOX_sub_Npre hwOX⟩
          refine ⟨π_N x, hwOX, ?_⟩
          exact hg_apply x
      rw [heq]
      exact hcol_open
    · -- `Set.range g ⊆ OpenUnitBall 4`.
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hπN_surj y
      rw [hg_apply x]
      rcases x.2 with ⟨w, hwBpre, hwx⟩
      have hEq : w = ⟨x.1, hNpre_sub_N x.2⟩ := Subtype.ext hwx
      exact hBq_sub_ball (hEq ▸ hwBpre)
    · -- `IsStarlikeAt (g ⟨π e, _⟩) (g '' ((↑) ⁻¹' (π '' E)))`.
      have he_eq : g ⟨π e, interior_subset (hE_q_int ⟨e, heN_E, rfl⟩)⟩ = 0 := by
        have hEq : (⟨π e, interior_subset (hE_q_int ⟨e, heN_E, rfl⟩)⟩ : N_q) =
            π_N ⟨e, hE_sub_Bpre_img heN_E⟩ := rfl
        rw [hEq, hg_apply ⟨e, hE_sub_Bpre_img heN_E⟩]
        have heN_eq : (⟨e, hNpre_sub_N (hE_sub_Bpre_img heN_E)⟩ : N) = eN := Subtype.ext rfl
        rw [heN_eq, heN_f, rbcCollapse_zero]
      have hE_img : g '' (((↑) : N_q → Q) ⁻¹' (π '' E)) = rbcCollapse '' ModelRBC := by
        ext z
        constructor
        · rintro ⟨y, ⟨x₀, hx₀E, hxy⟩, rfl⟩
          have hEq : y = π_N ⟨x₀, hE_sub_Bpre_img hx₀E⟩ := Subtype.ext hxy.symm
          rw [hEq, hg_apply ⟨x₀, hE_sub_Bpre_img hx₀E⟩]
          refine ⟨f ⟨x₀, hNpre_sub_N (hE_sub_Bpre_img hx₀E)⟩, ?_, rfl⟩
          rw [← hf_E]
          exact ⟨⟨x₀, hNpre_sub_N (hE_sub_Bpre_img hx₀E)⟩, hx₀E, rfl⟩
        · rintro ⟨w, hwRBC, rfl⟩
          rw [← hf_E] at hwRBC
          rcases hwRBC with ⟨xN, hxNE, rfl⟩
          let x : N_pre := ⟨xN.1, hE_sub_Bpre_img hxNE⟩
          refine ⟨π_N x, ⟨xN.1, hxNE, rfl⟩, ?_⟩
          exact hg_apply x
      rw [he_eq, hE_img]
      exact isStarlikeAt_zero_rbcCollapse_modelRBC
  -- Assemble the length-1 filtration `F = ![E, D, {e}]`.
  let F : Fin 3 → Set X := ![E, D, {e}]
  refine ⟨e, F, rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hE_closed
    · exact hD_closed
    · exact he_closed
  · intro i
    fin_cases i
    · exact hD_sub_E
    · exact Set.singleton_subset_iff.mpr he_mem_D
  · intro i
    fin_cases i
    · exact hstar_E_quot
    · change IsStarlikeEquivAt
        ((singletonDecomp {e}).proj e)
        ((singletonDecomp {e}).proj '' D)
      let φ : X ≃ₜ (singletonDecomp {e}).QuotSpace := quotSpace_singleton_homeomorph e
      have htrans := hstar_D.of_homeomorph φ
      have ho : φ e = (singletonDecomp {e}).proj e :=
        quotSpace_singleton_homeomorph_apply e e
      have himg : φ '' D = (singletonDecomp {e}).proj '' D := by
        ext q
        simp [φ, quotSpace_singleton_homeomorph_apply]
      rwa [ho, himg] at htrans

/-- **BKKPR Lemma 9.11 / Lemma 26.3**: Every red blood cell `E ⊆ X` is recursively
starlike-equivalent of filtration length `1`. -/
theorem isRecursivelyStarlikeEquiv_of_isRedBloodCell
    {X : Type*} [TopologicalSpace X] {E : Set X} (hE : IsRedBloodCell E) :
    IsRecursivelyStarlikeEquiv 1 E := by
  rcases hE with ⟨N, f, hN_closed, hE_int, hf_emb, hf_open, hf_E⟩
  exact isRecursivelyStarlikeEquiv_of_rbc_chart hN_closed hE_int hf_emb hf_open hf_E

/-- The model red blood cell regarded as a subset of `ClosedUnitBall 4` is recursively
starlike-equivalent of filtration length `1`. -/
theorem isRecursivelyStarlikeEquiv_modelRBC_closedUnitBall :
    IsRecursivelyStarlikeEquiv 1 (((↑) : ClosedUnitBall 4 → Euc 4) ⁻¹' ModelRBC) :=
  isRecursivelyStarlikeEquiv_of_isRedBloodCell isRedBloodCell_modelRBC_closedUnitBall

/-- **BKKPR Ch. 27 α-Shrink Theorem for Red Blood Cell Decompositions**: Any null decomposition `D`
of the 4-dimensional 2-handle `D² × D²` whose elements are red blood cells disjoint from
`C ∪ ∂(D² × D²)` (for a closed subset `C`) shrinks to a homeomorphism
`h : (D² × D²) ≃ₜ (D² × D²) / D` agreeing with `D.proj` on `C ∪ ∂(D² × D²)`. -/
theorem null_redBloodCell_decomposition_shrinks
    (D : Decomposition (ClosedUnitBall 2 × ClosedUnitBall 2))
    (hnull : IsNullCollection D.elements)
    (hrbc : ∀ Δ ∈ D.elements, IsRedBloodCell Δ)
    {C : Set (ClosedUnitBall 2 × ClosedUnitBall 2)} (hC : IsClosed C)
    (hdisj : ∀ Δ ∈ D.elements, Disjoint Δ (C ∪ HandleBoundary)) :
    ∃ h : (ClosedUnitBall 2 × ClosedUnitBall 2) ≃ₜ D.QuotSpace,
      ∀ p ∈ C ∪ HandleBoundary, h p = D.proj p :=
  starlike_null_theorem_handle D hnull
    (fun Δ hΔ => isRecursivelyStarlikeEquiv_of_isRedBloodCell (hrbc Δ hΔ))
    (fun Δ hΔ => (Set.disjoint_union_right.mp (hdisj Δ hΔ)).2)
    hC
    (fun Δ hΔ => (Set.disjoint_union_right.mp (hdisj Δ hΔ)).1)

end Poincare4DModern.Core
