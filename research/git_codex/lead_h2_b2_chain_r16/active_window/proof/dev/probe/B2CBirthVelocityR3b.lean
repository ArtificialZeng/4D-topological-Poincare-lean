import B2CBirthCoordinateChartR3b

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

def birthTransverseSign (i : Fin 5) : ℝ := if i = 1 ∨ i = 2 then 1 else -1

/-- The precise scalar signs retained by the cubic coordinate fields.
Coordinates 1 and 2 expand, and 3 and 4 contract in descending time. -/
def B2CBirthVelocityR3b (r : ℝ) (y v : E5) : Prop :=
  (∃ c : ℝ, 0 < c ∧ v 0 = c * (r^2 - (y 0)^2)) ∧
    ∀ i : Fin 5, i ≠ 0 → ∃ c : ℝ, 0 ≤ c ∧ v i = c * birthTransverseSign i * y i

theorem birthVector_velocityR3b (r : ℝ) (y : E5) :
    B2CBirthVelocityR3b r y (birthVector (3*r^2) y) := by
  refine ⟨⟨3,by norm_num,by simp [birthVector]; ring⟩,?_⟩
  intro i hi
  refine ⟨2,by norm_num,?_⟩
  by_cases h : i = 1 ∨ i = 2 <;> simp [birthVector,birthTransverseSign,hi,h] <;> ring

theorem B2CBirthVelocityR3b.smul {r : ℝ} {y v : E5}
    (h : B2CBirthVelocityR3b r y v) {c : ℝ} (hc : 0 < c) :
    B2CBirthVelocityR3b r y (c • v) := by
  obtain ⟨⟨k,hk,hax⟩,htr⟩ := h
  refine ⟨⟨c*k,mul_pos hc hk,?_⟩,?_⟩
  · change c * v 0 = _
    rw [hax]
    ring
  · intro i hi
    obtain ⟨ki,hki,he⟩ := htr i hi
    refine ⟨c*ki,mul_nonneg hc.le hki,?_⟩
    change c * v i = _
    rw [he]
    ring

theorem B2CBirthVelocityR3b.blend {r c : ℝ} {y v w : E5}
    (hv : B2CBirthVelocityR3b r y v) (hw : B2CBirthVelocityR3b r y w) (hc : c ∈ Icc 0 1) :
    B2CBirthVelocityR3b r y (c • v + (1-c) • w) := by
  obtain ⟨⟨j,hj,hva⟩,hvt⟩ := hv
  obtain ⟨⟨k,hk,hwa⟩,hwt⟩ := hw
  refine ⟨⟨c*j+(1-c)*k,?_,?_⟩,?_⟩
  · by_cases h : c = 0
    · simp [h,hk]
    · have h₁ := mul_pos (lt_of_le_of_ne hc.1 (Ne.symm h)) hj
      have h₂ := mul_nonneg (sub_nonneg.mpr hc.2) hk.le
      linarith
  · change c*v 0 + (1-c)*w 0 = _
    rw [hva,hwa]
    ring
  · intro i hi
    obtain ⟨j,hj,hvj⟩ := hvt i hi
    obtain ⟨k,hk,hwk⟩ := hwt i hi
    refine ⟨c*j+(1-c)*k,
      add_nonneg (mul_nonneg hc.1 hj) (mul_nonneg (sub_nonneg.mpr hc.2) hk),?_⟩
    change c*v i + (1-c)*w i = _
    rw [hvj,hwk]
    ring

theorem normalDifferential_coordinateR3b {r : ℝ} {upper : Bool} {y : E5}
    (hd : birthAxialSlopeR3b r upper (y 0) ≠ 0) (v : E5) (i : Fin 5) :
    birthNormalDifferentialR3b r upper y hd v i =
      √2 * (if birthNormalPermR3b upper i = 0 then
        birthAxialSlopeR3b r upper (y 0) * v 0 else v (birthNormalPermR3b upper i)) := by
  change √2 * birthPermuteR3b upper (birthScaleR3b _ hd v) i = _
  rw [birthPermute_applyR3b,birthScale_applyR3b]

theorem normalCoordinate_coordinateR3b (r : ℝ) (upper : Bool) (y : E5) (i : Fin 5) :
    birthNormalCoordR3b r upper y i =
      √2 * (if birthNormalPermR3b upper i = 0 then birthAxialR3b r upper (y 0)
          else y (birthNormalPermR3b upper i)) := rfl

theorem birthNormal_model_velocityR3b {r ρ : ℝ} {upper : Bool} {y v : E5}
    (hr : 0 < r) (hρ : 0 < ρ) (hy : |y 0-birthCenterR3b r upper| < r)
    (he : birthNormalDifferentialR3b r upper y (birthAxialSlope_posR3b hr hy).ne' v =
      ModelField.modelField (if upper then 3 else 2) ρ (birthNormalCoordR3b r upper y)) :
    B2CBirthVelocityR3b r y v := by
  let s := ModelField.theta ρ (birthNormalCoordR3b r upper y)
  have hs : 0 < s := ModelField.theta_pos hρ _
  have hsl := birthAxialSlope_posR3b hr hy
  have hp := Real.sqrt_pos.2 (birthFactor_posR3b hr hy)
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hf (i : Fin 5) :
      (if birthNormalPermR3b upper i = 0 then
        birthAxialSlopeR3b r upper (y 0) * v 0 else v (birthNormalPermR3b upper i)) =
      (if i.val < (if upper then 3 else 2) then s else -s) *
        (if birthNormalPermR3b upper i = 0 then birthAxialR3b r upper (y 0)
            else y (birthNormalPermR3b upper i)) := by
    have hcoord := congrFun he i
    rw [normalDifferential_coordinateR3b] at hcoord
    change _ = s * (if i.val < (if upper then 3 else 2) then
      birthNormalCoordR3b r upper y i else -birthNormalCoordR3b r upper y i) at hcoord
    rw [normalCoordinate_coordinateR3b] at hcoord
    apply mul_left_cancel₀ hsqrt2
    split_ifs at hcoord ⊢ <;> nlinarith
  refine ⟨?_,?_⟩
  · cases upper
    · have ha : 0 < y 0 + r := by
        have h := abs_lt.mp hy
        simp [birthCenterR3b] at h
        linarith
      refine ⟨s*Real.sqrt (birthFactorR3b r false (y 0)) /
        (birthAxialSlopeR3b r false (y 0)*(y 0+r)),
        div_pos (mul_pos hs hp) (mul_pos hsl ha),?_⟩
      have h0 := hf 2
      have h0' : birthAxialSlopeR3b r false (y 0)*v 0 =
          -s*((y 0-r)*Real.sqrt (birthFactorR3b r false (y 0))) := by
        simpa [birthNormalPermR3b,Equiv.swap_apply_def,birthAxialR3b,birthCenterR3b] using h0
      rw [show s * √(birthFactorR3b r false (y 0)) /
        (birthAxialSlopeR3b r false (y 0) * (y 0+r)) * (r^2-y 0^2) =
        (s*√(birthFactorR3b r false (y 0))*(r^2-y 0^2)) /
        (birthAxialSlopeR3b r false (y 0)*(y 0+r)) by ring]
      apply (eq_div_iff (mul_ne_zero hsl.ne' ha.ne')).mpr
      linear_combination (y 0+r) * h0'
    · have ha : 0 < r-y 0 := by
        have h := abs_lt.mp hy
        simp [birthCenterR3b] at h
        linarith
      refine ⟨s*Real.sqrt (birthFactorR3b r true (y 0)) /
        (birthAxialSlopeR3b r true (y 0)*(r-y 0)),
        div_pos (mul_pos hs hp) (mul_pos hsl ha),?_⟩
      have h0 := hf 0
      have h0' : birthAxialSlopeR3b r true (y 0)*v 0 =
          s*((y 0+r)*Real.sqrt (birthFactorR3b r true (y 0))) := by
        simpa [birthNormalPermR3b,birthAxialR3b,birthCenterR3b] using h0
      rw [show s * √(birthFactorR3b r true (y 0)) /
        (birthAxialSlopeR3b r true (y 0) * (r-y 0)) * (r^2-y 0^2) =
        (s*√(birthFactorR3b r true (y 0))*(r^2-y 0^2)) /
        (birthAxialSlopeR3b r true (y 0)*(r-y 0)) by ring]
      apply (eq_div_iff (mul_ne_zero hsl.ne' ha.ne')).mpr
      linear_combination (r-y 0) * h0'
  · intro i hi
    refine ⟨s,hs.le,?_⟩
    cases upper <;> fin_cases i <;> try (exact (hi rfl).elim)
    all_goals
      first
      | simpa [birthNormalPermR3b,Equiv.swap_apply_def,birthTransverseSign] using hf 1
      | simpa [birthNormalPermR3b,Equiv.swap_apply_def,birthTransverseSign] using hf 0
      | simpa [birthNormalPermR3b,Equiv.swap_apply_def,birthTransverseSign] using hf 2
      | simpa [birthNormalPermR3b,Equiv.swap_apply_def,birthTransverseSign] using hf 3
      | simpa [birthNormalPermR3b,Equiv.swap_apply_def,birthTransverseSign] using hf 4

end Poincare4D.B2S
