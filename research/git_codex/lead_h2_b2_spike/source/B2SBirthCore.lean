import B2SLocalStatements

noncomputable section
set_option autoImplicit false
open Set Function
namespace Poincare4D.B2S

/-- The coefficient of the first-coordinate derivative. -/
def birthFirst (s t : ℝ) : ℝ := 3*t^2-s

theorem birth_axis (s t : ℝ) : birth s (axis t) = t^3-s*t := by
  simp [birth, axis]

theorem birth_values (r : ℝ) :
    birth (3*r^2) (axis r) = -2*r^3 ∧
    birth (3*r^2) (axis (-r)) = 2*r^3 := by
  simp only [birth_axis]
  constructor <;> ring

theorem birthVector_zero_iff (r : ℝ) (x : E5) :
    birthVector (3*r^2) x = 0 ↔ x = axis r ∨ x = axis (-r) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    simp [birthVector] at h0 h1 h2 h3 h4
    have hx1 : x 1 = 0 := by linarith
    have hx2 : x 2 = 0 := by linarith
    have hx3 : x 3 = 0 := by linarith
    have hx4 : x 4 = 0 := by linarith
    have hf : (x 0-r)*(x 0+r) = 0 := by nlinarith
    rcases mul_eq_zero.mp hf with hp | hm
    · left
      have hx0 : x 0 = r := by linarith
      funext i
      fin_cases i <;> simp [axis, hx0, hx1, hx2, hx3, hx4]
    · right
      have hx0 : x 0 = -r := by linarith
      funext i
      fin_cases i <;> simp [axis, hx0, hx1, hx2, hx3, hx4]
  · rintro (rfl | rfl) <;> funext i <;> fin_cases i <;>
      simp [birthVector, axis]

theorem birth_points_distinct {r : ℝ} (hr : 0 < r) : axis r ≠ axis (-r) := by
  intro h
  have h0 := congrFun h 0
  simp [axis] at h0
  linarith

theorem birth_height_order {r : ℝ} (hr : 0 < r) :
    birth (3*r^2) (axis r) < birth (3*r^2) (axis (-r)) := by
  rw [(birth_values r).1, (birth_values r).2]
  have hp : 0 < r^3 := pow_pos hr 3
  linarith
end Poincare4D.B2S
