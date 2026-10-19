import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit closed-corner flattening, including the origin and both faces.
This research module makes no assertion about any plumbing-space atlas. -/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.PlumbingCorner

abbrev Quadrant := {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2}

abbrev HalfPlane := {p : ℝ × ℝ // 0 ≤ p.2}

def radius (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

theorem radius_nonneg (p : ℝ × ℝ) : 0 ≤ radius p := Real.sqrt_nonneg _

theorem radius_sq (p : ℝ × ℝ) : radius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem abs_fst_le_radius (p : ℝ × ℝ) : |p.1| ≤ radius p :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])

theorem inverse_radicands_nonneg (p : ℝ × ℝ) :
    0 ≤ (radius p + p.1) / 2 ∧ 0 ≤ (radius p - p.1) / 2 := by
  have h := abs_le.mp (abs_fst_le_radius p)
  constructor <;> linarith

def squareMap (p : Quadrant) : HalfPlane :=
  ⟨(p.1.1 ^ 2 - p.1.2 ^ 2, 2 * p.1.1 * p.1.2),
    mul_nonneg (mul_nonneg (by norm_num) p.2.1) p.2.2⟩

def squareRoot (p : HalfPlane) : Quadrant :=
  ⟨(Real.sqrt ((radius p.1 + p.1.1) / 2),
      Real.sqrt ((radius p.1 - p.1.1) / 2)),
    Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩

theorem radius_squareMap (p : Quadrant) :
    radius (squareMap p).1 = p.1.1 ^ 2 + p.1.2 ^ 2 := by
  unfold radius squareMap
  dsimp
  rw [show (p.1.1 ^ 2 - p.1.2 ^ 2) ^ 2 + (2 * p.1.1 * p.1.2) ^ 2 =
      (p.1.1 ^ 2 + p.1.2 ^ 2) ^ 2 by ring]
  exact Real.sqrt_sq (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem squareRoot_squareMap (p : Quadrant) : squareRoot (squareMap p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · change Real.sqrt ((radius (squareMap p).1 + (p.1.1 ^ 2 - p.1.2 ^ 2)) / 2) = p.1.1
    rw [radius_squareMap]
    rw [show (p.1.1 ^ 2 + p.1.2 ^ 2 + (p.1.1 ^ 2 - p.1.2 ^ 2)) / 2 =
      p.1.1 ^ 2 by ring]
    exact Real.sqrt_sq p.2.1
  · change Real.sqrt ((radius (squareMap p).1 - (p.1.1 ^ 2 - p.1.2 ^ 2)) / 2) = p.1.2
    rw [radius_squareMap]
    rw [show (p.1.1 ^ 2 + p.1.2 ^ 2 - (p.1.1 ^ 2 - p.1.2 ^ 2)) / 2 =
      p.1.2 ^ 2 by ring]
    exact Real.sqrt_sq p.2.2

theorem squareMap_squareRoot (p : HalfPlane) : squareMap (squareRoot p) = p := by
  have hA := (inverse_radicands_nonneg p.1).1
  have hB := (inverse_radicands_nonneg p.1).2
  have hAsq := Real.sq_sqrt hA
  have hBsq := Real.sq_sqrt hB
  apply Subtype.ext
  apply Prod.ext
  · change Real.sqrt ((radius p.1 + p.1.1) / 2) ^ 2 -
      Real.sqrt ((radius p.1 - p.1.1) / 2) ^ 2 = p.1.1
    rw [hAsq, hBsq]
    ring
  · change 2 * Real.sqrt ((radius p.1 + p.1.1) / 2) *
      Real.sqrt ((radius p.1 - p.1.1) / 2) = p.1.2
    apply (sq_eq_sq₀ (by positivity) p.2).mp
    calc
      (2 * Real.sqrt ((radius p.1 + p.1.1) / 2) *
          Real.sqrt ((radius p.1 - p.1.1) / 2)) ^ 2 =
          4 * (Real.sqrt ((radius p.1 + p.1.1) / 2) ^ 2) *
            (Real.sqrt ((radius p.1 - p.1.1) / 2) ^ 2) := by ring
      _ = 4 * ((radius p.1 + p.1.1) / 2) * ((radius p.1 - p.1.1) / 2) := by
        rw [hAsq, hBsq]
      _ = radius p.1 ^ 2 - p.1.1 ^ 2 := by ring
      _ = p.1.2 ^ 2 := by rw [radius_sq]; ring

theorem continuous_squareMap : Continuous squareMap := by
  apply Continuous.subtype_mk
  fun_prop

theorem continuous_squareRoot : Continuous squareRoot := by
  apply Continuous.subtype_mk
  unfold radius
  fun_prop

/-- The actual complex squaring map restricted to the closed first quadrant,
with its explicit nonnegative-square-root inverse on the closed upper half-plane. -/
def quadrantHalfPlaneHomeomorph : Quadrant ≃ₜ HalfPlane where
  toFun := squareMap
  invFun := squareRoot
  left_inv := squareRoot_squareMap
  right_inv := squareMap_squareRoot
  continuous_toFun := continuous_squareMap
  continuous_invFun := continuous_squareRoot

theorem quadrantHalfPlaneHomeomorph_apply (p : Quadrant) :
    (quadrantHalfPlaneHomeomorph p).1 =
      (p.1.1 ^ 2 - p.1.2 ^ 2, 2 * p.1.1 * p.1.2) := rfl

theorem quadrantHalfPlaneHomeomorph_symm_apply (p : HalfPlane) :
    (quadrantHalfPlaneHomeomorph.symm p).1 =
      (Real.sqrt ((radius p.1 + p.1.1) / 2),
        Real.sqrt ((radius p.1 - p.1.1) / 2)) := rfl

def originQuadrant : Quadrant := ⟨(0, 0), le_rfl, le_rfl⟩

def originHalfPlane : HalfPlane := ⟨(0, 0), le_rfl⟩

@[simp] theorem squareMap_origin : squareMap originQuadrant = originHalfPlane := by
  apply Subtype.ext
  norm_num [squareMap, originQuadrant, originHalfPlane]

@[simp] theorem squareRoot_origin : squareRoot originHalfPlane = originQuadrant := by
  rw [← squareMap_origin, squareRoot_squareMap]

theorem squareMap_horizontal_face (x : ℝ) (hx : 0 ≤ x) :
    (squareMap ⟨(x, 0), hx, le_rfl⟩).1 = (x ^ 2, 0) := by
  simp [squareMap]

theorem squareMap_vertical_face (y : ℝ) (hy : 0 ≤ y) :
    (squareMap ⟨(0, y), le_rfl, hy⟩).1 = (-(y ^ 2), 0) := by
  simp [squareMap]

theorem squareMap_boundary_iff (p : Quadrant) :
    (squareMap p).1.2 = 0 ↔ p.1.1 = 0 ∨ p.1.2 = 0 := by
  simp [squareMap, mul_eq_zero]

theorem squareMap_interior_iff (p : Quadrant) :
    0 < (squareMap p).1.2 ↔ 0 < p.1.1 ∧ 0 < p.1.2 := by
  change 0 < 2 * p.1.1 * p.1.2 ↔ _
  constructor
  · intro h
    constructor <;> by_contra hn
    · have hz : p.1.1 = 0 := le_antisymm (not_lt.mp hn) p.2.1
      simp [hz] at h
    · have hz : p.1.2 = 0 := le_antisymm (not_lt.mp hn) p.2.2
      simp [hz] at h
  · rintro ⟨hx, hy⟩
    positivity

end Poincare4D.PlumbingCorner
