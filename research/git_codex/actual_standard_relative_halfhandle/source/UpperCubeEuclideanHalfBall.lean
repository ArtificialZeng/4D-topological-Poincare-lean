import RadialNormChange

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace

namespace Poincare4D.ActualStandardRelativeHalfhandle

abbrev Sup4 := Fin 4 → ℝ
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The SAME four real coordinates, with sup norm in the domain and Euclidean
norm in the codomain. Coordinate zero is the inward-normal clock. -/
abbrev supToEuclidean : Sup4 ≃L[ℝ] E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm

def normChange4 : Sup4 ≃ₜ E4 := radialHomeomorph supToEuclidean

theorem normChange4_apply (x : Sup4) (i : Fin 4) :
    normChange4 x i = (‖x‖ / ‖supToEuclidean x‖) * x i := rfl

theorem norm_normChange4 (x : Sup4) : ‖normChange4 x‖ = ‖x‖ := norm_radial _ _

theorem normChange4_nonneg_iff (x : Sup4) (i : Fin 4) :
    0 ≤ normChange4 x i ↔ 0 ≤ x i := by
  by_cases hx : x=0
  · subst x
    simp [normChange4,radialHomeomorph,radial]
  have hc : 0 < ‖x‖ / ‖supToEuclidean x‖ :=
    div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr (supToEuclidean.map_ne_zero_iff.mpr hx))
  rw [normChange4_apply]
  constructor <;> intro h <;> nlinarith

theorem normChange4_zero_iff (x : Sup4) (i : Fin 4) :
    normChange4 x i = 0 ↔ x i = 0 := by
  by_cases hx : x=0
  · subst x
    simp [normChange4,radialHomeomorph,radial]
  have hc : ‖x‖ / ‖supToEuclidean x‖ ≠ 0 :=
    div_ne_zero (norm_ne_zero_iff.mpr hx)
      (norm_ne_zero_iff.mpr (supToEuclidean.map_ne_zero_iff.mpr hx))
  rw [normChange4_apply,mul_eq_zero]
  exact or_iff_right hc

/-- Upper half of the sup-norm closed unit cube. -/
def UpperCube : Set Sup4 := {x | ‖x‖ ≤ 1 ∧ 0 ≤ x 0}

/-- The genuine Euclidean closed unit half-ball in dimension four. Its flat
physical face is the ENTIRE equatorial closed three-ball. -/
def UpperBall : Set E4 := {y | ‖y‖ ≤ 1 ∧ 0 ≤ y 0}

/-- Radial change of norm gives a true homeomorphism of upper closed models;
positivity of the scalar preserves the flat physical face, without collapsing
any side fibre or roof. -/
def cubeHalfBallHomeomorph : UpperCube ≃ₜ UpperBall :=
  normChange4.subtype (by
    intro x
    change (‖x‖ ≤ 1 ∧ 0 ≤ x 0) ↔ (‖normChange4 x‖ ≤ 1 ∧ 0 ≤ normChange4 x 0)
    rw [norm_normChange4,normChange4_nonneg_iff])

@[simp] theorem cubeHalfBallHomeomorph_apply (x : UpperCube) :
    (cubeHalfBallHomeomorph x).val = normChange4 x.val := rfl

theorem cubeHalfBallHomeomorph_physical_iff (x : UpperCube) :
    (cubeHalfBallHomeomorph x).val 0 = 0 ↔ x.val 0 = 0 :=
  normChange4_zero_iff _ _

/-- Every actual physical-face point is preserved by a genuine restricted
homeomorphism onto the entire Euclidean equatorial disk. -/
def cubeFlatFaceHomeomorph : {x : UpperCube // x.val 0=0} ≃ₜ
    {y : UpperBall // y.val 0=0} :=
  cubeHalfBallHomeomorph.subtype (fun x => (cubeHalfBallHomeomorph_physical_iff x).symm)

end Poincare4D.ActualStandardRelativeHalfhandle
