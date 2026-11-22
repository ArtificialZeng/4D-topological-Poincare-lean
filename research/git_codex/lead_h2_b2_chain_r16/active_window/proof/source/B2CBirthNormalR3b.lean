import B2CStatementsR3b
import B2SLiteralLocalBirth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

def birthCenterR3b (r : ℝ) (upper : Bool) : ℝ := if upper then -r else r

def birthSignR3b (upper : Bool) : ℝ := if upper then -1 else 1

def birthFactorR3b (r : ℝ) (upper : Bool) (t : ℝ) : ℝ :=
  3*r + birthSignR3b upper*(t-birthCenterR3b r upper)

def birthAxialR3b (r : ℝ) (upper : Bool) (t : ℝ) : ℝ :=
  (t-birthCenterR3b r upper) * Real.sqrt (birthFactorR3b r upper t)

def birthAxialSlopeR3b (r : ℝ) (upper : Bool) (t : ℝ) : ℝ :=
  Real.sqrt (birthFactorR3b r upper t) +
    (t-birthCenterR3b r upper) * (birthSignR3b upper /
      (2 * Real.sqrt (birthFactorR3b r upper t)))

theorem birthAxial_derivR3b {r : ℝ} {upper : Bool} {t : ℝ}
    (h : 0 < birthFactorR3b r upper t) :
    HasDerivAt (birthAxialR3b r upper) (birthAxialSlopeR3b r upper t) t := by
  have ht := (hasDerivAt_id t).sub_const (birthCenterR3b r upper)
  have hfactor : HasDerivAt (birthFactorR3b r upper) (birthSignR3b upper) t := by
    change HasDerivAt (fun u => 3*r + birthSignR3b upper*(u-birthCenterR3b r upper))
      (birthSignR3b upper) t
    have hh := (ht.const_mul (birthSignR3b upper)).const_add (3*r)
    simpa only [id,mul_one] using hh
  have hsq := (Real.hasDerivAt_sqrt h.ne').comp t hfactor
  have hp := ht.mul hsq
  change HasDerivAt (birthAxialR3b r upper)
    (_ * Real.sqrt (birthFactorR3b r upper t) + _) t at hp
  convert hp using 1
  simp only [id,birthAxialSlopeR3b,one_mul]
  ring

theorem birthAxial_smoothR3b {r : ℝ} {upper : Bool} {t : ℝ}
    (h : 0 < birthFactorR3b r upper t) :
    ContDiffAt ℝ ∞ (birthAxialR3b r upper) t := by
  have ht : ContDiff ℝ ∞ (fun t : ℝ => t-birthCenterR3b r upper) :=
    contDiff_id.sub contDiff_const
  have hfactor : ContDiff ℝ ∞ (birthFactorR3b r upper) :=
    contDiff_const.add (contDiff_const.mul ht)
  exact ht.contDiffAt.mul ((Real.contDiffAt_sqrt h.ne').comp t hfactor.contDiffAt)

def birthRawNormR3b (r : ℝ) (upper : Bool) (x : E5) : E5 :=
  fun i => if i = 0 then birthAxialR3b r upper (x 0) else x i

def birthScaleR3b (d : ℝ) (hd : d ≠ 0) : E5 ≃L[ℝ] E5 :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    { toLinearEquiv :=
        { toFun := fun t => (if i = 0 then d else 1) * t
          invFun := fun t => (if i = 0 then d else 1)⁻¹ * t
          left_inv := by intro t; split <;> simp_all
          right_inv := by intro t; split <;> simp_all
          map_add' := by intro x y; exact mul_add _ _ _
          map_smul' := by intro x y; simp [mul_left_comm] }
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }

theorem birthScale_applyR3b (d : ℝ) (hd : d ≠ 0) (x : E5) (i : Fin 5) :
    birthScaleR3b d hd x i = if i = 0 then d * x 0 else x i := by
  by_cases h : i = 0 <;> simp [birthScaleR3b,h]

theorem birthRawNorm_derivR3b {r : ℝ} {upper : Bool} {x : E5}
    (h : 0 < birthFactorR3b r upper (x 0))
    (hd : birthAxialSlopeR3b r upper (x 0) ≠ 0) :
    HasFDerivAt (birthRawNormR3b r upper)
      (birthScaleR3b (birthAxialSlopeR3b r upper (x 0)) hd).toContinuousLinearMap x := by
  rw [hasFDerivAt_pi']
  intro i
  by_cases hi : i = 0
  · subst i
    have hproj := (ContinuousLinearMap.proj (0 : Fin 5) : E5 →L[ℝ] ℝ).hasFDerivAt (x := x)
    have H := (birthAxial_derivR3b h).comp_hasFDerivAt x hproj
    change HasFDerivAt (birthAxialR3b r upper ∘ (ContinuousLinearMap.proj (0 : Fin 5) : E5 →L[ℝ] ℝ)) _ x
    convert H using 1
    apply ContinuousLinearMap.ext
    intro u
    change birthScaleR3b _ hd u 0 = birthAxialSlopeR3b r upper (x 0) * u 0
    simp [birthScale_applyR3b]
  · simp only [birthRawNormR3b,hi,ite_false]
    change HasFDerivAt (ContinuousLinearMap.proj i : E5 →L[ℝ] ℝ) _ x
    have he : (ContinuousLinearMap.proj i : E5 →L[ℝ] ℝ) ∘L
        (birthScaleR3b _ hd).toContinuousLinearMap = ContinuousLinearMap.proj i := by
      apply ContinuousLinearMap.ext
      intro u
      change birthScaleR3b _ hd u i = u i
      simp [birthScale_applyR3b,hi]
    rw [he]
    exact (ContinuousLinearMap.proj i : E5 →L[ℝ] ℝ).hasFDerivAt

theorem birthRawNorm_smoothR3b {r : ℝ} {upper : Bool} {x : E5}
    (h : 0 < birthFactorR3b r upper (x 0)) :
    ContDiffAt ℝ ∞ (birthRawNormR3b r upper) x := by
  rw [contDiffAt_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [birthRawNormR3b,ite_true]
    change ContDiffAt ℝ ∞
      (birthAxialR3b r upper ∘ (ContinuousLinearMap.proj (0 : Fin 5) : E5 →L[ℝ] ℝ)) x
    exact (birthAxial_smoothR3b h).comp x
      ((ContinuousLinearMap.proj (0 : Fin 5) : E5 →L[ℝ] ℝ).contDiff.contDiffAt)
  · simp only [birthRawNormR3b,hi,ite_false]
    change ContDiffAt ℝ ∞ (ContinuousLinearMap.proj i : E5 →L[ℝ] ℝ) x
    exact (ContinuousLinearMap.proj i : E5 →L[ℝ] ℝ).contDiff.contDiffAt

def birthNormalPermR3b (upper : Bool) : Equiv.Perm (Fin 5) :=
  if upper then Equiv.refl _ else Equiv.swap 0 2

def birthPermuteR3b (upper : Bool) : E5 ≃L[ℝ] E5 :=
  { toLinearEquiv :=
      { toFun := fun x i => x (birthNormalPermR3b upper i)
        invFun := fun x i => x ((birthNormalPermR3b upper).symm i)
        left_inv := by intro x; funext i; simp
        right_inv := by intro x; funext i; simp
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    continuous_toFun := continuous_pi fun _ => continuous_apply _
    continuous_invFun := continuous_pi fun _ => continuous_apply _ }

@[simp] theorem birthPermute_applyR3b (upper : Bool) (x : E5) (i : Fin 5) :
    birthPermuteR3b upper x i = x (birthNormalPermR3b upper i) := rfl

def birthNormalCoordR3b (r : ℝ) (upper : Bool) (x : E5) : E5 :=
  Real.sqrt 2 • birthPermuteR3b upper (birthRawNormR3b r upper x)

theorem birthNormalCoord_centerR3b (r : ℝ) (upper : Bool) :
    birthNormalCoordR3b r upper (axis (birthCenterR3b r upper)) = 0 := by
  have he : birthRawNormR3b r upper (axis (birthCenterR3b r upper)) = 0 := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [birthRawNormR3b,axis,birthAxialR3b]
    · simp [birthRawNormR3b,axis,hi]
  simp [birthNormalCoordR3b,he]

theorem birthNormalCoord_quadraticR3b (r : ℝ) (upper : Bool) (x : E5)
    (h : 0 ≤ birthFactorR3b r upper (x 0)) :
    birth (3*r^2) x =
      if upper then morseNormalForm (by omega : 3 ≤ 5) (2*r^3) (birthNormalCoordR3b r upper x)
      else morseNormalForm (by omega : 2 ≤ 5) (-2*r^3) (birthNormalCoordR3b r upper x) := by
  have htwo : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq := Real.sq_sqrt h
  cases upper
  all_goals
    simp only [Bool.false_eq_true,ite_false,ite_true,morseNormalForm, Fin.sum_univ_succ]
    simp [birthNormalCoordR3b, birthNormalPermR3b, birthRawNormR3b, Equiv.swap_apply_def,
      negIdx, posIdx, birth,birthAxialR3b,mul_pow,htwo,hsq]
    simp [birthFactorR3b,birthCenterR3b,birthSignR3b]
    ring

end Poincare4D.B2S
