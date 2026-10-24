import PositiveLocalZeroTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
namespace Poincare4D.ActualPositiveLocalZeroCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (normalRadius portRadius)
open ThreeStageSmoothAtlas
open ActualThirdCoreTrack (crossingAngles radialSource)
open ActualC3CornerFormula (cornerRadii radialLocalTime_pos)

/-- ORIGINAL physical radii at original angular parameter τ. -/
def radii (x : ℝ × ℝ) : ℝ × ℝ := cornerRadii (x.1, x.2/2)

def depth (x : ℝ × ℝ) : ℝ := (collarRadialInv (radii x).1 (radii x).2).2

/-- The actual continuous reparameterization into the OLD crossing chart. -/
def coord (x : ℝ × ℝ) : ℂ := ⟨(1+x.1)*x.2-x.1/4, -depth x⟩
def Q (x : ℝ × ℝ) : ℂ × ℂ := (coord x, 0)

theorem radialSource_angle (m : ℕ) (τ : ℝ) :
    radialSource m false (τ/2) = (FiniteOuterCoordinates.circleCoordinate m).symm (τ : loopCircle) := by
  unfold radialSource
  rw [radialLocalTime_pos]
  congr 2
  ring

theorem radii_difference (x : ℝ × ℝ) : (radii x).1-(radii x).2 = (1+x.1)*(1/8-x.2/2) := by
  rcases le_total (x.2/2) (1/8) with h | h
  · have h₁ : max (1/8-x.2/2) 0 = 1/8-x.2/2 := max_eq_left (by linarith)
    have h₂ : max (x.2/2-1/8) 0 = 0 := max_eq_right (by linarith)
    simp only [radii, cornerRadii, h₁, h₂]
    ring
  · have h₁ : max (1/8-x.2/2) 0 = 0 := max_eq_right (by linarith)
    have h₂ : max (x.2/2-1/8) 0 = x.2/2-1/8 := max_eq_left (by linarith)
    simp only [radii, cornerRadii, h₁, h₂]
    ring

theorem depth_nonneg (x : ℝ × ℝ) (ht : 0 ≤ x.1) : 0 ≤ depth x := by
  apply collarRadialInv_nonneg
  rcases le_total (x.2/2) (1/8) with h | h
  · right
    have h₂ : max (x.2/2-1/8) 0 = 0 := max_eq_right (by linarith)
    simp only [radii, cornerRadii, h₂, mul_zero, add_zero]
    norm_num [normalRadius]
    linarith
  · left
    have h₁ : max (1/8-x.2/2) 0 = 0 := max_eq_right (by linarith)
    simp only [radii, cornerRadii, h₁, mul_zero, add_zero]
    norm_num [normalRadius]
    linarith

theorem continuous_coord : Continuous coord := by
  have ha : Continuous (fun x : ℝ × ℝ => (1+x.1)*x.2-x.1/4) := by fun_prop
  have hd : Continuous (fun x : ℝ × ℝ => -depth x) := by
    unfold depth radii cornerRadii collarRadialInv
    fun_prop
  have he : coord = (fun x : ℝ × ℝ => (((1+x.1)*x.2-x.1/4 : ℝ) : ℂ) + ((-depth x : ℝ) : ℂ)*Complex.I) := by
    funext x
    apply Complex.ext <;> simp [coord]
  rw [he]
  exact (Complex.continuous_ofReal.comp ha).add ((Complex.continuous_ofReal.comp hd).mul continuous_const)

theorem continuous_Q : Continuous Q := continuous_coord.prodMk continuous_const

theorem radii_zero (τ : ℝ) :
    radii (0,τ) = (collarRadius1 0 (1/8-τ/2), collarRadius2 0 (1/8-τ/2)) := by
  rw [collarRadius1_zero, collarRadius2_zero]
  simp only [radii, cornerRadii, LocalPlumbingBoundary.firstRadius, LocalPlumbingBoundary.secondRadius]
  norm_num [normalRadius]

theorem depth_zero (τ : ℝ) : depth (0,τ) = 0 := by
  unfold depth
  rw [radii_zero, collarRadialInv_radius]

theorem coord_zero (τ : ℝ) : coord (0,τ) = (τ : ℂ) := by
  apply Complex.ext <;> simp [coord, depth_zero]

theorem Q_zero (τ : ℝ) : Q (0,τ) = ((τ : ℂ),0) := by simp [Q, coord_zero]

/-- Explicit actual positive collar realization, with zero normal coordinate. -/
theorem crossParent_positive (τ d : ℝ) :
    crossParent false ((⟨τ,-d⟩ : ℂ),0) =
      (collarRadius1 d (1/8-τ/2) • ((crossingAngles false).1 : ℂ),
       collarRadius2 d (1/8-τ/2) • ((crossingAngles false).2 : ℂ)) := by
  simp only [crossParent, collarReal, collarBase, Bool.false_eq_true, ↓reduceIte,
    collarAngle, Complex.zero_re, Complex.zero_im, neg_neg, mul_zero, add_zero,
    BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter,
    BoundaryPeriodicLocal.gap, AffineMap.lineMap_apply_ring', normalRadius, portRadius,
    BoundaryPeriodicLocal.epsilon, BoundaryPeriodicLocal.phaseConstant,
    crossingAngles, ThreeStageMeridian.facePuncture]
  congr 2 <;> ring

/-- The regularized collar chart has EXACTLY the original positive track physical coordinates at Q. -/
theorem crossParent_Q (x : ℝ × ℝ) :
    crossParent false (Q x) =
      ((radii x).1 • ((crossingAngles false).1 : ℂ),
       (radii x).2 • ((crossingAngles false).2 : ℂ)) := by
  change crossParent false ((⟨(1+x.1)*x.2-x.1/4,-depth x⟩ : ℂ),0) = _
  rw [crossParent_positive]
  have hσ : 1/8-((1+x.1)*x.2-x.1/4)/2 = (collarRadialInv (radii x).1 (radii x).2).1 := by
    change _ = (radii x).1-(radii x).2
    rw [radii_difference]
    ring
  rw [hσ]
  have h := collarRadius_radialInv (radii x).1 (radii x).2
  exact Prod.ext (congrArg (fun a : ℝ => a • ((crossingAngles false).1 : ℂ)) h.1)
    (congrArg (fun a : ℝ => a • ((crossingAngles false).2 : ℂ)) h.2)
end Poincare4D.ActualPositiveLocalZeroCover
