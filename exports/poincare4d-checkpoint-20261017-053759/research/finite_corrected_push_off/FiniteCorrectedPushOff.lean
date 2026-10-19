import Poincare4D.FiniteCorrectedIndex
import Poincare4D.ChartReadCount
import Poincare4D.FinitePeripheralHomotopy

/-! Actual finite corrected push-off, its geometric intersections, its
chart-independent physical-atlas sign sum, and its literal boundary class.
All field bounds, zeros, regularity and correction index are derived from
the explicit construction. No preferred-framing assertion is made. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteCorrectedPushOff
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkPorts (Label outerRadius)
open FiniteCorrectedSection FramingInvariant
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid
variable {n : ℕ}

theorem hole_values (sign : Fin n → Bool) (w : NormalDisk) (a : Label n) (z : Plane)
    (hz : dist z (FiniteKinkPorts.center a) ≤ portRadius) : normalField sign w z = (w : Plane) :=
  normalField_hole sign w a (hz.trans (by norm_num : portRadius ≤ 3 / 8))

def push (sign : Fin n → Bool) (w : NormalDisk) :
    C(FiniteKinkCore.SourceDisk n, FiniteKinkPlumbing.Space sign) :=
  FiniteNormalPushOff.sectionPush sign (normalSection sign w)

theorem push_eq_fieldPush (sign : Fin n → Bool) (w : NormalDisk) :
    push sign w = FiniteNormalPushOff.fieldPush sign (normalField sign w)
      (continuous_normalField sign w).continuousOn
      (fun z _ => normalField_bounded sign w z) := by
  apply ContinuousMap.ext
  intro x
  rfl

theorem signedCount_eq_zero (sign : Fin n → Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    FiniteSignedCount.signedCount sign (normalField sign w) w = 0 := by
  rw [FiniteSignedCount.signedCount_eq_normalIndex sign (normalField sign w)
    (continuous_normalField sign w).continuousOn (fun z _ => normalField_bounded sign w z)
    w hw (hole_values sign w) (finite_zeroSet sign w hw) (differentiableAt_zeros sign w hw),
    normalIndex_eq_signed_sum sign w hw]
  ring

theorem ncard_intersections (sign : Fin n → Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    (range (push sign w) ∩ range (FiniteKinkCore.coreDisk sign)).ncard = 4 * n := by
  rw [push_eq_fieldPush, FiniteNormalPushOff.ncard_field_intersections sign (normalField sign w)
    (continuous_normalField sign w).continuousOn (fun z _ => normalField_bounded sign w z)
    w hw (hole_values sign w) (finite_zeroSet sign w hw)]
  change (ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w)).ncard + 2 * n = 4 * n
  rw [ncard_zeroSet sign w hw]
  omega

theorem chartRead_sum_eq_zero (sign : Fin n → Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (j : FiniteSignedCount.Index n (normalField sign w) → FiniteOrientationTransitions.ChartIndex n)
    (hj : ∀ p, FiniteSignedCount.point sign (normalField sign w) w p ∈
      range (FiniteOrientationTransitions.chartMap sign (j p))) :
    (∑ᶠ p : FiniteSignedCount.Index n (normalField sign w),
      (SignType.sign (FiniteChartSignInvariance.readFrame sign (normalField sign w)
        (continuous_normalField sign w).continuousOn (fun z _ => normalField_bounded sign w z)
        w (j p) p).toLinearMap.det : ℤ)) = 0 := by
  rw [← FiniteChartSignInvariance.signedCount_eq_chartRead_sum sign (normalField sign w)
    (continuous_normalField sign w).continuousOn (fun z _ => normalField_bounded sign w z)
    w hw (hole_values sign w)
    (fun z hz => boundary_nonzero sign w hw z (mem_sphere_zero_iff_norm.mpr hz))
    (differentiableAt_zeros sign w hw) j hj]
  exact signedCount_eq_zero sign w hw

def boundaryNormal (sign : Fin n → Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    C(loopCircle, PuncturedDisk normalRadius) :=
  FiniteBoundaryWinding.boundaryMap n (normalField sign w)
    (continuous_normalField sign w).continuousOn (fun z _ => normalField_bounded sign w z)
    (boundary_nonzero sign w hw)

theorem boundaryNormal_winding (sign : Fin n → Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    normalWinding (baseCircleLoop.map (boundaryNormal sign w hw).continuous) =
      -(2 * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1)) := by
  exact (FiniteBoundaryWinding.signedCount_zero_iff_winding sign (normalField sign w)
    (continuous_normalField sign w).continuousOn (fun z _ => normalField_bounded sign w z)
    (boundary_nonzero sign w hw) w hw (hole_values sign w)
    (finite_zeroSet sign w hw) (differentiableAt_zeros sign w hw) (det_zeros_ne sign w hw)).mp
      (signedCount_eq_zero sign w hw)

def boundaryParallel (sign : Fin n → Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    C(loopCircle, FinitePeripheralHomotopy.CoreComplement sign) :=
  FinitePeripheralHomotopy.peripheralParallel sign (boundaryNormal sign w hw)

theorem boundaryParallel_apply (sign : Fin n → Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (θ : loopCircle) :
    (boundaryParallel sign w hw θ : FiniteKinkPlumbing.Space sign) =
      push sign w
        (FiniteBoundaryWinding.outerSource n ((FiniteOuterCoordinates.circleCoordinate n).symm θ)) := by
  rw [push_eq_fieldPush]
  exact FinitePeripheralHomotopy.fieldBoundary_apply sign (normalField sign w)
    (continuous_normalField sign w).continuousOn (fun z _ => normalField_bounded sign w z)
    (boundary_nonzero sign w hw) θ

/-- Every admissible zero-count field has its actual boundary homotopic to
this explicitly constructed reference boundary in the full core complement.
The reference field's zero count and regularity are conclusions, not inputs. -/
theorem fieldBoundary_homotopic_corrected (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hfinite : (FiniteNormalPushOff.zeroSet n f).Finite)
    (hd : ∀ z ∈ FiniteNormalPushOff.zeroSet n f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ FiniteNormalPushOff.zeroSet n f, (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hcount : FiniteSignedCount.signedCount sign f w = 0) :
    (FinitePeripheralHomotopy.fieldBoundary sign f hf hb hn).Homotopic
      (boundaryParallel sign w hw) :=
  FinitePeripheralHomotopy.fieldBoundaries_homotopic_of_zero_counts sign f (normalField sign w)
    hf (continuous_normalField sign w).continuousOn hb (fun z _ => normalField_bounded sign w z)
    hn (boundary_nonzero sign w hw) w w hw hw hh (hole_values sign w)
    hfinite (finite_zeroSet sign w hw) hd (differentiableAt_zeros sign w hw)
    hdet (det_zeros_ne sign w hw) hcount (signedCount_eq_zero sign w hw)

end Poincare4D.FiniteCorrectedPushOff
