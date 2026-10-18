import Poincare4D.FiniteMarkedRegularity
import Poincare4D.FiniteMarkedBoundary
import Poincare4D.ChartReadCount
import Poincare4D.FiniteCorrectedOuterMark

/-! The actual finite push-off from the marked field. Its complete regular
intersection set and actual coordinate signs are computed from the field,
and its entire boundary will retain the specified outer solid-torus mark. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteMarkedPushOff
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkPorts (Label outerRadius)
open FiniteMarkedSection FramingInvariant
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


theorem continuous_push_joint (sign : Fin n → Bool) :
    Continuous (fun p : FiniteKinkCore.SourceDisk n × NormalDisk => push sign p.2 p.1) := by
  exact (FiniteNormalPushOff.jointPush sign).continuous.comp
    (continuous_fst.prodMk (continuous_normalSection_joint sign))

theorem push_zero (sign : Fin n → Bool) (x : FiniteKinkCore.SourceDisk n) :
    push sign GlobalPlumbingCore.normalZero x = FiniteKinkCore.coreDisk sign x := by
  apply FiniteNormalPushOff.sectionPush_eq_core_of_zero
  exact normalField_zero sign x

/-- Pointwise equality on every point of the entire outer solid torus,
including its zero section and closed normal-disk boundary. -/
theorem push_outerCircle (sign : Fin n → Bool) (w : NormalDisk)
    (z : sphere (0 : Plane) (outerRadius n)) :
    push sign w (FiniteBoundaryWinding.outerSource n z) =
      FiniteCorrectedOuterMark.correctedMark sign (z, w) := by
  change FiniteNormalPushOff.sectionPush sign (normalSection sign w)
    ⟨(z : Plane), sphere_subset_closedBall z.property⟩ = _
  rw [FiniteNormalPushOff.sectionPush_outerCircle]
  apply congrArg (FiniteKinkPlumbing.outerMark sign)
  apply Prod.ext
  · exact (FiniteCorrectedOuterMark.markingTwist_base sign (z, w)).symm
  · apply Subtype.ext
    rw [FiniteCorrectedOuterMark.markingTwist_normal]
    exact normalSection_outer sign w z

theorem push_boundaryMap_eq_correctedMark (sign : Fin n → Bool) :
    (fun p : FiniteKinkPorts.OuterTorus n =>
      push sign p.2 (FiniteBoundaryWinding.outerSource n p.1)) =
      FiniteCorrectedOuterMark.correctedMark sign := by
  funext p
  exact push_outerCircle sign p.2 p.1

/-- The entire stated class of regular normal graphs with this literal
marked boundary has zero signed count. The boundary and hole constants
may be different nonzero normal parameters; zero count is a conclusion. -/
theorem signedCount_eq_zero_of_marked_boundary (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w v : NormalDisk) (hw : (w : Plane) ≠ 0) (hv : (v : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hfinite : (ComplexNormalIndex.zeroSet (outerRadius n) f).Finite)
    (hd : ∀ z ∈ ComplexNormalIndex.zeroSet (outerRadius n) f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ ComplexNormalIndex.zeroSet (outerRadius n) f,
      (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hbd : ∀ z : sphere (0 : Plane) (outerRadius n),
      f z = (((FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n z)) ^
        FiniteCorrectedOuterMark.correction sign : Circle) : Plane) * (v : Plane)) :
    FiniteSignedCount.signedCount sign f w = 0 := by
  have he : EqOn f (normalField sign v) (sphere (0 : Plane) (outerRadius n)) := by
    intro z hz
    exact (hbd ⟨z, hz⟩).trans (normalField_outer sign v ⟨z, hz⟩).symm
  have hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0 := by
    intro z hz
    rw [he hz]
    exact boundary_nonzero sign v hv z hz
  have hi := ComplexNormalIndex.normalIndex_eq_of_eqOn_sphere (FiniteKinkPorts.outerRadius_pos n)
    hf (continuous_normalField sign v).continuousOn hfinite (finite_zeroSet sign v hv)
    hn (boundary_nonzero sign v hv) hd (differentiableAt_zeros sign v hv)
    hdet (det_zeros_ne sign v hv) he
  rw [FiniteSignedCount.signedCount_eq_normalIndex sign f hf hb w hw hh hfinite hd,
    hi, normalIndex_eq_signed_sum sign v hv]
  ring

end Poincare4D.FiniteMarkedPushOff
