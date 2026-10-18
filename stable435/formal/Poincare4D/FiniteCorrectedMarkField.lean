import Poincare4D.FiniteCorrectedOuterMark
import Poincare4D.FiniteCorrectedPushOff

/-! The actual corrected field boundary is homotopic, inside the entire
actual core complement, to a curve on the full corrected outer marking.
Only the direction obtained from native normal winding is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteCorrectedOuterMark
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkPorts (Label outerRadius)
open FramingInvariant
variable {n : ℕ}

theorem boundaryNormal_winding_eq_correction (sign : Fin n → Bool) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0) :
    normalWinding (baseCircleLoop.map
      (FiniteCorrectedPushOff.boundaryNormal sign w hw).continuous) = correction sign := by
  rw [FiniteCorrectedPushOff.boundaryNormal_winding]
  unfold correction
  ring

theorem boundaryNormal_homotopic_normalCircle (sign : Fin n → Bool) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0) (a : ℝ) (ha : 0 < a) (har : a ≤ normalRadius) :
    (FiniteCorrectedPushOff.boundaryNormal sign w hw).Homotopic
      (normalCircle sign (positivePoint normalRadius a ha har)) :=
  FreeNormalLoopClassification.normalMaps_homotopic_of_winding_eq _ _
    ((boundaryNormal_winding_eq_correction sign w hw).trans
      (normalCircle_winding_positive sign a ha har).symm)

/-- The homotopy stays in the actual complement of the whole immersed core. -/
theorem boundaryParallel_homotopic_correctedParallel (sign : Fin n → Bool) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0) (a : ℝ) (ha : 0 < a) (har : a ≤ normalRadius) :
    (FiniteCorrectedPushOff.boundaryParallel sign w hw).Homotopic
      (correctedParallel sign (positivePoint normalRadius a ha har)) :=
  FinitePeripheralHomotopy.peripheralParallels_homotopic sign _ _
    (boundaryNormal_homotopic_normalCircle sign w hw a ha har)

/-- An admissible actual zero-count field has the same one-way comparison.
No comparison of framings or ambient isotopy is inferred. -/
theorem fieldBoundary_homotopic_correctedParallel (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b : Label n, ∀ z, dist z (FiniteKinkPorts.center b) ≤ GlobalSelfPlumbing.portRadius →
      f z = (w : Plane))
    (hfinite : (FiniteNormalPushOff.zeroSet n f).Finite)
    (hd : ∀ z ∈ FiniteNormalPushOff.zeroSet n f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ FiniteNormalPushOff.zeroSet n f, (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hcount : FiniteSignedCount.signedCount sign f w = 0)
    (a : ℝ) (ha : 0 < a) (har : a ≤ normalRadius) :
    (FinitePeripheralHomotopy.fieldBoundary sign f hf hb hn).Homotopic
      (correctedParallel sign (positivePoint normalRadius a ha har)) :=
  (FiniteCorrectedPushOff.fieldBoundary_homotopic_corrected sign f hf hb hn w hw hh hfinite
    hd hdet hcount).trans (boundaryParallel_homotopic_correctedParallel sign w hw a ha har)

end Poincare4D.FiniteCorrectedOuterMark
