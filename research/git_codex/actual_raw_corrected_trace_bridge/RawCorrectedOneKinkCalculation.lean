import GeometricControlContract

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualRawCorrectedTraceBridge
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteCorrectedOuterMark
open GlobalPlumbingPushOff (NormalDisk)
open FramingInvariant

theorem correction_one (s : Bool) : correction (fun _ : Fin 1 => s) =
    if s then (2 : ℤ) else -2 := by
  cases s <;> norm_num [correction]

theorem correction_one_ne_zero (s : Bool) : correction (fun _ : Fin 1 => s) ≠ 0 := by
  rw [correction_one]
  cases s <;> norm_num

/-- Actual full normal-disk formula at n=1, for both original signs. -/
theorem one_marking_normal (s : Bool) (θ : loopCircle) (w : NormalDisk) :
    ((markingTwist (fun _ : Fin 1 => s)
      ((FiniteOuterCoordinates.circleCoordinate 1).symm θ, w)).2 : Plane) =
      ((FiniteOuterTorusTwist.phaseCoordinate θ) ^
        (if s then (2 : ℤ) else -2) : Circle) * (w : Plane) := by
  rw [markingTwist_normal_parameter, correction_one]

/-- The original center circle is unchanged, despite the nonzero outer twist. -/
theorem one_corrected_center (s : Bool)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius 1)) :
    correctedMark (fun _ : Fin 1 => s) (z, GlobalPlumbingCore.normalZero) =
      FiniteKinkPlumbing.outerMark (fun _ : Fin 1 => s) (z, GlobalPlumbingCore.normalZero) :=
  correctedMark_center _ z

/-- Genuine coordinate winding computation, not an ambient obstruction claim. -/
theorem one_normal_winding (s : Bool) (a : ℝ) (ha : 0 < a) (har : a ≤ normalRadius) :
    normalWinding (baseCircleLoop.map
      (normalCircle (fun _ : Fin 1 => s)
        (positivePoint normalRadius a ha har)).continuous) =
      if s then (2 : ℤ) else -2 := by
  rw [normalCircle_winding_positive, correction_one]

/-- Whole child trace, including normal disk and rim, is solved explicitly. -/
theorem child_leg {q : ℕ} (t : Fin q → Bool) (z : FiniteKinkPorts.OuterTorus q) :
    FiniteKinkPlumbing.outerMark t z =
      correctedMark t ((markingTwist t).symm z) := by
  change FiniteKinkPlumbing.outerMark t z =
    FiniteKinkPlumbing.outerMark t (markingTwist t ((markingTwist t).symm z))
  rw [Homeomorph.apply_symm_apply]

end Poincare4D.ActualRawCorrectedTraceBridge
