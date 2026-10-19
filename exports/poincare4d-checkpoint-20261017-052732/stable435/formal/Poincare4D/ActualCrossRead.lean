import Poincare4D.ActualZeroRead

/-! Genuine inverse-coordinate germs of the actual two sheets at each
finite plumbing crossing, with the same affine derivatives as the count. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteChartSignInvariance
open Set Metric Topology Filter
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkPorts (Label outerRadius)
open FiniteKinkCore FiniteNormalPushOff FiniteOrientationTransitions
open PlumbingFrameTransport (derivativeFrame)
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid
variable {n : ℕ}

theorem norm_center_add_lt_outer (a : Label n) (z : Plane) (hz : ‖z‖ < portRadius) :
    ‖FiniteKinkPorts.center a + z‖ < outerRadius n := by
  have ht := norm_add_le (FiniteKinkPorts.center a) z
  have hc := FiniteKinkPorts.norm_center_le a
  norm_num [portRadius] at hz
  dsimp [outerRadius]
  linarith

theorem diskPoint_holeSourceChart (r : ℝ) (hr : r ≤ portRadius) (a : Label n)
    (v : ball (0 : Plane) r) :
    diskPoint n (FiniteKinkPorts.center a + v) = FiniteNormalGerms.holeSourceChart r hr a v :=
  diskPoint_eq n _ (FiniteNormalGerms.holeSourceChart r hr a v).property

def holeFieldSurface (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) (a : Label n) :
    Plane → FiniteKinkPlumbing.Space sign :=
  fieldSurface sign f hf hb ∘ (fun z => FiniteKinkPorts.center a + z)

def holeCoreSurface (sign : Fin n → Bool) (a : Label n) :
    Plane → FiniteKinkPlumbing.Space sign :=
  coreSurface sign ∘ (fun z => FiniteKinkPorts.center a + z)

theorem continuousAt_holeFieldSurface (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (a : Label n) (z : Plane) (hz : ‖z‖ < portRadius) :
    ContinuousAt (holeFieldSurface sign f hf hb a) z :=
  (continuousAt_fieldSurface sign f hf hb _ (norm_center_add_lt_outer a z hz)).comp
    (continuousAt_const.add continuousAt_id)

theorem continuousAt_holeCoreSurface (sign : Fin n → Bool) (a : Label n)
    (z : Plane) (hz : ‖z‖ < portRadius) :
    ContinuousAt (holeCoreSurface sign a) z :=
  (continuousAt_coreSurface sign _ (norm_center_add_lt_outer a z hz)).comp
    (continuousAt_const.add continuousAt_id)

theorem crossing_surface_values (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (a : Label n) :
    holeFieldSurface sign f hf hb a 0 = crossing sign w a ∧
      holeCoreSurface sign (a.1, !a.2) (KinkyPlumbing.planeTwist (sign a.1) (w : Plane)) =
        crossing sign w a := by
  have he : diskPoint n (FiniteKinkPorts.center a + 0) = sourceCenter a := by
    simpa only [add_zero, sourceCenter] using
      diskPoint_eq n (FiniteKinkPorts.center a) (sourceCenter a).property
  have hd : diskPoint n (FiniteKinkPorts.center (a.1, !a.2) +
      KinkyPlumbing.planeTwist (sign a.1) (w : Plane)) = displacedCorePoint sign (a.1, !a.2) w :=
    diskPoint_eq n _ (displacedCorePoint sign (a.1, !a.2) w).property
  constructor
  · change fieldPush sign f hf hb (diskPoint n (FiniteKinkPorts.center a + 0)) = _
    rw [he]
    exact FiniteNormalGerms.push_eq_constant_on_hole sign f hf hb w hh a _ (sourceCenter_mem_hole a)
  · change coreDisk sign (diskPoint n _) = _
    rw [hd]
    exact (pushOff_center_eq_core sign a w).symm

theorem crossing_coordinate_germs (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (a : Label n) :
    (coordinateRead sign (.localPiece a.1) ∘ holeFieldSurface sign f hf hb a) =ᶠ[𝓝 (0 : Plane)]
        GlobalPushOffCoordinates.affineSheet (sign a.1) a.2 w ∧
      (coordinateRead sign (.localPiece a.1) ∘ holeCoreSurface sign (a.1, !a.2))
        =ᶠ[𝓝 (KinkyPlumbing.planeTwist (sign a.1) (w : Plane))]
          GlobalPushOffCoordinates.affineSheet (sign a.1) (!a.2) 0 := by
  constructor
  · filter_upwards [Metric.ball_mem_nhds (0 : Plane) (by norm_num : 0 < normalRadius)] with v hv
    change coordinateRead sign (.localPiece a.1)
      (fieldPush sign f hf hb (diskPoint n (FiniteKinkPorts.center a + v))) = _
    rw [diskPoint_holeSourceChart normalRadius (by norm_num) a ⟨v, hv⟩,
      FiniteNormalGerms.push_holeSourceChart sign f hf hb w hh a ⟨v, hv⟩]
    exact coordinateRead_chartMap sign (.localPiece a.1) _
  · have hw : KinkyPlumbing.planeTwist (sign a.1) (w : Plane) ∈ ball (0 : Plane) portRadius := by
      rw [mem_ball_zero_iff, KinkyPlumbing.norm_planeTwist]
      exact (mem_closedBall_zero_iff.mp w.property).trans_lt (by norm_num : normalRadius < portRadius)
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    change coordinateRead sign (.localPiece a.1)
      (coreDisk sign (diskPoint n (FiniteKinkPorts.center (a.1, !a.2) + v))) = _
    rw [diskPoint_holeSourceChart portRadius le_rfl (a.1, !a.2) ⟨v, hv⟩,
      FiniteNormalGerms.core_holeSourceChart sign (a.1, !a.2) ⟨v, hv⟩]
    exact coordinateRead_chartMap sign (.localPiece a.1) _

theorem differentiableAt_affineSheet (negative b : Bool) (w z : Plane) :
    DifferentiableAt ℝ (GlobalPushOffCoordinates.affineSheet negative b w) z := by
  cases b
  · exact (PlumbingPushOffLocalSigns.hasFDerivAt_leftPushOff w z).differentiableAt
  · exact ((KinkyPlumbing.signedSwap negative).differentiableAt.comp z
      (PlumbingPushOffLocalSigns.hasFDerivAt_leftPushOff w z).differentiableAt)

/-- The true inverse-coordinate derivatives at a crossing retain exactly
the native determinant sign used by the actual image-point count. -/
theorem crossing_read_sign_eq_count (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (a : Label n) (j : ChartIndex n)
    (hj : crossing sign w a ∈ range (chartMap sign j)) :
    (SignType.sign (derivativeFrame
      (coordinateRead sign j ∘ holeFieldSurface sign f hf hb a)
      (coordinateRead sign j ∘ holeCoreSurface sign (a.1, !a.2))
      0 (KinkyPlumbing.planeTwist (sign a.1) (w : Plane))).toLinearMap.det : ℤ) =
        FiniteSignedCount.pointSign sign f w (crossing sign w a) := by
  obtain ⟨hu, hv⟩ := crossing_surface_values sign f hf hb w hh a
  obtain ⟨hgu, hgv⟩ := crossing_coordinate_germs sign f hf hb w hh a
  have hF := (differentiableAt_affineSheet (sign a.1) a.2 w 0).hasFDerivAt.congr_of_eventuallyEq hgu
  have hG := (differentiableAt_affineSheet (sign a.1) (!a.2) 0
    (KinkyPlumbing.planeTwist (sign a.1) (w : Plane))).hasFDerivAt.congr_of_eventuallyEq hgv
  have hz : ‖KinkyPlumbing.planeTwist (sign a.1) (w : Plane)‖ < portRadius := by
    rw [KinkyPlumbing.norm_planeTwist]
    exact (mem_closedBall_zero_iff.mp w.property).trans_lt (by norm_num : normalRadius < portRadius)
  have hInv := actual_coordinateRead_frame_invariance sign (.localPiece a.1) j
    (holeFieldSurface sign f hf hb a) (holeCoreSurface sign (a.1, !a.2))
    0 (KinkyPlumbing.planeTwist (sign a.1) (w : Plane))
    (continuousAt_holeFieldSurface sign f hf hb a 0 (by norm_num : ‖(0 : Plane)‖ < portRadius))
    (continuousAt_holeCoreSurface sign (a.1, !a.2) _ hz) (hu.trans hv.symm)
    (hu ▸ FiniteNormalGerms.crossing_in_open_chart sign a w) (hu ▸ hj) _ _ hF hG
  rw [hInv.2]
  have he : derivativeFrame
      (coordinateRead sign (.localPiece a.1) ∘ holeFieldSurface sign f hf hb a)
      (coordinateRead sign (.localPiece a.1) ∘ holeCoreSurface sign (a.1, !a.2))
      0 (KinkyPlumbing.planeTwist (sign a.1) (w : Plane)) =
        FiniteSignedCount.pointFrame sign f w (Sum.inr a) := by
    simp only [derivativeFrame, hF.fderiv, hG.fderiv, FiniteSignedCount.pointFrame,
      FiniteNormalGerms.intersectionFrame]
  rw [he]
  exact (FiniteSignedCount.pointSign_point sign f hf hb w hw hh (Sum.inr a)).symm

end Poincare4D.FiniteChartSignInvariance
