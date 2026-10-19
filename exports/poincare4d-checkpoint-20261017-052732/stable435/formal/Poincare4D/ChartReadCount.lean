import Poincare4D.ActualCrossRead

/-! Read every actual intersection using any containing chart of the proved
complete physical interior atlas. The sum of these real inverse-coordinate
derivative signs is the actual finite signed count. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteChartSignInvariance
open Set Metric Topology
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkPorts (Label outerRadius)
open FiniteNormalPushOff FiniteOrientationTransitions
open PlumbingFrameTransport (derivativeFrame)
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid
variable {n : ℕ}

def firstSurface (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) :
    FiniteSignedCount.Index n f → Plane → FiniteKinkPlumbing.Space sign
  | Sum.inl _ => fieldSurface sign f hf hb
  | Sum.inr a => holeFieldSurface sign f hf hb a

def secondSurface (sign : Fin n → Bool) (f : Plane → Plane) :
    FiniteSignedCount.Index n f → Plane → FiniteKinkPlumbing.Space sign
  | Sum.inl _ => coreSurface sign
  | Sum.inr a => holeCoreSurface sign (a.1, !a.2)

def firstParameter (f : Plane → Plane) : FiniteSignedCount.Index n f → Plane
  | Sum.inl z => z
  | Sum.inr _ => 0

def secondParameter (sign : Fin n → Bool) (f : Plane → Plane) (w : NormalDisk) :
    FiniteSignedCount.Index n f → Plane
  | Sum.inl z => z
  | Sum.inr a => KinkyPlumbing.planeTwist (sign a.1) (w : Plane)

def readFrame (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (j : ChartIndex n) (p : FiniteSignedCount.Index n f) : Ambient →L[ℝ] Ambient :=
  derivativeFrame (coordinateRead sign j ∘ firstSurface sign f hf hb p)
    (coordinateRead sign j ∘ secondSurface sign f p)
    (firstParameter f p) (secondParameter sign f w p)

theorem readFrame_sign_eq_pointSign (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hboundary : ∀ z, ‖z‖ = outerRadius n → f z ≠ 0)
    (hd : ∀ z ∈ zeroSet n f, DifferentiableAt ℝ f z)
    (j : ChartIndex n) (p : FiniteSignedCount.Index n f)
    (hj : FiniteSignedCount.point sign f w p ∈ range (chartMap sign j)) :
    (SignType.sign (readFrame sign f hf hb w j p).toLinearMap.det : ℤ) =
      FiniteSignedCount.pointSign sign f w (FiniteSignedCount.point sign f w p) := by
  cases p with
  | inl z => exact zero_read_sign_eq_count sign f hf hb w hw hh hboundary z (hd z z.property) j hj
  | inr a => exact crossing_read_sign_eq_count sign f hf hb w hw hh a j hj

/-- A containing chart exists for every parameter, including all actual
crossings. The zero-kink and empty-intersection cases need no exception. -/
theorem exists_containing_chart (sign : Fin n → Bool) (f : Plane → Plane)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hboundary : ∀ z, ‖z‖ = outerRadius n → f z ≠ 0)
    (p : FiniteSignedCount.Index n f) :
    ∃ j : ChartIndex n, FiniteSignedCount.point sign f w p ∈ range (chartMap sign j) := by
  cases p with
  | inl z => exact ⟨.outside, zero_mem_outside_chart sign f w hw hh hboundary z⟩
  | inr a => exact ⟨.localPiece a.1, FiniteNormalGerms.crossing_in_open_chart sign a w⟩

theorem signedCount_eq_chartRead_sum (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hboundary : ∀ z, ‖z‖ = outerRadius n → f z ≠ 0)
    (hd : ∀ z ∈ zeroSet n f, DifferentiableAt ℝ f z)
    (j : FiniteSignedCount.Index n f → ChartIndex n)
    (hj : ∀ p, FiniteSignedCount.point sign f w p ∈ range (chartMap sign (j p))) :
    FiniteSignedCount.signedCount sign f w =
      ∑ᶠ p : FiniteSignedCount.Index n f,
        (SignType.sign (readFrame sign f hf hb w (j p) p).toLinearMap.det : ℤ) := by
  rw [FiniteSignedCount.signedCount_eq_parameter_sum sign f hf hb w hw hh]
  apply finsum_congr
  intro p
  exact (FiniteSignedCount.pointSign_point sign f hf hb w hw hh p).symm.trans
    (readFrame_sign_eq_pointSign sign f hf hb w hw hh hboundary hd (j p) p (hj p)).symm

/-- The native-sign sum of actual inverse-coordinate derivatives, for any
choice of containing physical chart at each point, has the computed value. -/
theorem chartRead_sum_eq_normalIndex (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hboundary : ∀ z, ‖z‖ = outerRadius n → f z ≠ 0)
    (hfinite : (zeroSet n f).Finite)
    (hd : ∀ z ∈ zeroSet n f, DifferentiableAt ℝ f z)
    (j : FiniteSignedCount.Index n f → ChartIndex n)
    (hj : ∀ p, FiniteSignedCount.point sign f w p ∈ range (chartMap sign (j p))) :
    (∑ᶠ p : FiniteSignedCount.Index n f,
      (SignType.sign (readFrame sign f hf hb w (j p) p).toLinearMap.det : ℤ)) =
        ComplexNormalIndex.normalIndex (outerRadius n) f +
          2 * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1) := by
  rw [← signedCount_eq_chartRead_sum sign f hf hb w hw hh hboundary hd j hj]
  exact FiniteSignedCount.signedCount_eq_normalIndex sign f hf hb w hw hh hfinite hd

end Poincare4D.FiniteChartSignInvariance
