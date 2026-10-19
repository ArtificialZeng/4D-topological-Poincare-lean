import Poincare4D.ActualChartRead
import Poincare4D.FiniteSignedCount

/-! Actual inverse coordinates of the finite normal graph and core at a
normal zero. The surface maps are literal global extensions of the actual
source-disk maps; only their genuine interior germs are differentiated. -/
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

def diskPoint (n : ℕ) (z : Plane) : SourceDisk n := by
  classical
  exact if hz : z ∈ closedBall (0 : Plane) (outerRadius n) then ⟨z, hz⟩ else
    ⟨0, mem_closedBall_self (FiniteKinkPorts.outerRadius_pos n).le⟩

theorem diskPoint_eq (n : ℕ) (z : Plane) (hz : z ∈ closedBall (0 : Plane) (outerRadius n)) :
    diskPoint n z = ⟨z, hz⟩ := by
  classical
  simp only [diskPoint, dite_eq_left hz]

theorem continuousAt_diskPoint (n : ℕ) (z : Plane) (hz : ‖z‖ < outerRadius n) :
    ContinuousAt (diskPoint n) z := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  apply continuousAt_id.congr_of_eventuallyEq
  filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hz)] with v hv
  exact congrArg Subtype.val (diskPoint_eq n v hv)

def fieldSurface (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) :
    Plane → FiniteKinkPlumbing.Space sign := fieldPush sign f hf hb ∘ diskPoint n

def coreSurface (sign : Fin n → Bool) : Plane → FiniteKinkPlumbing.Space sign :=
  coreDisk sign ∘ diskPoint n

theorem continuousAt_fieldSurface (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (z : Plane) (hz : ‖z‖ < outerRadius n) :
    ContinuousAt (fieldSurface sign f hf hb) z :=
  (fieldPush sign f hf hb).continuous.continuousAt.comp (continuousAt_diskPoint n z hz)

theorem continuousAt_coreSurface (sign : Fin n → Bool) (z : Plane)
    (hz : ‖z‖ < outerRadius n) : ContinuousAt (coreSurface sign) z :=
  (coreDisk sign).continuous.continuousAt.comp (continuousAt_diskPoint n z hz)

theorem zero_surface_values (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ v, dist v (FiniteKinkPorts.center a) ≤ portRadius → f v = (w : Plane))
    (z : zeroSet n f) :
    fieldSurface sign f hf hb z = zeroImage sign f z ∧
      coreSurface sign z = zeroImage sign f z := by
  have he : diskPoint n z = zeroSource f z := diskPoint_eq n z z.property.1
  constructor
  · change fieldPush sign f hf hb (diskPoint n z) = coreDisk sign (zeroSource f z)
    rw [he]
    exact (fieldPush_eq_core_iff sign f hf hb w hw hh _ _).mpr (Or.inl ⟨rfl, z.property.2⟩)
  · change coreDisk sign (diskPoint n z) = coreDisk sign (zeroSource f z)
    rw [he]

theorem zero_coordinate_germs (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ v, dist v (FiniteKinkPorts.center a) ≤ portRadius → f v = (w : Plane))
    (hboundary : ∀ v, ‖v‖ = outerRadius n → f v ≠ 0) (z : zeroSet n f) :
    (coordinateRead sign .outside ∘ fieldSurface sign f hf hb) =ᶠ[𝓝 (z : Plane)]
        FiniteNormalGerms.graph f ∧
      (coordinateRead sign .outside ∘ coreSurface sign) =ᶠ[𝓝 (z : Plane)]
        PlumbingPushOffLocalSigns.leftPushOff 0 := by
  obtain ⟨ε, hε, hs, hgerms⟩ :=
    FiniteNormalGerms.exists_zero_outside_germs sign f hf hb w hw hh hboundary z
  have he (v : Plane) (hv : v ∈ ball (z : Plane) ε) :
      diskPoint n v = FiniteNormalGerms.sourceChart z ε hs ⟨v, hv⟩ :=
    diskPoint_eq n v (hs hv)
  constructor
  · filter_upwards [Metric.ball_mem_nhds (z : Plane) hε] with v hv
    obtain ⟨hgraph, hcore, hpush, _⟩ := hgerms ⟨v, hv⟩
    change coordinateRead sign .outside (fieldPush sign f hf hb (diskPoint n v)) = _
    rw [he v hv, hpush]
    exact coordinateRead_chartMap sign .outside ⟨FiniteNormalGerms.graph f v, hgraph⟩
  · filter_upwards [Metric.ball_mem_nhds (z : Plane) hε] with v hv
    obtain ⟨hgraph, hcore, _, hpush⟩ := hgerms ⟨v, hv⟩
    change coordinateRead sign .outside (coreDisk sign (diskPoint n v)) = _
    rw [he v hv, hpush]
    exact coordinateRead_chartMap sign .outside ⟨((v : Plane), 0), hcore⟩

theorem zero_mem_outside_chart (sign : Fin n → Bool) (f : Plane → Plane)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ v, dist v (FiniteKinkPorts.center a) ≤ portRadius → f v = (w : Plane))
    (hboundary : ∀ v, ‖v‖ = outerRadius n → f v ≠ 0) (z : zeroSet n f) :
    zeroImage sign f z ∈ range (chartMap sign .outside) := by
  have hc : ((z : Plane), (0 : Plane)) ∈ FiniteNormalGerms.outsideSource n := by
    simpa only [FiniteNormalGerms.graph, z.property.2] using
      FiniteNormalGerms.zero_graph_mem_outsideSource f w hw hh hboundary z
  exact ⟨⟨((z : Plane), 0), hc⟩,
    (FiniteNormalGerms.core_outsideChart sign (zeroSource f z) hc).symm⟩

/-- Every chart that actually contains this zero reads the two genuine
surfaces with exactly the native determinant sign used in the count. -/
theorem zero_read_sign_eq_count (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ v, dist v (FiniteKinkPorts.center a) ≤ portRadius → f v = (w : Plane))
    (hboundary : ∀ v, ‖v‖ = outerRadius n → f v ≠ 0) (z : zeroSet n f)
    (hd : DifferentiableAt ℝ f (z : Plane)) (j : ChartIndex n)
    (hj : zeroImage sign f z ∈ range (chartMap sign j)) :
    (SignType.sign (derivativeFrame
      (coordinateRead sign j ∘ fieldSurface sign f hf hb)
      (coordinateRead sign j ∘ coreSurface sign) z z).toLinearMap.det : ℤ) =
        FiniteSignedCount.pointSign sign f w (zeroImage sign f z) := by
  obtain ⟨hu, hv⟩ := zero_surface_values sign f hf hb w hw hh z
  obtain ⟨hgu, hgv⟩ := zero_coordinate_germs sign f hf hb w hw hh hboundary z
  have hF := (FiniteNormalGerms.hasFDerivAt_graph f z hd).congr_of_eventuallyEq hgu
  have hG := (PlumbingPushOffLocalSigns.hasFDerivAt_leftPushOff 0 z).congr_of_eventuallyEq hgv
  have hz := zero_norm_lt f hboundary z
  have hInv := actual_coordinateRead_frame_invariance sign .outside j
    (fieldSurface sign f hf hb) (coreSurface sign) z z
    (continuousAt_fieldSurface sign f hf hb z hz) (continuousAt_coreSurface sign z hz)
    (hu.trans hv.symm) (hu ▸ zero_mem_outside_chart sign f w hw hh hboundary z)
    (hu ▸ hj) _ _ hF hG
  rw [hInv.2]
  have he : derivativeFrame (coordinateRead sign .outside ∘ fieldSurface sign f hf hb)
      (coordinateRead sign .outside ∘ coreSurface sign) z z =
        FiniteSignedCount.pointFrame sign f w (Sum.inl z) := by
    simp only [derivativeFrame, hF.fderiv, hG.fderiv, FiniteSignedCount.pointFrame,
      FiniteNormalGerms.outsideDerivativeFrame, (FiniteNormalGerms.hasFDerivAt_graph f z hd).fderiv,
      PlumbingPushOffLocalSigns.fderiv_leftPushOff]
  rw [he]
  exact (FiniteSignedCount.pointSign_point sign f hf hb w hw hh (Sum.inl z)).symm

end Poincare4D.FiniteChartSignInvariance
