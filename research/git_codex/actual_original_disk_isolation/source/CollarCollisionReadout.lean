import CollarReadout
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalDiskIsolation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}


theorem baselineCoordinate_box (room : NativeRoom A E W F N B)
    {z : ℂ} (hz : z∈sourcePatch room.delta) : baselineCoordinate z∈box room.delta := by
  change |(sourceReadout z).2-1/2|<room.delta ∧ |(0:ℝ)|<room.delta ∧
    |(sourceReadout z).1|<room.delta ∧ |(0:ℝ)|<room.delta
  exact ⟨hz.1,by simpa using room.positive,hz.2,by simpa using room.positive⟩

theorem sourceReadout_injective : Injective sourceReadout := by
  intro z w he
  apply planeCoordinates.injective
  rw [←sourceReadout_source z,←sourceReadout_source w,he]

theorem baselineCoordinate_injective : Injective baselineCoordinate := by
  intro z w he
  apply sourceReadout_injective
  apply Prod.ext
  · simpa [baselineCoordinate] using congrArg (fun q : ActualBoundaryTwistStrip.Four=>q 2) he
  · simpa [baselineCoordinate] using congrArg (fun q : ActualBoundaryTwistStrip.Four=>q 0) he

/-- Only the internally chosen original source collar is embedded by this readout. -/
theorem original_beta_collar_injective (room : NativeRoom A E W F N B) :
    InjOn B.beta (sourcePatch room.delta) := by
  intro z hz w hw he
  obtain ⟨_,_,_,_,_,hzr⟩ := (collarReadout_holds room).2.2 z hz
  obtain ⟨_,_,_,_,_,hwr⟩ := (collarReadout_holds room).2.2 w hw
  apply baselineCoordinate_injective
  rw [←hzr,←hwr,he]

/-- All remaining original collar collisions reduce to literal native coordinates. -/
theorem collar_collision_iff (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (sg : Bool) (q : ActualBoundaryTwistStrip.Plane) (hq : q∈V)
    (z : ℂ) (hz : z∈sourcePatch room.delta) :
    nativePatch room τ ε sg q=B.beta z ↔
      affine τ ε (patch sg q)=baselineCoordinate z := by
  obtain ⟨_,_,hsrc,hbeta,_,_⟩ := (collarReadout_holds room).2.2 z hz
  have hpatch := (hf.2.2.2.2.1 q hq).2 sg
  constructor
  · intro he
    exact room.chart.injOn hpatch hsrc (he.trans hbeta)
  · intro he
    change room.chart (affine τ ε (patch sg q))=_
    rw [he,←hbeta]
end Poincare4D.ActualOriginalDiskIsolation
