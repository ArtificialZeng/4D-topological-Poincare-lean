import IsolationTarget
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


theorem sourceReadout_source (z : ℂ) : lowerRibbonSource (sourceReadout z)=planeCoordinates z :=
  lowerRibbonSource.apply_symm_apply _
@[simp] theorem sourceReadout_original (q : ActualBoundaryTwistStrip.Plane) :
    sourceReadout (planeCoordinates.symm (lowerRibbonSource q))=q := by
  simp [sourceReadout]

theorem sourceReadout_p0 : sourceReadout p0=(0,1/2) := by
  unfold sourceReadout p0
  rw [planeCoordinates.apply_symm_apply,←(ribbon_sources_edge (1/2)).1,
    lowerRibbonSource.symm_apply_apply]

theorem sourcePatch_open (d : ℝ) : IsOpen (sourcePatch d) := by
  have hc : Continuous sourceReadout := lowerRibbonSource.symm.continuous.comp planeCoordinates.continuous
  have h1 : Continuous (fun z : ℂ=>|(sourceReadout z).2-1/2|) := by fun_prop
  have h2 : Continuous (fun z : ℂ=>|(sourceReadout z).1|) := by fun_prop
  simpa only [sourcePatch,Set.ofPred_and] using
    (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

theorem sourcePatch_p0 {d : ℝ} (hd : 0<d) : p0∈sourcePatch d := by
  simp [sourcePatch,sourceReadout_p0,hd]

theorem collarReadout_holds (room : NativeRoom A E W F N B) : collarReadout room := by
  refine ⟨sourcePatch_open _,sourcePatch_p0 room.positive,?_⟩
  intro z hz
  change |(sourceReadout z).2-1/2|<room.delta ∧ |(sourceReadout z).1|<room.delta at hz
  obtain ⟨hk,hm,hval⟩ := room.baseline _ _ hz.1 hz.2
  have hsource := sourceReadout_source z
  rw [hsource] at hk hm
  have hcoord : planeCoordinates.symm (lowerRibbonSource (sourceReadout z))=z := by rw [hsource]; simp
  change room.chart (baselineCoordinate z)=_ at hval
  rw [hcoord] at hval
  have hsrc : baselineCoordinate z∈room.chart.source := by
    apply room.source_box
    change |(sourceReadout z).2-1/2|<room.delta ∧ |(0:ℝ)|<room.delta ∧
      |(sourceReadout z).1|<room.delta ∧ |(0:ℝ)|<room.delta
    exact ⟨hz.1,by simpa using room.positive,hz.2,by simpa using room.positive⟩
  refine ⟨hk,hm,hsrc,hval.symm,?_,?_⟩
  · rw [←hval]; exact room.chart.map_source hsrc
  · rw [←hval]; exact room.chart.left_inv hsrc
end Poincare4D.ActualOriginalDiskIsolation
