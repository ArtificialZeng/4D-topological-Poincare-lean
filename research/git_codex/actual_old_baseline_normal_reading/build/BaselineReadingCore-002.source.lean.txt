import BaselineGeometry
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOldBaselineNormalReading
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger
open ActualGlobalBoundaryTwistInsertion ActualNormalQuotientBundle ActualImmersionNormalFrame ActualWholePatchQuotient
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality Bundle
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


variable {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
  {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {U : Set X}
  {V : Set ActualBoundaryTwistStrip.Plane}

theorem baselineValue_continuous
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta) : Continuous (baselineValue G e he D) := by
  have hb : Continuous (baselineBase G) :=
    ((sourceMap_smooth τ ε).continuous.comp continuous_subtype_val).subtype_mk _
  let inp : rectangle→TangentBundle sourceModel ActualBoundaryTwistStrip.Four :=
    fun q=>⟨affine τ ε (straightBaseline q.val), ε • ClosedBoundaryTwistPatch.e1⟩
  have hin : Continuous inp := by
    have hpair : Continuous (fun q : rectangle=>
        (affine τ ε (straightBaseline q.val), ε • ClosedBoundaryTwistPatch.e1)) :=
      (((affine_smooth τ ε).continuous.comp ActualNativeTwistFitting.baseline_smooth.continuous).comp
        continuous_subtype_val).prodMk continuous_const
    convert! (tangentBundleModelSpaceHomeomorph sourceModel).symm.continuous.comp hpair using 1
  have htan : Continuous (fun q=>tangentMap sourceModel JFour room.chart (inp q)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hx := baseline_chart_mem G q
    have hs := (room.smooth _ hx).contMDiffAt (room.chart.open_source.mem_nhds hx)
    exact (hs.continuousAt_tangentMap (by simp)).comp hin.continuousAt
  have hp : Continuous (fun q : rectangle=>
      (⟨baselineBase G q, baselinePush G q ClosedBoundaryTwistPatch.e1⟩ :
        NativePullback B.beta ActualWholeWhitneyBoundarySection.complexLens)) := by
    apply (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 4))
      (TangentSpace JFour) (fun z : ActualWholeWhitneyBoundarySection.complexLens=>B.beta z)).continuous_iff.mpr
    refine hb.prodMk ?_
    apply htan.congr
    intro q
    change (⟨room.chart (affine τ ε (straightBaseline q.val)),
        mfderiv sourceModel JFour room.chart (affine τ ε (straightBaseline q.val))
          (ε • ClosedBoundaryTwistPatch.e1)⟩ : TangentBundle JFour X)=
      ⟨B.beta (sourcePoint τ ε q.val), baselinePush G q ClosedBoundaryTwistPatch.e1⟩
    rw [baseline_point_eq G q]
    rfl
  have hquot := (nativeQuotient_continuous B.beta ActualWholeWhitneyBoundarySection.complexLens).comp hp
  exact (D.integer.diskCoordinates.continuousOn.comp_continuous hquot
    (fun q=>D.integer.diskCoordinates.mem_source.mpr (by rw [D.integer.disk_baseSet]; trivial))).snd

theorem baselineValue_nonzero
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta) (q : rectangle) : baselineValue G e he D q≠0 := by
  let _ := D.integer.disk_linear
  let E0 := D.integer.diskCoordinates.linearEquivAt ℝ (baselineBase G q)
    (by rw [D.integer.disk_baseSet]; trivial)
  have hval : baselineValue G e he D q=
      E0 (Submodule.Quotient.mk (baselinePush G q ClosedBoundaryTwistPatch.e1)) :=
    (Trivialization.linearEquivAt_apply (R:=ℝ) D.integer.diskCoordinates
      (baselineBase G q) (by rw [D.integer.disk_baseSet]; trivial) _).symm
  intro hz
  apply baseline_quotient_nonzero G q
  apply E0.injective
  exact hval.symm.trans (hz.trans (map_zero E0).symm)

/-- Every value is the OLD native quotient reading; the excluded zero has just
been proved from the original baseline germ, not assumed in the target. -/
def oldBaselineReading
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta) : C(rectangle,Punctured) :=
  ⟨fun q=>⟨baselineValue G e he D q,baselineValue_nonzero G e he D q⟩,
    (baselineValue_continuous G e he D).subtype_mk _⟩

theorem oldBaselineNormalReadingTarget_holds : oldBaselineNormalReadingTarget (W:=W) (F:=F) (N:=N) := by
  intro B B' theta room τ ε sg U V G e he D
  exact ⟨oldBaselineReading G e he D,fun _=>rfl⟩

end Poincare4D.ActualOldBaselineNormalReading
