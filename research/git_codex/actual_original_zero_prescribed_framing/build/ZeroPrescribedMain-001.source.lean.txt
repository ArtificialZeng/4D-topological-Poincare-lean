import ZeroFrequencyChoice
import IntegerEulerMain
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalZeroPrescribedFraming
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec ActualIntegerGlobalInsertionSpec

open ActualIntegerPrescribedSection ActualGeneralRelativeMatching
open ActualIntegerUniformFitting ActualIntegerNativeRatioTraces
open ActualIntegerNativeQuotientTransition ActualIntegerCommonOrientation
open ActualOriginalDiskIsolation EndpointFlatTwistStrip

open ActualIntegerOriginalEuler

/-- One internally chosen original-room integer correction kills the actual
prescribed obstruction, and produces its continuous nonzero quotient extension. -/
theorem originalZeroPrescribedFramingTarget_holds : originalZeroPrescribedFramingTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B theta hlit e he Dold U hU hc
  obtain ⟨room,Ui,τ,ε,hcenter,hread,hUi,hp,hsub,hdis,h0,h1,ht,hder,heps,hall⟩ :=
    originalUniformInsertionTarget_holds X r s O T Q S a b A γL γR E W F N B U hU hc
  have hJ : ∀ m:ℤ,Nonempty (MatchedInsertion B theta e he Dold room Ui τ ε m) := by
    intro m
    obtain ⟨η,V,D,Vg,hf,hi⟩ := hall m
    exact matchedInsertion_exists theta hlit e he Dold room hf hi
  let J := fun m:ℤ => Classical.choice (hJ m)
  obtain ⟨m,hm⟩ := cancelling_frequency J
  let G : Input (J m).disk theta room τ ε (J m).eta m Ui
      (J m).V (J m).domain (J m).Vg :=
    ⟨(J m).fitting,(J m).insertion,(J m).same_map,hlit⟩
  have hw := integerOriginalEulerTarget_holds (J m).disk theta room τ ε (J m).eta m Ui
    (J m).V (J m).domain (J m).Vg G (by linarith) (by linarith)
    e he Dold (integerInsertedSigma (J m).prescribed e he) (fun _=>rfl)
    (J m).integer (J m).matching
  change integerWinding (J m).integer.loop=
    integerWinding Dold.integer.loop+matchedSign (J m)*m at hw
  have hz : integerWinding (J m).integer.loop=0 := hw.trans hm
  exact ⟨room,Ui,τ,ε,hcenter,hread,hUi,hp,hsub,hdis,h0,h1,ht,hder,heps,hall,
    m,actual_whole_extension_of_zero (J m) hz⟩

#print axioms originalZeroPrescribedFramingTarget_holds
end Poincare4D.ActualOriginalZeroPrescribedFraming
