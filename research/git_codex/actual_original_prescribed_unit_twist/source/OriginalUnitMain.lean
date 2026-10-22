import OriginalUnitTarget
import RelativeMatchingMain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalPrescribedUnitTwist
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
open ActualOldBaselineNormalReading ActualNativeQuotientTransition
open ActualTwistWholeBoundaryIndex ActualLoopRatioWinding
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




open ActualNativeRatioTraceSpec ActualOldBaselineZeroWinding ActualNativePatchBoundaryIndex
open ActualPrescribedRelativeEulerAssembly ActualNativeBoundaryRatioTraces
theorem originalPrescribedUnitTwistTarget_holds :
    originalPrescribedUnitTwistTarget (B:=B) := by
  intro e he hcompat U hU hc
  obtain ⟨theta,room,τ,ε,η,χ,V,D,Vg,Bn,hlit,h0,h1,ht,hp,hf,hn,hg,hbeta,
      hil,hvgeq,hopen,hrect,hsub,hfg,hng,hgg,hG⟩ :=
    ActualRelativeTwistGeometry.geometryNeighborhoodTarget_holds (B:=B) e he hcompat U hU hc
  let G : ∀ sg,RelativeTwistGeometry B (Bn sg) theta room τ ε sg U Vg :=
    fun sg=>(hG sg).some
  refine ⟨theta,room,τ,ε,η,χ,V,D,Vg,Bn,hlit,hf,hg,hbeta,hil,hvgeq,G,?_,?_⟩
  · intro sg
    have hh : (fun sg=>(Bn sg).beta)=replacement room τ ε η D := funext hbeta
    have hchi : χ=negativeCutoff η := hil.2.1
    have hilNative : insertionLaws room τ ε η (negativeCutoff η) V D
        (replacement room τ ε η D) := by
      rw [←hchi,←hh]
      exact hil
    obtain ⟨C,hmap,hi,hc0,hc1⟩ :=
      ActualInsertedWholeCollar.insertedWholeCollarTarget_holds room U τ ε η V D hf hg hilNative sg
    refine ⟨C,?_,hi,hc0,hc1⟩
    simpa only [hbeta sg] using hmap
  · intro Dold k hk
    have hm : ∀ sg, ∃ Dnew : ActualIntegerFramingData (Bn sg).beta (Bn sg).smooth
        ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)
        (insertedSigma (G sg) e he),RelativeCoordinateAgreement (G sg) e he Dold Dnew := by
      intro sg
      exact ActualRelativeNormalMatching.actualRelativeMatchingTarget_holds
        B (Bn sg) theta room τ ε sg U Vg (G sg) e he Dold
    choose Dn hmatch using hm
    obtain ⟨sg,hw⟩ := actualUnitChoiceTarget_holds B Bn theta room τ ε U Vg G e he Dold
      Dn hmatch k hk
    exact ⟨sg,Dn sg,hmatch sg,hw⟩

#print axioms originalPrescribedUnitTwistTarget_holds
end Poincare4D.ActualOriginalPrescribedUnitTwist
