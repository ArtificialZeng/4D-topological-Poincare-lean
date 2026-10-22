import ActualHomotopyZeroExtension

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualHomotopyZeroExtension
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


open ActualPrescribedFramingConsumerSpec

open ActualZeroFramingNextSpec ActualSmoothPrescribedBoundaryGerm
open ActualSmoothNormalTrivialization

open ActualMiddleGermNextSpec

/-- Concrete original-G consumer: ACTUALLY obtain the sealed smooth prescribed
germ and its real homotopy, transfer ORIGINAL zero, and retain the literal
original corner/middle classes in the final full-lens normal section. -/
theorem original_G_prescribed_zero_extension
    (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))
    (hz : integerWinding D'.loop=0) :
    ∃ Ω : Set ℂ,IsOpen Ω ∧ complexLens⊆Ω ∧
      ∃ v : ∀ z : ℂ,TangentSpace JFour (B'.beta z),
        ContMDiffOn IPlane JFour.tangent ∞
          (fun z => (⟨B'.beta z,v z⟩ : TangentBundle JFour X)) Ω ∧
        (∀ z∈Ω,(Submodule.Quotient.mk (v z) : DiskNormalQuotient B'.beta z)≠0) ∧
        ∀ p : Frontier,prescribedAnchor E p →
          (Submodule.Quotient.mk (v (frontierBase p)) : DiskNormalQuotient B'.beta (frontierBase p))=
            Submodule.Quotient.mk (transportedPrescribedLift B B' theta p) := by
  obtain ⟨Ug,hUg,hfront,u,hu,hun,H,hH,hHn,h0,h1,hA⟩ :=
    ActualSmoothPrescribedBoundaryGerm.smoothPrescribedBoundaryGermTarget_holds
      B B' theta room τ ε sg U V G e he D'
  have h0c : ∀ w : Circle,H 0 (circleFrontier e he w)=(insertedSigma G e he).value w :=
    fun w => h0 (circleFrontier e he w)
  have hfixed : ∀ p∈{p : Frontier | prescribedAnchor E p},∀ t : unitInterval,H t p=H 0 p := by
    intro p hp t
    exact (hA p hp t).trans (h0 p).symm
  obtain ⟨Ω,hΩ,hK,v,hv,hvn,Vg,hVg,hfrontVg,hVU,hEq,hanchors⟩ :=
    anchoredHomotopyZeroExtensionTarget_holds X B'.beta B'.smooth e he
      (insertedSigma G e he) D' u Ug hUg hfront hu hun H hH hHn h0c h1 hz
      {p : Frontier | prescribedAnchor E p} hfixed
  exact ⟨Ω,hΩ,hK,v,hv,hvn,fun p hp => (hanchors p hp).trans (h0 p)⟩

end Poincare4D.ActualHomotopyZeroExtension
