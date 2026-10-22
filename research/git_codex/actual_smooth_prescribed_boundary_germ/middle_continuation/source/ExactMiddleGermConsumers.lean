import ActualSmoothBoundaryGerm

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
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

theorem exact_raw_middleCurveCoefficientTarget :
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)),
    ∀ side : Bool,
      ContMDiffOn 𝓘(ℝ,ℝ) IPlane ∞
        (middleCurveCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side)
        (Ioo (0:ℝ) 1) ∧
      ∀ t : unitInterval, endpointRoom E ≤ (t:ℝ) → (t:ℝ) ≤ 1-endpointRoom E →
        middleCurveCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side t =
          prescribedCoefficient G D' (physicalEdge side t) :=
  middleCurveCoefficientTarget_holds

theorem exact_raw_middleScalarStripTarget :
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)),
    ∀ side : Bool, ∃ O : Set ℂ, IsOpen O ∧
      (∀ t : unitInterval, endpointRoom E ≤ (t:ℝ) → (t:ℝ) ≤ 1-endpointRoom E →
        edgeSource side t ∈ O) ∧
      ContMDiffOn IPlane IPlane ∞
        (middleStripCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side) O ∧
      ∀ t : unitInterval, endpointRoom E ≤ (t:ℝ) → (t:ℝ) ≤ 1-endpointRoom E →
        middleStripCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side
          (frontierBase (physicalEdge side t)) =
            prescribedCoefficient G D' (physicalEdge side t) :=
  middleScalarStripTarget_holds

theorem exact_raw_allAnchorCoefficientGermTarget :
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)),
    ∃ O : Set ℂ, IsOpen O ∧
      (∀ p : Frontier, prescribedAnchor E p → (frontierBase p : ℂ) ∈ O) ∧
      ∃ g : ℂ→ℂ, ContMDiffOn IPlane IPlane ∞ g O ∧
        ∀ p : Frontier, prescribedAnchor E p →
          g (frontierBase p) = prescribedCoefficient G D' p :=
  allAnchorCoefficientGermTarget_holds

theorem exact_raw_smoothPrescribedBoundaryGermTarget :
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X := X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)),
    ∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ p : Frontier, (frontierBase p : ℂ) ∈ Ω) ∧
      ∃ u : ∀ z : ℂ, TangentSpace JFour (B'.beta z),
        ContMDiffOn IPlane JFour.tangent ∞
          (fun z => (⟨B'.beta z, u z⟩ : TangentBundle JFour X)) Ω ∧
        (∀ z ∈ Ω,
          (Submodule.Quotient.mk (u z) : DiskNormalQuotient B'.beta z) ≠ 0) ∧
        ∃ H : ∀ t : unitInterval, ∀ p : Frontier,
            DiskNormalQuotient B'.beta (frontierBase p),
          Continuous (fun q : unitInterval × Frontier =>
            (⟨frontierBase q.2, H q.1 q.2⟩ : NormalTotal B'.beta complexLens)) ∧
          (∀ t p, H t p ≠ 0) ∧
          (∀ p, H 0 p = Submodule.Quotient.mk
            (transportedPrescribedLift B B' theta p)) ∧
          (∀ p, H 1 p = Submodule.Quotient.mk (u (frontierBase p))) ∧
          (∀ p, prescribedAnchor E p → ∀ t,
            H t p = Submodule.Quotient.mk
              (transportedPrescribedLift B B' theta p)) :=
  smoothPrescribedBoundaryGermTarget_holds

end Poincare4D.ActualSmoothPrescribedBoundaryGerm
