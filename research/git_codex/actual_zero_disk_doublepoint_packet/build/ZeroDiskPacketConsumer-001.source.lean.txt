import ZeroDiskPacketCore
import ZeroDiskPacketOriginal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualZeroDiskDoublePointPacket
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


open ActualOriginalZeroPrescribedFraming ActualIntegerPostInsertionLedger ActualIntegerLedgerNextSpec
open ActualIntegerWholeCollar ActualGlobalBoundaryTwistInsertion
open CleanSphereArcs SmoothDisjointSphereArcs SmoothSignedWhitneyBoundaries SignedWhitneyFillings


open ActualZeroCorrectionLedger ActualPrescribedThickeningNextSpec ActualPrescribedNormalThickening ActualIntegerBoundaryClass

open OriginalRawGenericWhitneyFilling ActualFiniteTripleExclusion ActualOriginalPrescribedThickeningAssembly

theorem zero_disk_packet_expanded_raw_consumer :
  ∀ (B : ProtectedGenericDisk W.collar F N) (theta : WholeBoundarySection B)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ)
    (Z : ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m),
    integerPostInsertionLedger room τ ε m Z.disk.beta →
    Nonempty (ZeroDiskPacketData B theta e he Dold room Ui τ ε m Z) := by
  exact zeroDiskDoublePointPacketTarget_holds

theorem original_prescribed_packet_expanded_raw_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N)
    (theta : WholeBoundarySection B), LiteralTheta theta →
    ∀ (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
      (Dold : WholeBoundaryIntegerData B e he theta)
      (f g : C(CleanSphereArcs.SphereTwo,X))
      (mate : ActualIntersection f g ≃ ActualIntersection f g)
      (sign : ActualIntersection f g→ℤ)
      (P : PositiveIndex sign→LiftedSmoothPair JFour f g)
      (Dfamily : PositiveIndex sign→C(ClosedDisk,X)),
      SignedFamilyGeometry f g mate sign (fun p=>(P p).smooth.pair) Dfamily →
      ∀ p : PositiveIndex sign,
      A.arcs.leftExtension=(P p).smooth.leftExtension →
      A.arcs.rightExtension=(P p).smooth.rightExtension →
      (∀ u,g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) → ∀ U : Set X,
    IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ),
      room.chart ActualNativeTwistRoom.center=B.beta p0 ∧ collarReadout room ∧
      IsOpen Ui ∧ B.beta p0∈Ui ∧ Ui⊆U ∧
      Disjoint Ui (B.beta '' (ActualWholeWhitneyBoundarySection.complexLens \ sourcePatch room.delta)) ∧
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧ 0<ε ∧
      (∀ n:ℤ,∃ (η:ℝ) (V D Vg:Set ActualBoundaryTwistStrip.Plane),
        multiFittingLaws room Ui τ ε n V ∧ multiInsertionLaws room Ui τ ε η n V D Vg) ∧
      Disjoint Ui (range (normalSlice Q S b)) ∧
      ∃ (m:ℤ) (Z : ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m),
        integerPostInsertionLedger room τ ε m Z.disk.beta ∧
        InjOn Z.disk.beta (planeCoordinates ⁻¹' frontier lens) ∧
        NativeIntegerOriginalSheetCrossings room τ ε m Z.disk.beta ∧
        (∃ C : WholeCollar O T Q S a b A,
          C.map=(fun z=>Z.disk.beta (planeCoordinates.symm z)) ∧
          (∀ z∈C.neighborhood,JFour.IsInteriorPoint (C.map z)) ∧
          (C.map =ᶠ[𝓝 ((0:ℝ),(0:ℝ))] W.collar.map) ∧
          (C.map =ᶠ[𝓝 ((1:ℝ),(0:ℝ))] W.collar.map)) ∧
        SameDiskPrescribedOutput B theta e he Dold room Ui τ ε m Z ∧
        OriginalGeometricBoundaryClass B Z.disk theta ∧
        (∀ w : Circle, (integerInsertedSigma Z.prescribed e he).value w =
          Submodule.Quotient.mk (originalCurveAtDisk (E:=E) Z.disk theta.sign (circleFrontier e he w))) ∧
        Nonempty (ZeroDiskPacketData B theta e he Dold room Ui τ ε m Z) := by
  exact originalPrescribedPacketAssemblyTarget_holds

/-- Neither endpoint of any actual selected pair is either ORIGINAL corner. -/
theorem zero_packet_corner_exclusions
    {B : ProtectedGenericDisk W.collar F N} {theta : WholeBoundarySection B}
    {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
    {Dold : WholeBoundaryIntegerData B e he theta}
    {room : NativeRoom A E W F N B} {Ui : Set X} {τ ε : ℝ} {m : ℤ}
    {Z : ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m}
    (P : ZeroDiskPacketData B theta e he Dold room Ui τ ε m Z) (i:P.points.representatives) :
    (i.val.val.1≠(frontierBase (lowerFrontier 0):ℂ) ∧
      i.val.val.1≠(frontierBase (lowerFrontier 1):ℂ)) ∧
    (i.val.val.2≠(frontierBase (lowerFrontier 0):ℂ) ∧
      i.val.val.2≠(frontierBase (lowerFrontier 1):ℂ)) := by
  have h0 : (frontierBase (lowerFrontier 0):ℂ)∈planeCoordinates ⁻¹' frontier lens := by
    simpa only [mem_preimage,frontierBase,planeCoordinates.apply_symm_apply] using (lowerFrontier 0).property
  have h1 : (frontierBase (lowerFrontier 1):ℂ)∈planeCoordinates ⁻¹' frontier lens := by
    simpa only [mem_preimage,frontierBase,planeCoordinates.apply_symm_apply] using (lowerFrontier 1).property
  exact ⟨⟨fun h=>(P.centers_not_frontier i).1 (h ▸ h0),
    fun h=>(P.centers_not_frontier i).1 (h ▸ h1)⟩,
    ⟨fun h=>(P.centers_not_frontier i).2 (h ▸ h0),
    fun h=>(P.centers_not_frontier i).2 (h ▸ h1)⟩⟩

#print axioms zero_disk_packet_expanded_raw_consumer
#print axioms original_prescribed_packet_expanded_raw_consumer
#print axioms zero_packet_corner_exclusions
end Poincare4D.ActualZeroDiskDoublePointPacket
