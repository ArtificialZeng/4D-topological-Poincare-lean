import LiteralBoundaryCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualLiteralBoundaryProducer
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


open ActualOriginalPrescribedThickeningAssembly

theorem original_AD_literal_boundary_integer
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (D : C(ClosedDisk,X))
    (hD : ∀ u : Circle, D ⟨u.val,sphere_subset_closedBall u.property⟩=circleMap A.arcs.pair u) :
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E),
      RichBoundaryGeometry W ∧ ∃ e : Lens ≃ₜ ClosedDisk,
      ∃ he : BoundaryComparison e,
      ∃ F : C(Lens,X),
      (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
      (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) ∧
      ∃ N : Set WholeWhitneyCollar.Plane,
      IsOpen N ∧ frontier lens ⊆ N ∧ N ⊆ W.collar.neighborhood ∧
      (∀ z : Lens, z.val∈N → F z=W.collar.map z.val) ∧
      ∃ B : ProtectedGenericDisk W.collar F N,
      FinalBoundaryGeometry B ∧ TenSameBetaIdentities B ∧
      ((forwardNormalDeterminant E (endpointRoom E/2) *
          forwardNormalDeterminant E (1-endpointRoom E/2) < 0) →
        ∃ theta : WholeBoundarySection B, LiteralTheta theta ∧ Nonempty (WholeBoundaryIntegerData B e he theta)) := by
  obtain ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,hfinal,hten⟩ :=
    expanded_original_same_beta_consumer X r s O T Q S a b A D hD
  refine ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,hfinal,hten,?_⟩
  intro hsign
  exact literalBoundaryProducerTarget_holds X r s O T Q S a b A γL γR E W F N B e he
    ((endpointCompatibility_iff_forward_product W).mpr hsign)

theorem original_compatible_prescribed_raw_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N), EndpointCompatibility E →
    ∀ (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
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
    ∃ theta : WholeBoundarySection B, LiteralTheta theta ∧
      ∃ Dold : WholeBoundaryIntegerData B e he theta,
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
        ∀ w : Circle, (integerInsertedSigma Z.prescribed e he).value w =
          Submodule.Quotient.mk (originalCurveAtDisk (E:=E) Z.disk theta.sign (circleFrontier e he w))
 :=
  originalCompatiblePrescribedAssemblyTarget_holds

end Poincare4D.ActualLiteralBoundaryProducer
#print axioms Poincare4D.ActualLiteralBoundaryProducer.original_AD_literal_boundary_integer
#print axioms Poincare4D.ActualLiteralBoundaryProducer.original_compatible_prescribed_raw_consumer
