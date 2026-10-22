import NormalizedOriginalCore
import NormalizedImageMarks

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualNormalizedOpenQuotient
open OriginalRawGenericWhitneyFilling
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


open ActualZeroDiskDoublePointPacket ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing
open ActualFinitePlumbingRooms ActualEndpointSignBridge ActualSphereCoorientationIndex
open ActualOriginalPrescribedPlumbingAssembly ActualPrescribedGlobalCollisionNextSpec
open ActualPrescribedGlobalCollisions ActualDoublePointNormalForm ActualEmbeddedNormalNeighborhood
open ActualOriginalGlobalPlumbingAssembly ActualPrescribedQuotientNextSpec ActualPrescribedOpenQuotient

theorem normalized_prescribed_open_quotient_raw :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d:ℂ→X) (_hd:ContMDiff IPlane JFour ∞ d) (S:Set ℂ) (_hS:IsCompact S)
    (_hi:∀z∈S,JFour.IsInteriorPoint (d z)) (O:Set ℂ)
    (u:∀z:ℂ,TangentSpace JFour (d z))
    (_hu:ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩:TangentBundle JFour X)) O)
    (Tn:PrescribedThickening d S O u) (P:IsolatedDoublePointPacket d S)
    (_hcenters:∀i:P.representatives,i.val.val.1∈interior S∧i.val.val.2∈interior S),
    ∃δ ρ:ℝ,0<δ∧0<ρ∧ρ<Tn.radius∧
      (∀i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S∧
        sourceClosedBall i.val.val.2 δ⊆interior S)∧
      ∃J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ,
      ∃Ω:Set ℂ,IsOpen Ω∧S⊆Ω∧Ω⊆Tn.omega∧
      ∃r:ℝ,0<r∧r<ρ∧normalizedSameJOutput Tn P J Ω r := normalizedPrescribedOpenQuotientTarget_holds

theorem compatible_normalized_original_raw :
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
        (∃ Pd : ZeroDiskPacketData B theta e he Dold room Ui τ ε m Z,
          SameDiskNormalizedOpenQuotientOutput B theta e he Dold room Ui τ ε m Z Pd) ∧
        OriginalGeometricBoundaryClass B Z.disk theta ∧
        (∀ w : Circle, (integerInsertedSigma Z.prescribed e he).value w =
          Submodule.Quotient.mk (originalCurveAtDisk (E:=E) Z.disk theta.sign (circleFrontier e he w)) ) ∧
        Nonempty (ZeroDiskPacketData B theta e he Dold room Ui τ ε m Z) := compatibleNormalizedOpenQuotientAssemblyTarget_holds

theorem native_signed_normalized_original_raw :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N),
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
      ∀ (η₀ η₁ : ℝ → CellBoundary 3) (t₀ t₁ : ℝ),
      ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ η₀ →
      ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ η₁ →
      Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η₀ t₀) →
      Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η₁ t₁) →
      normalSlice O T a (η₀ t₀) = p.val.val →
      normalSlice O T a (η₁ t₁) = (mate p.val).val →
      actualCoorientedArcIndex O T Q S a η₀ t₀ +
        actualCoorientedArcIndex O T Q S a η₁ t₁ = 0 →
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
        (∃ Pd : ZeroDiskPacketData B theta e he Dold room Ui τ ε m Z,
          SameDiskNormalizedOpenQuotientOutput B theta e he Dold room Ui τ ε m Z Pd) ∧
        OriginalGeometricBoundaryClass B Z.disk theta ∧
        ∀ w : Circle, (integerInsertedSigma Z.prescribed e he).value w =
          Submodule.Quotient.mk (originalCurveAtDisk (E:=E) Z.disk theta.sign (circleFrontier e he w)) := nativeSignedNormalizedOpenQuotientAssemblyTarget_holds

end Poincare4D.ActualNormalizedOpenQuotient
