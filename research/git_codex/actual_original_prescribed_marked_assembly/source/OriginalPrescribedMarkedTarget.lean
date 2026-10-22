import OriginalSignedGlobalCore
import NormalizedCompatibleGiven
import PrescribedMarkedCoreTarget
import SelectedTriangularConsumer
import SignedCollisionGlobalCore


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalPrescribedMarkedAssembly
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

/-! Frozen original SAME-Z open-quotient assembly: actual topology and original markings.
No embedded disk, signed standardness, DET or full Poincare claim. -/

open ActualOriginalOpenQuotientAssembly ActualSelectedTriangularNormalization
open ActualSelectedSignedGlobalCollision
open ActualRelativeGermPlumbing ActualRelativeGermFinite ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing

open ActualOriginalSignedNormalizationAssembly ActualNormalizedPrescribedCompatibleData
open ActualPrescribedMarkedCoreSpec

def SameDiskPrescribedMarkedOutput
    (B : ProtectedGenericDisk W.collar F N) (theta : WholeBoundarySection B)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ)
    (Z : ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m)
    (Pd : ZeroDiskPacketData B theta e he Dold room Ui τ ε m Z) : Prop :=
  ∃ O : Set ℂ, IsOpen O ∧ ActualWholeWhitneyBoundarySection.complexLens ⊆ O ∧
      ∃ u : ∀ z : ℂ, TangentSpace JFour (Z.disk.beta z),
        ∃ hu : ContMDiffOn IPlane JFour.tangent ∞
          (fun z => (⟨Z.disk.beta z, u z⟩ : TangentBundle JFour X)) O,
        (∀ z ∈ O, (Submodule.Quotient.mk (u z) : DiskNormalQuotient Z.disk.beta z) ≠ 0) ∧
        ∃ Tn : PrescribedThickening Z.disk.beta ActualWholeWhitneyBoundarySection.complexLens O u,
          ∃ U : Set ℂ, IsOpen U ∧ (∀ p : Frontier, (frontierBase p : ℂ) ∈ U) ∧
            ∃ g : ∀ z : ℂ, TangentSpace JFour (Z.disk.beta z),
              ContMDiffOn IPlane JFour.tangent ∞
                (fun z => (⟨Z.disk.beta z, g z⟩ : TangentBundle JFour X)) U ∧
              (∀ z ∈ U, (Submodule.Quotient.mk (g z) : DiskNormalQuotient Z.disk.beta z) ≠ 0) ∧
              ∃ V : Set ℂ, IsOpen V ∧ (∀ p : Frontier, (frontierBase p : ℂ) ∈ V) ∧
                V ⊆ U ∩ Tn.omega ∧
                (∀ z ∈ V, (Submodule.Quotient.mk (u z) : DiskNormalQuotient Z.disk.beta z) =
                  Submodule.Quotient.mk (g z)) ∧
                ∃ H : ∀ _t : unitInterval, ∀ p : Frontier,
                    DiskNormalQuotient Z.disk.beta (frontierBase p),
                  Continuous (fun q : unitInterval × Frontier =>
                    (⟨frontierBase q.2, H q.1 q.2⟩ : NormalTotal Z.disk.beta ActualWholeWhitneyBoundarySection.complexLens)) ∧
                  (∀ t p, H t p ≠ 0) ∧
                  (∀ p, H 0 p = Submodule.Quotient.mk
                    (transportedPrescribedLift B Z.disk theta p)) ∧
                  (∀ p, H 1 p = Submodule.Quotient.mk (u (frontierBase p))) ∧
                  (∀ p, ActualZeroFramingNextSpec.prescribedAnchor E p → ∀ t,
                    H t p = Submodule.Quotient.mk
                      (transportedPrescribedLift B Z.disk theta p)) ∧
                  ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ρ < Tn.radius ∧
                    (∀ i : Pd.points.representatives,
                      sourceClosedBall i.val.val.1 δ ⊆ interior ActualWholeWhitneyBoundarySection.complexLens ∧
                      sourceClosedBall i.val.val.2 δ ⊆ interior ActualWholeWhitneyBoundarySection.complexLens) ∧
                    ∃ J : ∀ i : Pd.points.representatives,
                      SameHPairNormalization Tn Pd.points i δ ρ,
                    ∃ Ω : Set ℂ, IsOpen Ω ∧
                      ActualWholeWhitneyBoundarySection.complexLens ⊆ Ω ∧ Ω ⊆ Tn.omega ∧
                      ∃ r : ℝ, 0 < r ∧ r < ρ ∧
                        IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ Tn.H (OpenParameters Ω r) ∧
                        (∀ p q : OpenParameters Ω r,
                          (nonlinearPlumbingSetoid Tn Pd.points J Ω r).r p q ↔ Tn.H p.val=Tn.H q.val) ∧
                        IsOpen (Tn.H '' OpenParameters Ω r) ∧
                        Z.disk.beta '' ActualWholeWhitneyBoundarySection.complexLens ⊆ Tn.H '' OpenParameters Ω r ∧
                        ∃ E : NonlinearPlumbingQuotient Tn Pd.points J Ω r ≃ₜ (Tn.H '' OpenParameters Ω r),
                          (∀ p : OpenParameters Ω r,(E (Quotient.mk _ p)).val=Tn.H p.val) ∧
                          (∀ y : Tn.H '' OpenParameters Ω r,∀ p : OpenParameters Ω r,
                            Tn.H p.val=y.val → E.symm y=Quotient.mk _ p) ∧
                          (∀ p : OpenParameters Ω r,p.val.2=0 → (E (Quotient.mk _ p)).val=Z.disk.beta p.val.1) ∧
                          (∀ p q : OpenParameters Ω r,p.val.1∈frontier ActualWholeWhitneyBoundarySection.complexLens →
                            (Quotient.mk (nonlinearPlumbingSetoid Tn Pd.points J Ω r) p=Quotient.mk _ q ↔ p=q)) ∧
                          ∃ a b η:ℝ,0<a ∧ a≤δ ∧ 0<b ∧ b≤ρ ∧ 0<η ∧
    ∃ N : ∀ k:BranchLabel Pd.points,
      BranchGermExtension (selectedBranch Tn Pd.points J k) (branchCenter k) ActualWholeWhitneyBoundarySection.complexLens a b,
    ∃ Zf : FiniteAssembly (fun k=>translatedFamily (N k))
      (fun k=>shift (branchCenter k) '' branchRoom a b)
      (fun k=>shift (branchCenter k) '' (N k).Q) ActualWholeWhitneyBoundarySection.complexLens
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
    ∃ s ε:ℝ,0<s ∧ s≤a ∧ s≤b ∧ s≤η ∧ 0<ε ∧ ε<s ∧
    ∃ M : ∀ k:BranchLabel Pd.points,
      SourceNormalization (selectedChange Tn Pd.points J k) (branchRoom s s) ε,
    ∃ A : FiniteAssembly (fun k=>translated (branchCenter k) (M k))
      (fun k=>shift (branchCenter k) '' branchRoom s s)
      (fun k=>shift (branchCenter k) '' (M k).Q) ActualWholeWhitneyBoundarySection.complexLens
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
    (∀ k t,t∈Icc (0:ℝ) 1 → ∀ p,p∈(M k).V →
      secondStageMap Tn Zf.K A.K t (shift (branchCenter k) p)=
        branchMap Pd.points k (triangularPath (selectedChange Tn Pd.points J k) t p)) ∧
    (∀ i p,p∈branchCore ε →
      secondStageMap Tn Zf.K A.K 1 (shift i.val.val.1 p)=
        H0 (Pd.points.normal_form i) (p.1,KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2)) ∧
    (∀ i p,p∈branchCore ε →
      secondStageMap Tn Zf.K A.K 1 (shift i.val.val.2 p)=
        H1 (Pd.points.normal_form i) (p.1,KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2)) ∧
    (∀ i p,p∈branchCore ε →
      (p.1,KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2)∈(Pd.points.normal_form i).chart.target ∧
      (KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2,p.1)∈(Pd.points.normal_form i).chart.target) ∧
    (∀ i p,p∈branchCore ε → ∀ q,q∈branchCore ε →
      (secondStageMap Tn Zf.K A.K 1 (shift i.val.val.1 p)=
        secondStageMap Tn Zf.K A.K 1 (shift i.val.val.2 q) ↔
          q=KinkyPlumbing.signedSwap (decide (normalDet (J i).left_jet.change<0)) p)) ∧
    globalSignedOutput Tn Pd.points (secondStageChange Zf.K A.K 1)
      (fun i=>decide (normalDet (J i).left_jet.change<0)) ε ∧
    normalizedPrescribedMarkedCoreOutput Z.disk.smooth Z.disk.interior_target hu
      Tn Pd.points δ ε (secondStageChange Zf.K A.K 1)
      (fun i=>decide (normalDet (J i).left_jet.change<0)) e he


def compatiblePrescribedMarkedAssemblyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4) (r s : ℝ) (O : Opens X)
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
          SameDiskPrescribedMarkedOutput B theta e he Dold room Ui τ ε m Z Pd) ∧
        OriginalGeometricBoundaryClass B Z.disk theta ∧
        (∀ w : Circle, (integerInsertedSigma Z.prescribed e he).value w =
          Submodule.Quotient.mk (originalCurveAtDisk (E:=E) Z.disk theta.sign (circleFrontier e he w)) ) ∧
        Nonempty (ZeroDiskPacketData B theta e he Dold room Ui τ ε m Z)


def nativeSignedPrescribedMarkedAssemblyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4) (r s : ℝ) (O : Opens X)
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
          SameDiskPrescribedMarkedOutput B theta e he Dold room Ui τ ε m Z Pd) ∧
        OriginalGeometricBoundaryClass B Z.disk theta ∧
        ∀ w : Circle, (integerInsertedSigma Z.prescribed e he).value w =
          Submodule.Quotient.mk (originalCurveAtDisk (E:=E) Z.disk theta.sign (circleFrontier e he w))


end Poincare4D.ActualOriginalPrescribedMarkedAssembly
