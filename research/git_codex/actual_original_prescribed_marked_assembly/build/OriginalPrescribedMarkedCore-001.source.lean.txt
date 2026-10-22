import OriginalPrescribedMarkedTarget
import OriginalSignedGlobalCore
import PrescribedMarkedCoreComposer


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
open ActualRelativeGermPlumbing ActualRelativeGermFinite ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing

open ActualSelectedSignedGlobalCollision
open ActualOriginalSignedNormalizationAssembly ActualNormalizedPrescribedCompatibleData
open ActualPrescribedMarkedCoreSpec ActualPrescribedMarkedCore

/-- Retain every original output and the already selected K/L. Global collision
localization is proved on a fresh product; no invariance of that product is asserted. -/
theorem same_disk_prescribed_marked
    (B : ProtectedGenericDisk W.collar F N) (theta : WholeBoundarySection B)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ)
    (Z : ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m)
    (Pd : ZeroDiskPacketData B theta e he Dold room Ui τ ε m Z)
    (hout : SameDiskPrescribedSignedGlobalOutput B theta e he Dold room Ui τ ε m Z Pd) :
    SameDiskPrescribedMarkedOutput B theta e he Dold room Ui τ ε m Z Pd := by
  obtain ⟨On,hOn,hSO,u,hu,hun,Tn,U,hU,hFU,g,hg,hgn,V,hV,hFV,hVU,huG,
    H,hH,hHne,hH0,hH1,hHa,δ,ρ,hδ,hρ,hρr,hrooms,J,Ω,hΩ,hSΩ,hΩT,r,hr,hrρ,
    hlocal,hkernel,hopen,himage,Ehome,hforward,hinverse,hzero,hfront,
    a,b,η,ha,haδ,hb,hbρ,hη,Nf,Zf,s0,ε0,hs,hsa,hsb,hsη,hε0,hεs,Mf,Af,
    hpath,hleft,hright,hchart,hcollision,hglobal⟩ := hout
  refine ⟨On,hOn,hSO,u,hu,hun,Tn,U,hU,hFU,g,hg,hgn,V,hV,hFV,hVU,huG,
    H,hH,hHne,hH0,hH1,hHa,δ,ρ,hδ,hρ,hρr,hrooms,J,Ω,hΩ,hSΩ,hΩT,r,hr,hrρ,
    hlocal,hkernel,hopen,himage,Ehome,hforward,hinverse,hzero,hfront,
    a,b,η,ha,haδ,hb,hbρ,hη,Nf,Zf,s0,ε0,hs,hsa,hsb,hsη,hε0,hεs,Mf,Af,
    hpath,hleft,hright,hchart,hcollision,hglobal,?_⟩
  exact markedCoreOutput_of_second_stage Z.disk.smooth Z.disk.interior_target hu
    Tn Pd.points Zf Af δ ε0 hδ hε0 hrooms
    (fun i=>decide (normalDet (J i).left_jet.change<0)) hleft hright e he

theorem compatiblePrescribedMarkedAssemblyTarget_holds :
    compatiblePrescribedMarkedAssemblyTarget := by
  intro X _ _ _ _ oX r s O T Q S a b A γL γR E W F N B hcompat e he
    f g mate sign P Dfamily hfamily p hleft hright hg U hU hmid
  obtain ⟨theta,hlit,Dold,room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,
    hτl,hτr,hflat,hdflat,hε,hall,hOther,m,Z,hledger,hinj,hcross,hcollar,
    ⟨Pd,hplumb⟩,hclass,hvalue,_hpacket⟩ :=
    compatiblePrescribedSignedGlobalAssemblyTarget_holds X oX r s O T Q S a b A γL γR E W F N B
      hcompat e he f g mate sign P Dfamily hfamily p hleft hright hg U hU hmid
  exact ⟨theta,hlit,Dold,room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,
    hτl,hτr,hflat,hdflat,hε,hall,hOther,m,Z,hledger,hinj,hcross,hcollar,
    ⟨Pd,same_disk_prescribed_marked B theta e he Dold room Ui τ ε m Z Pd hplumb⟩,
    hclass,hvalue,⟨Pd⟩⟩

/-- The genuine native index cancellation remains a visible input. The same
native-signed local assembly is called once, and its actual witnesses retained. -/
theorem nativeSignedPrescribedMarkedAssemblyTarget_holds :
    nativeSignedPrescribedMarkedAssemblyTarget := by
  intro X _ _ _ _ oX r s O T Q S a b A γL γR E W F N B e he
    f g mate sign P Dfamily hG p hleft hright η₀ η₁ t₀ t₁ hη₀ hη₁ hr₀ hr₁ hp₀ hp₁
    hopposite hg U hU hcenter
  obtain ⟨theta,hlit,Dold,room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,
    hτl,hτr,hflat,hdflat,hε,hall,hOther,m,Z,hledger,hinj,hcross,hcollar,
    ⟨Pd,hplumb⟩,hclass,hvalue⟩ :=
    nativeSignedPrescribedSignedGlobalAssemblyTarget_holds X oX r s O T Q S a b A γL γR E W F N B e he
      f g mate sign P Dfamily hG p hleft hright η₀ η₁ t₀ t₁ hη₀ hη₁ hr₀ hr₁ hp₀ hp₁
      hopposite hg U hU hcenter
  exact ⟨theta,hlit,Dold,room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,
    hτl,hτr,hflat,hdflat,hε,hall,hOther,m,Z,hledger,hinj,hcross,hcollar,
    ⟨Pd,same_disk_prescribed_marked B theta e he Dold room Ui τ ε m Z Pd hplumb⟩,
    hclass,hvalue⟩

#print axioms compatiblePrescribedMarkedAssemblyTarget_holds
#print axioms nativeSignedPrescribedMarkedAssemblyTarget_holds
end Poincare4D.ActualOriginalPrescribedMarkedAssembly
