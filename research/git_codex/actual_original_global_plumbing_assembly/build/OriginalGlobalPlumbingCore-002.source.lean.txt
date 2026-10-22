import OriginalGlobalPlumbingTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalGlobalPlumbingAssembly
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


/-- Preserve the actual original Z, u, Tn and Pd, including the existing local
radii. Choose each local normalization once, and only shrink the final source
and normal room. The same prescribed boundary homotopy is retained unchanged. -/
theorem same_disk_prescribed_plumbing_global
    (B : ProtectedGenericDisk W.collar F N) (theta : WholeBoundarySection B)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ)
    (Z : ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m)
    (Pd : ZeroDiskPacketData B theta e he Dold room Ui τ ε m Z)
    (hout : SameDiskPrescribedPlumbingOutput B theta e he Dold room Ui τ ε m Z Pd) :
    SameDiskPrescribedGlobalPlumbingOutput B theta e he Dold room Ui τ ε m Z Pd := by
  obtain ⟨On,hOn,hSO,u,hu,hun,Tn,U,hU,hFU,g,hg,hgn,V,hV,hFV,hVU,huG,
    H,hH,hHne,hH0,hH1,hHa,δ,ρ,hδ,hρ,hρr,hrooms,hJn⟩ := hout
  let J := fun i => Classical.choice (hJn i)
  have hcompact := compact_coordinate_preimage isCompact_lens
  obtain ⟨C,hC,hKC,hclass⟩ := compact_actual_collision_room Tn J hδ hρ
    Z.disk.interior_target hcompact
  let Cgood := C ∩ (Tn.omega ×ˢ ball (0:ℂ) Tn.radius)
  have hCgood : IsOpen Cgood := hC.inter (Tn.omega_open.prod isOpen_ball)
  obtain ⟨Ω,hΩ,hSΩ,a,ha,hprod⟩ :=
    ActualImmersedNormalThickening.compact_source_normal_radius ActualWholeWhitneyBoundarySection.complexLens hcompact Cgood hCgood
      (fun z hz => ⟨hKC ⟨hz,mem_singleton 0⟩,Tn.contains hz,mem_ball_self Tn.radius_pos⟩)
  let r := min a (ρ/2)
  have hr : 0<r := lt_min ha (half_pos hρ)
  have hrρ : r<ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hsub : Ω ×ˢ ball (0:ℂ) r ⊆ Cgood :=
    (Set.prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _))).trans hprod
  have hΩT : Ω ⊆ Tn.omega := by
    intro z hz
    exact (hsub (show (z,(0:ℂ))∈Ω ×ˢ ball (0:ℂ) r from ⟨hz,mem_ball_self hr⟩)).2.1
  refine ⟨On,hOn,hSO,u,hu,hun,Tn,U,hU,hFU,g,hg,hgn,V,hV,hFV,hVU,huG,
    H,hH,hHne,hH0,hH1,hHa,δ,ρ,hδ,hρ,hρr,hrooms,J,Ω,hΩ,hSΩ,hΩT,r,hr,hrρ,?_⟩
  intro p hp q hq
  refine ⟨fun heq => hclass p (hsub hp).1 q (hsub hq).1 heq,?_⟩
  rintro (heq | heq | heq)
  · exact congrArg Tn.H heq
  · exact prescribed_step_equal Tn J heq
  · exact (prescribed_step_equal Tn J heq).symm

/-- The complete original compatible producer is called once. All correction,
frame, thickening and packet witnesses are passed unchanged to globalization. -/
theorem compatiblePrescribedGlobalPlumbingAssemblyTarget_holds :
    compatiblePrescribedGlobalPlumbingAssemblyTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B hcompat e he
    f g mate sign P Dfamily hfamily p hleft hright hg U hU hmid
  obtain ⟨theta,hlit,Dold,room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,
    hτl,hτr,hflat,hdflat,hε,hall,hOther,m,Z,hledger,hinj,hcross,hcollar,
    ⟨Pd,hplumb⟩,hclass,hvalue,_hpacket⟩ :=
    compatiblePrescribedPlumbingAssemblyTarget_holds X r s O T Q S a b A γL γR E W F N B
      hcompat e he f g mate sign P Dfamily hfamily p hleft hright hg U hU hmid
  exact ⟨theta,hlit,Dold,room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,
    hτl,hτr,hflat,hdflat,hε,hall,hOther,m,Z,hledger,hinj,hcross,hcollar,
    ⟨Pd,same_disk_prescribed_plumbing_global B theta e he Dold room Ui τ ε m Z Pd hplumb⟩,
    hclass,hvalue,⟨Pd⟩⟩

/-- The genuine native index cancellation remains a visible input. The same
native-signed local assembly is called once, and its actual witnesses retained. -/
theorem nativeSignedPrescribedGlobalPlumbingAssemblyTarget_holds :
    nativeSignedPrescribedGlobalPlumbingAssemblyTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B e he
    f g mate sign P Dfamily hG p hleft hright η₀ η₁ t₀ t₁ hη₀ hη₁ hr₀ hr₁ hp₀ hp₁
    hopposite hg U hU hcenter
  obtain ⟨theta,hlit,Dold,room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,
    hτl,hτr,hflat,hdflat,hε,hall,hOther,m,Z,hledger,hinj,hcross,hcollar,
    ⟨Pd,hplumb⟩,hclass,hvalue⟩ :=
    nativeSignedPrescribedPlumbingAssemblyTarget_holds X r s O T Q S a b A γL γR E W F N B e he
      f g mate sign P Dfamily hG p hleft hright η₀ η₁ t₀ t₁ hη₀ hη₁ hr₀ hr₁ hp₀ hp₁
      hopposite hg U hU hcenter
  exact ⟨theta,hlit,Dold,room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,
    hτl,hτr,hflat,hdflat,hε,hall,hOther,m,Z,hledger,hinj,hcross,hcollar,
    ⟨Pd,same_disk_prescribed_plumbing_global B theta e he Dold room Ui τ ε m Z Pd hplumb⟩,
    hclass,hvalue⟩

#print axioms compatiblePrescribedGlobalPlumbingAssemblyTarget_holds
#print axioms nativeSignedPrescribedGlobalPlumbingAssemblyTarget_holds
end Poincare4D.ActualOriginalGlobalPlumbingAssembly
