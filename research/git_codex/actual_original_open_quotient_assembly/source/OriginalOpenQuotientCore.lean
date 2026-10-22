import OriginalOpenQuotientTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalOpenQuotientAssembly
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


/-- Preserve the actual original Z, u, Tn and Pd, including the existing local
radii and chosen normalizations. Only shrink the final source and normal room. The same prescribed boundary homotopy is retained unchanged. -/
theorem same_disk_prescribed_global_open_quotient
    (B : ProtectedGenericDisk W.collar F N) (theta : WholeBoundarySection B)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ)
    (Z : ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m)
    (Pd : ZeroDiskPacketData B theta e he Dold room Ui τ ε m Z)
    (hout : SameDiskPrescribedGlobalPlumbingOutput B theta e he Dold room Ui τ ε m Z Pd) :
    SameDiskPrescribedOpenQuotientOutput B theta e he Dold room Ui τ ε m Z Pd := by
  obtain ⟨On,hOn,hSO,u,hu,hun,Tn,U,hU,hFU,g,hg,hgn,V,hV,hFV,hVU,huG,
    H,hH,hHne,hH0,hH1,hHa,δ,ρ,hδ,hρ,hρr,hrooms,J,Ω₀,hΩ₀,hSΩ₀,hΩ₀T,r₀,hr₀,hr₀ρ,hclass₀⟩ := hout
  have hcompact := compact_coordinate_preimage isCompact_lens
  obtain ⟨Ω,hΩ,hSΩ,hΩsub,r,hr,hrr₀,hsub,hlocal⟩ :=
    product_local_diffeomorph_room Tn Z.disk.interior_target hcompact Ω₀ hΩ₀ hSΩ₀ r₀ hr₀
  have hΩT : Ω⊆Tn.omega := hΩsub.trans hΩ₀T
  have hclass : ∀ p∈OpenParameters Ω r,∀ q∈OpenParameters Ω r,
      Tn.H p=Tn.H q ↔ p=q ∨ prescribedPlumbingStep Tn Pd.points J p q ∨
        prescribedPlumbingStep Tn Pd.points J q p :=
    fun p hp q hq => hclass₀ p (hsub hp) q (hsub hq)
  have hkernel := nonlinear_kernel Tn J Ω r hclass
  obtain ⟨hopen,Ehome,hforward,hinverse⟩ := actual_open_quotient_realization Tn J Ω hΩ r hlocal hkernel
  refine ⟨On,hOn,hSO,u,hu,hun,Tn,U,hU,hFU,g,hg,hgn,V,hV,hFV,hVU,huG,
    H,hH,hHne,hH0,hH1,hHa,δ,ρ,hδ,hρ,hρr,hrooms,J,Ω,hΩ,hSΩ,hΩT,r,hr,hrr₀.trans hr₀ρ,
    hlocal,hkernel,hopen,?_,Ehome,hforward,hinverse,?_,?_⟩
  · rintro y ⟨z,hz,rfl⟩
    exact ⟨(z,0),⟨hSΩ hz,mem_ball_self hr⟩,Tn.zero z (hΩT (hSΩ hz))⟩
  · intro p hp
    rw [hforward p]
    calc
      Tn.H p.val=Tn.H (p.val.1,0) := congrArg Tn.H (Prod.ext rfl hp)
      _=Z.disk.beta p.val.1 := Tn.zero p.val.1 (hΩT p.property.1)
  · exact frontier_quotient_eq_iff Tn J Ω r

/-- The complete original compatible producer is called once. All correction,
frame, thickening and packet witnesses are passed unchanged to globalization. -/
theorem compatiblePrescribedOpenQuotientAssemblyTarget_holds :
    compatiblePrescribedOpenQuotientAssemblyTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B hcompat e he
    f g mate sign P Dfamily hfamily p hleft hright hg U hU hmid
  obtain ⟨theta,hlit,Dold,room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,
    hτl,hτr,hflat,hdflat,hε,hall,hOther,m,Z,hledger,hinj,hcross,hcollar,
    ⟨Pd,hplumb⟩,hclass,hvalue,_hpacket⟩ :=
    compatiblePrescribedGlobalPlumbingAssemblyTarget_holds X r s O T Q S a b A γL γR E W F N B
      hcompat e he f g mate sign P Dfamily hfamily p hleft hright hg U hU hmid
  exact ⟨theta,hlit,Dold,room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,
    hτl,hτr,hflat,hdflat,hε,hall,hOther,m,Z,hledger,hinj,hcross,hcollar,
    ⟨Pd,same_disk_prescribed_global_open_quotient B theta e he Dold room Ui τ ε m Z Pd hplumb⟩,
    hclass,hvalue,⟨Pd⟩⟩

/-- The genuine native index cancellation remains a visible input. The same
native-signed local assembly is called once, and its actual witnesses retained. -/
theorem nativeSignedPrescribedOpenQuotientAssemblyTarget_holds :
    nativeSignedPrescribedOpenQuotientAssemblyTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B e he
    f g mate sign P Dfamily hG p hleft hright η₀ η₁ t₀ t₁ hη₀ hη₁ hr₀ hr₁ hp₀ hp₁
    hopposite hg U hU hcenter
  obtain ⟨theta,hlit,Dold,room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,
    hτl,hτr,hflat,hdflat,hε,hall,hOther,m,Z,hledger,hinj,hcross,hcollar,
    ⟨Pd,hplumb⟩,hclass,hvalue⟩ :=
    nativeSignedPrescribedGlobalPlumbingAssemblyTarget_holds X r s O T Q S a b A γL γR E W F N B e he
      f g mate sign P Dfamily hG p hleft hright η₀ η₁ t₀ t₁ hη₀ hη₁ hr₀ hr₁ hp₀ hp₁
      hopposite hg U hU hcenter
  exact ⟨theta,hlit,Dold,room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,
    hτl,hτr,hflat,hdflat,hε,hall,hOther,m,Z,hledger,hinj,hcross,hcollar,
    ⟨Pd,same_disk_prescribed_global_open_quotient B theta e he Dold room Ui τ ε m Z Pd hplumb⟩,
    hclass,hvalue⟩

#print axioms compatiblePrescribedOpenQuotientAssemblyTarget_holds
#print axioms nativeSignedPrescribedOpenQuotientAssemblyTarget_holds
end Poincare4D.ActualOriginalOpenQuotientAssembly
