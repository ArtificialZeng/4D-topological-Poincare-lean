import NativeGenericity
import WholeSheetLedgers
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPostInsertionLedger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open ActualGlobalBoundaryTwistInsertion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualPostInsertionSelfpairSpec ActualTwistIncidenceLedger
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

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



theorem postInsertionLedger_holds (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hn : nativeLaws room τ ε V) (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (hOther : Disjoint U (range (normalSlice Q S b)))
    (h0 : 1/4<τ) (h1 : τ<3/4) (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D) :
    postInsertionLedger room τ ε (replacement room τ ε η D) := by
  refine ⟨old_pair_endpoints_outside room hf hg hdis,?_⟩
  intro sg
  have hgen := replacement_genericity room hf hn hg hdis hη hDV hrect sg
  have hsheet := replacement_whole_sheet_ledgers room hf hn hg hOther h0 h1 hη hDV hrect sg
  refine ⟨replacement_outside_rectangle room hf hη hg hDV sg,?_,
    replacement_selfPairs room hf hn hg hdis hη hDV hrect sg,
    replacement_old_pair_germs room hf hg hdis hη hDV sg,
    hgen.1,hgen.2.1,hgen.2.2.1,hgen.2.2.2,hsheet.1,hsheet.2.1,hsheet.2.2⟩
  intro q hq z hz
  rw [replacement_rectangle room hf.1 hη hrect sg q hq]
  exact same_fitting_collision room hf hg hdis sg q hq z hz

theorem sameFittingPostInsertionTarget_holds :
    sameFittingPostInsertionTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) (B:=B) := by
  intro room U τ ε V h0 h1 hdis hOther hf hn hg
  obtain ⟨η,hη,D,hD,hrect,hKD,hDV,hsource⟩ := extension_domain room hf
  exact ⟨η,D,actual_insertion_laws room hf hn hg hη hD hrect hKD hDV hsource,
    postInsertionLedger_holds room hf hn hg hdis hOther h0 h1 hη hDV hrect⟩

/-- C2 fitting is selected once; C4 extends those very witnesses. -/
theorem retainedSignedPostInsertionTarget_holds :
    retainedSignedPostInsertionTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B f g mate sign P Dold hG p hleft hright hgSphere
  obtain ⟨room,_hc,_hread,U,hU,hp,hdis,hOther,τ,h0,h1,ht,hder,_hpg,_hpn,_hpc,ε,V,hf,hn,hg,_hsource,_hcollision⟩ :=
    ActualTwistIncidenceLedger.retainedSignedIsolationLedgerTarget_holds A γL γR E W F N B f g mate sign P Dold hG p hleft hright hgSphere
  obtain ⟨η,D,hil,hpost⟩ := sameFittingPostInsertionTarget_holds room U τ ε V h0 h1 hdis hOther hf hn hg
  exact ⟨room,U,τ,ε,η,V,D,hU,hp,hdis,hOther,h0,h1,ht,hder,hf,hn,hg,hil,hpost⟩
end Poincare4D.ActualGlobalPostInsertionLedger
