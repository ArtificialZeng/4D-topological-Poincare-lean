import GeometryPlateau
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeTwistGeometry
open ActualRelativeNormalCoordinates
open ActualInsertedPrescribedInteger
open ActualPrescribedFramingConsumerSpec
open ActualNativeTwistFitting ActualPrescribedFramingConsumerSpec
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}



open ActualGlobalPostInsertionLedger

/-- Select one actual original room and a fitting inside the user's neighborhood
and the existing compact-exterior isolator. No successful collision premise. -/
theorem selected_isolated_fitting (U : Set X) (hU : IsOpen U)
    (hc : A.arcs.leftExtension (1/2)∈U) :
    ∃ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ)
      (V : Set ActualBoundaryTwistStrip.Plane),
      Ui⊆U ∧ Disjoint Ui (B.beta '' (complexLens \ ActualOriginalDiskIsolation.sourcePatch room.delta)) ∧
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      fittingData room Ui τ ε V ∧ nativeLaws room τ ε V ∧ originalGermLaws room τ ε V := by
  obtain ⟨room⟩ := ActualNativeTwistRoomFull.native_room A γL γR E W F N B
  have hread := ActualOriginalDiskIsolation.collarReadout_holds room
  obtain ⟨U0,hU0,hp,hdis⟩ := ActualOriginalDiskIsolation.original_exterior_isolation B (ActualOriginalDiskIsolation.sourcePatch room.delta) hread.1 hread.2.1
  let Ui := U ∩ U0
  have hcenter : room.chart ActualNativeTwistRoom.center∈Ui := by
    rw [room.center_value]
    exact ⟨hc,by rw [←ActualOriginalDiskIsolation.beta_p0 B];exact hp⟩
  obtain ⟨τ,h0,h1,ht,hpτ,_,_,_,ε,V,hf,hn,hg⟩ :=
    fullNativeTwistFittingTarget_holds room Ui (hU.inter hU0) hcenter
  exact ⟨room,Ui,τ,ε,V,inter_subset_left,hdis.mono_left inter_subset_right,h0,h1,ht,hpτ,hf,hn,hg⟩

/-- Assemble the FIRST-sphere component using the sealed C2 original-baseline,
source-injectivity and outside-rectangle leaves. Its compound exported ledger
also asks for unrelated second-sphere isolation, absent from the original target. -/
theorem actual_first_sheet_ledger (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hn : nativeLaws room τ ε V) (hg : originalGermLaws room τ ε V)
    (h0 : 1/4<τ) (h1 : τ<3/4) (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D) (sg : Bool) :
    ∀ z∈complexLens,
      (ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg z∈range (normalSlice O T a) ↔
        B.beta z∈range (normalSlice O T a) ∨ z=sourcePoint τ ε (τ,1/2)) := by
  intro z hz
  by_cases hr : z∈ActualPostInsertionSelfpairSpec.insertedRectangle τ ε
  · obtain ⟨q,hq,rfl⟩ := hr
    rw [ActualGlobalBoundaryTwistInsertion.replacement_rectangle room hf.1 hη hrect sg q hq,
      old_baseline_first_sheet room hf hn q hq]
    change nativePatch room τ ε sg q∈range (normalSlice O T a) ↔
      q.2=0 ∨ ActualGlobalBoundaryTwistInsertion.sourceMap τ ε q=
        ActualGlobalBoundaryTwistInsertion.sourceMap τ ε (τ,1/2)
    rw [sourceMap_crossing_iff (τ:=τ) hf.1 q]
    obtain ⟨_,_,_,_,hsheet,_,_,_⟩ := hn.1 sg
    simpa only [Prod.mk.eta] using hsheet q.1 q.2 hq.1.1 hq.1.2 hq.2.1 hq.2.2
  · have hc : (τ,(1/2:ℝ))∈rectangle :=
      ⟨⟨by linarith,by linarith⟩,⟨by norm_num,by norm_num⟩⟩
    have hnz : z≠sourcePoint τ ε (τ,1/2) := by
      intro he;apply hr;exact ⟨(τ,1/2),hc,he.symm⟩
    rw [replacement_outside_rectangle room hf hη hg hDV sg ⟨hz,hr⟩]
    simp only [hnz,or_false]

end Poincare4D.ActualRelativeTwistGeometry
