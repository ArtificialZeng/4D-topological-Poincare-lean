import GeometryIsolationLedger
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



theorem actual_source_mem (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) : sourcePoint τ ε q∈complexLens := by
  obtain ⟨_,_,_,_,hL,_⟩ := hf.2.2.2.2.2.2 q hq
  simpa only [sourcePoint,complexLens,Set.mem_preimage,planeCoordinates.apply_symm_apply] using hL

theorem actual_source_interior (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) (hv : 0<q.2) :
    sourcePoint τ ε q∈interior complexLens := by
  obtain ⟨_,_,_,_,_,hL⟩ := hf.2.2.2.2.2.2 q hq
  have hp : sourcePoint τ ε q∈planeCoordinates ⁻¹' interior lens := by
    simpa only [sourcePoint,Set.mem_preimage,planeCoordinates.apply_symm_apply] using hL hv
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset
    ((isOpen_interior.preimage planeCoordinates.continuous).mem_nhds hp)
    (fun z hz=>(show planeCoordinates z∈lens from (interior_subset (s:=lens) hz)))

theorem actual_crossing_old_nonincidence (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hn : nativeLaws room τ ε V) (h0 : 1/4<τ) (h1 : τ<3/4) :
    sourcePoint τ ε (τ,1/2)∉interiorSheetIncidences (O:=O) (T:=T) (a:=a) B.beta := by
  have hq : (τ,(1/2:ℝ))∈rectangle := ⟨⟨by linarith,by linarith⟩,⟨by norm_num,by norm_num⟩⟩
  intro hz
  have hh := (ActualGlobalPostInsertionLedger.old_baseline_first_sheet room hf hn _ hq).mp hz.2
  norm_num at hh

theorem actual_crossing_sheet_insert (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hn : nativeLaws room τ ε V) (hg : originalGermLaws room τ ε V)
    (h0 : 1/4<τ) (h1 : τ<3/4) (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D) (sg : Bool) :
    interiorSheetIncidences (O:=O) (T:=T) (a:=a)
      (ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg)=
      insert (sourcePoint τ ε (τ,1/2)) (interiorSheetIncidences (O:=O) (T:=T) (a:=a) B.beta) := by
  have hq : (τ,(1/2:ℝ))∈rectangle := ⟨⟨by linarith,by linarith⟩,⟨by norm_num,by norm_num⟩⟩
  have hadd := actual_source_interior room hf _ hq (by norm_num)
  have hs := actual_first_sheet_ledger room hf hn hg h0 h1 hη hDV hrect sg
  ext z
  change (z∈interior complexLens ∧
    ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg z∈range (normalSlice O T a)) ↔
    z=sourcePoint τ ε (τ,1/2) ∨ (z∈interior complexLens ∧ B.beta z∈range (normalSlice O T a))
  by_cases hz : z∈interior complexLens
  · rw [and_iff_right hz,hs z (interior_subset hz),and_iff_right hz]
    exact or_comm
  · constructor
    · intro h;exact (hz h.1).elim
    · rintro (he|h)
      · exact (hz (he ▸ hadd)).elim
      · exact (hz h.1).elim
end Poincare4D.ActualRelativeTwistGeometry
