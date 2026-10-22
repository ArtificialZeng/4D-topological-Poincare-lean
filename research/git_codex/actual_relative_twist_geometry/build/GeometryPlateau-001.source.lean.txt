import GeometryNeighborhoodTarget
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



def plateau (η : ℝ) (D : Set ActualBoundaryTwistStrip.Plane) : Set ActualBoundaryTwistStrip.Plane :=
  D ∩ {q | -η/2<q.2}

theorem plateau_open (η : ℝ) {D : Set ActualBoundaryTwistStrip.Plane} (hD : IsOpen D) :
    IsOpen (plateau η D) := hD.inter (isOpen_lt continuous_const continuous_snd)

theorem plateau_rectangle {η : ℝ} {D : Set ActualBoundaryTwistStrip.Plane}
    (hη : 0<η) (hr : rectangle⊆D) : rectangle⊆plateau η D := by
  intro q hq
  exact ⟨hr hq,by dsimp;linarith [hq.2.1]⟩

theorem fitting_enlarge (room : NativeRoom A E W F N B) {τ ε : ℝ}
    {U U' : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) (hU : U⊆U') : fittingData room U' τ ε V := by
  rcases hf with ⟨he,ho,hr,hA,hs,hu,hb⟩
  exact ⟨he,ho,hr,hA,hs,fun q hq=>⟨hU (hu q hq).1,fun sg=>hU ((hu q hq).2 sg)⟩,hb⟩

theorem fitting_restrict (room : NativeRoom A E W F N B) {τ ε : ℝ}
    {U : Set X} {V Vg : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) (ho : IsOpen Vg) (hr : rectangle⊆Vg) (hv : Vg⊆V) :
    fittingData room U τ ε Vg := by
  rcases hf with ⟨he,_,_,hA,hs,hu,hb⟩
  exact ⟨he,ho,hr,hA,fun q hq=>hs q (hv hq),hu,hb⟩

theorem native_restrict (room : NativeRoom A E W F N B) {τ ε : ℝ}
    {V Vg : Set ActualBoundaryTwistStrip.Plane} (hn : nativeLaws room τ ε V) (hv : Vg⊆V) :
    nativeLaws room τ ε Vg := by
  refine ⟨?_,hn.2⟩
  intro sg
  rcases hn.1 sg with ⟨hs,hi,he,hb,hsh,hcr,hnc,hco⟩
  exact ⟨hs.mono hv,hi,fun q hq=>he ⟨hv hq.1,hq.2⟩,hb,hsh,hcr,hnc,fun q hq=>hco q (hv hq)⟩

theorem germ_restrict (room : NativeRoom A E W F N B) {τ ε : ℝ}
    {V Vg : Set ActualBoundaryTwistStrip.Plane} (hg : originalGermLaws room τ ε V) (hv : Vg⊆V) :
    originalGermLaws room τ ε Vg :=
  ⟨fun q hq=>hg.1 q (hv hq),fun q hq=>hg.2.1 (hv hq),fun sg q hq=>hg.2.2 sg ⟨hv hq.1,hq.2⟩⟩

theorem replacement_patch_plateau
    (room : NativeRoom A E W F N B) {τ ε η : ℝ} {D : Set ActualBoundaryTwistStrip.Plane}
    (he : 0<ε) (hη : 0<η) (sg : Bool) :
    EqOn (fun q=>ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg (sourcePoint τ ε q))
      (nativePatch room τ ε sg) (plateau η D) := by
  intro q hq
  change ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg
    (sourcePoint τ ε q)=nativePatch room τ ε sg q
  have hi : ActualGlobalBoundaryTwistInsertion.inverseSource τ ε (sourcePoint τ ε q)=q :=
    ActualGlobalBoundaryTwistInsertion.inverse_source he q
  rw [ActualGlobalBoundaryTwistInsertion.replacement_local room (τ:=τ) (ε:=ε)
    (η:=η) (D:=D) sg (z:=sourcePoint τ ε q) (by rw [hi];exact hq.1),hi,
    ActualGlobalBoundaryTwistInsertion.cutPatch,
    ActualGlobalBoundaryTwistInsertion.negativeCutoff_one hη hq.2.le,one_smul,add_sub_cancel]
  rfl

theorem replacement_sheet_coordinates_plateau
    (room : NativeRoom A E W F N B) {τ ε η : ℝ} {U : Set X}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hη : 0<η) (hDV : D⊆V) (sg : Bool) (q : ActualBoundaryTwistStrip.Plane) (hq : q∈plateau η D) :
    ((room.chart.symm (ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg
      (sourcePoint τ ε q))) 2,
     (room.chart.symm (ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg
      (sourcePoint τ ε q))) 3)=(ε*(patch sg q) 2,ε*(patch sg q) 3) := by
  have hp := replacement_patch_plateau room (τ:=τ) hf.1 hη sg hq
  change ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg
    (sourcePoint τ ε q)=nativePatch room τ ε sg q at hp
  rw [hp]
  change ((room.chart.symm (room.chart (affine τ ε (patch sg q)))) 2,
      (room.chart.symm (room.chart (affine τ ε (patch sg q)))) 3)=_
  rw [room.chart.left_inv ((hf.2.2.2.2.1 q (hDV hq.1)).2 sg)]
  rfl
end Poincare4D.ActualRelativeTwistGeometry
