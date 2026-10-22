import PostInsertionSelfpairTarget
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



theorem sourcePoint_in_P (room : NativeRoom A E W F N B) {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hg : originalGermLaws room τ ε V)
    {q : ActualBoundaryTwistStrip.Plane} (hq : q∈V) : sourceMap τ ε q∈sourcePatch room.delta := by
  simpa only [sourceMap,sourcePatch,oldSource,sourceReadout_original,Set.mem_ofPred_eq] using hg.1 q hq

theorem rectangle_in_lens (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V) :
    insertedRectangle τ ε⊆complexLens := by
  rintro z ⟨q,hq,rfl⟩
  obtain ⟨_,_,_,_,hL,_⟩ := hf.2.2.2.2.2.2 q hq
  simpa only [complexLens,sourceMap,planeCoordinates.apply_symm_apply,Set.mem_preimage] using hL

theorem old_rectangle_preimage (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) (z : ℂ) (hz : z∈complexLens)
    (heq : B.beta (sourceMap τ ε q)=B.beta z) : z=sourceMap τ ε q := by
  have hp := sourcePoint_in_P room hg (hf.2.2.1 hq)
  have hb : nativeBaseline room τ ε q=B.beta (sourceMap τ ε q) := baseline_original room hf q hq
  have hin : B.beta (sourceMap τ ε q)∈U := by rw [←hb]; exact (hf.2.2.2.2.2.1 q hq).1
  have hzP : z∈sourcePatch room.delta := by
    by_contra hn
    exact Set.disjoint_left.mp hdis hin ⟨z,⟨hz,hn⟩,heq.symm⟩
  exact (original_beta_collar_injective room hp hzP heq).symm

theorem old_pair_endpoints_outside (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta))) :
    ∀ p∈selfPairs B.beta complexLens,p.1∉insertedRectangle τ ε ∧ p.2∉insertedRectangle τ ε := by
  intro p hp
  rcases hp with ⟨hx,hy,hne,he⟩
  constructor
  · rintro ⟨q,hq,hval⟩
    have hh := old_rectangle_preimage room hf hg hdis q hq p.2 hy (hval ▸ he)
    exact hne (hval.symm.trans hh.symm)
  · rintro ⟨q,hq,hval⟩
    have hh := old_rectangle_preimage room hf hg hdis q hq p.1 hx (hval ▸ he.symm)
    exact hne (hh.trans hval)

theorem same_fitting_collision (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (sg : Bool) (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) (z : ℂ) (hz : z∈complexLens) :
    nativePatch room τ ε sg q=B.beta z ↔ z=sourceMap τ ε q ∧ patch sg q=straightBaseline q := by
  by_cases hp : z∈sourcePatch room.delta
  · exact insidePCollisionTarget_holds room U τ ε V hf sg q hq z hp
  · constructor
    · intro he
      have hin := (hf.2.2.2.2.2.1 q hq).2 sg
      exact (Set.disjoint_left.mp hdis hin ⟨z,⟨hz,hp⟩,he.symm⟩).elim
    · intro he
      apply False.elim
      apply hp
      rw [he.1]
      exact sourcePoint_in_P room hg (hf.2.2.1 hq)
end Poincare4D.ActualGlobalPostInsertionLedger
