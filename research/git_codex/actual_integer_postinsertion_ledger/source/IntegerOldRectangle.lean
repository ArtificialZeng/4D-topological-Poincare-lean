import IntegerCollision
import NativeCrossing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerPostInsertionLedger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualImmersionSelfPairs ActualFiniteTripleExclusion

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


open ActualIntegerGlobalInsertionSpec
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings

open ActualIntegerLedgerNextSpec ActualIntegerGlobalInsertion
open ActualTwistIncidenceLedger ActualGlobalPostInsertionLedger ActualPostInsertionSelfpairSpec
open ActualTwistInsertionDispatch ActualNativeSheetCrossing ActualSheetCrossingTransversalitySpec
theorem integer_rectangle_in_lens (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V) :
    insertedRectangle τ ε⊆complexLens := by
  rintro z ⟨q,hq,rfl⟩
  obtain ⟨_,_,_,_,hL,_⟩ := hf.2.2.2.2.2 q hq
  simpa only [complexLens,sourceMap,planeCoordinates.apply_symm_apply,Set.mem_preimage] using hL

theorem integer_old_rectangle_preimage (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) (z : ℂ) (hz : z∈complexLens)
    (heq : B.beta (sourceMap τ ε q)=B.beta z) : z=sourceMap τ ε q := by
  have hp := sourcePoint_in_P room hg (hf.2.2.1 hq)
  have hb : nativeBaseline room τ ε q=B.beta (sourceMap τ ε q) := hf.2.2.2.1.2.1 (hf.2.2.1 hq)
  have hin : B.beta (sourceMap τ ε q)∈U := by rw [←hb]; exact (hf.2.2.2.2.1 q (hf.2.2.1 hq)).2.2.1
  have hzP : z∈sourcePatch room.delta := by
    by_contra hn
    exact Set.disjoint_left.mp hdis hin ⟨z,⟨hz,hn⟩,heq.symm⟩
  exact (original_beta_collar_injective room hp hzP heq).symm

theorem integer_old_pair_endpoints_outside (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta))) :
    ∀ p∈selfPairs B.beta complexLens,p.1∉insertedRectangle τ ε ∧ p.2∉insertedRectangle τ ε := by
  intro p hp
  rcases hp with ⟨hx,hy,hne,he⟩
  constructor
  · rintro ⟨q,hq,hval⟩
    have hh := integer_old_rectangle_preimage room m hf hg hdis q hq p.2 hy (hval ▸ he)
    exact hne (hval.symm.trans hh.symm)
  · rintro ⟨q,hq,hval⟩
    have hh := integer_old_rectangle_preimage room m hf hg hdis q hq p.1 hx (hval ▸ he.symm)
    exact hne (hh.trans hval)

theorem integer_native_injOn (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V) :
    InjOn (multiNative room τ ε m) rectangle := by
  intro q hq p hp he
  apply (integerFrequencyGeometryTarget_holds.2.2 m).2.2.1 hq.2.1 hp.2.1
  apply affine_injective hf.1
  exact room.chart.injOn ((hf.2.2.2.2.1 q (hf.2.2.1 hq)).2.1)
    ((hf.2.2.2.2.1 p (hf.2.2.1 hp)).2.1) he
#print axioms integer_old_pair_endpoints_outside
end Poincare4D.ActualIntegerPostInsertionLedger
