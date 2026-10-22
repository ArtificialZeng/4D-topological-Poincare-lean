import IntegerOldRectangle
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
theorem integer_replacement_outside_rectangle (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (hη : 0<η) (hg : originalGermLaws room τ ε V) (hDV : D⊆V) :
    EqOn (multiReplacement room τ ε η D m) B.beta (complexLens \ insertedRectangle τ ε) := by
  intro z hz
  exact multi_replacement_old room m hf.1 hη hg hDV z (fun hs=>hz.2 (support_lens_subset_rectangle hf.1 hz.1 hs))

theorem integer_replacement_rectangle_preimage (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D) 
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) (z : ℂ) (hz : z∈complexLens)
    (heq : multiReplacement room τ ε η D m (sourceMap τ ε q)=multiReplacement room τ ε η D m z) :
    sourceMap τ ε q=z := by
  by_cases hzin : z∈insertedRectangle τ ε
  · obtain ⟨p,hp,rfl⟩ := hzin
    rw [multi_replacement_rectangle room m hf.1 hη hrect q hq,
      multi_replacement_rectangle room m hf.1 hη hrect p hp] at heq
    exact congrArg (sourceMap τ ε) (integer_native_injOn room m hf hq hp heq)
  · rw [multi_replacement_rectangle room m hf.1 hη hrect q hq,
      integer_replacement_outside_rectangle room m hf hη hg hDV ⟨hz,hzin⟩] at heq
    exact ((integer_same_fitting_collision room m hf hdis q hq z hz).mp heq).1.symm

theorem integer_replacement_pair_endpoints_outside (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D) :
    ∀ p∈selfPairs (multiReplacement room τ ε η D m) complexLens,
      p.1∉insertedRectangle τ ε ∧ p.2∉insertedRectangle τ ε := by
  intro p hp
  rcases hp with ⟨hx,hy,hne,he⟩
  constructor
  · rintro ⟨q,hq,hval⟩
    have hh := integer_replacement_rectangle_preimage room m hf hg hdis hη hDV hrect q hq p.2 hy (hval ▸ he)
    exact hne (hval.symm.trans hh)
  · rintro ⟨q,hq,hval⟩
    have hh := integer_replacement_rectangle_preimage room m hf hg hdis hη hDV hrect q hq p.1 hx (hval ▸ he.symm)
    exact hne (hh.symm.trans hval)

theorem integer_replacement_selfPairs (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D) :
    selfPairs (multiReplacement room τ ε η D m) complexLens=selfPairs B.beta complexLens := by
  ext p
  constructor
  · intro hp
    have hout := integer_replacement_pair_endpoints_outside room m hf hg hdis hη hDV hrect p hp
    rcases hp with ⟨hx,hy,hne,he⟩
    refine ⟨hx,hy,hne,?_⟩
    rw [integer_replacement_outside_rectangle room m hf hη hg hDV ⟨hx,hout.1⟩,
      integer_replacement_outside_rectangle room m hf hη hg hDV ⟨hy,hout.2⟩] at he
    exact he
  · intro hp
    have hout := integer_old_pair_endpoints_outside room m hf hg hdis p hp
    rcases hp with ⟨hx,hy,hne,he⟩
    refine ⟨hx,hy,hne,?_⟩
    rw [integer_replacement_outside_rectangle room m hf hη hg hDV ⟨hx,hout.1⟩,
      integer_replacement_outside_rectangle room m hf hη hg hDV ⟨hy,hout.2⟩]
    exact he

theorem integer_replacement_germ_outside_rectangle (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (hg : originalGermLaws room τ ε V) (hη : 0<η) (hDV : D⊆V) 
    {z : ℂ} (hz : z∈complexLens) (hout : z∉insertedRectangle τ ε) :
    multiReplacement room τ ε η D m =ᶠ[𝓝 z] B.beta := by
  have hs : inverseSource τ ε z∉sourceSupport η := fun h=>hout (support_lens_subset_rectangle hf.1 hz h)
  have hc : IsClosed (sourceSupport η) := (isCompact_Icc.prod isCompact_Icc).isClosed
  filter_upwards [(hc.isOpen_compl.preimage (inverseSource_smooth τ ε).continuous).mem_nhds hs] with w hw
  exact multi_replacement_old room m hf.1 hη hg hDV w hw

theorem integer_replacement_old_pair_germs (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (hη : 0<η) (hDV : D⊆V) :
    ∀ p∈selfPairs B.beta complexLens,
      multiReplacement room τ ε η D m =ᶠ[𝓝 p.1] B.beta ∧ multiReplacement room τ ε η D m =ᶠ[𝓝 p.2] B.beta := by
  intro p hp
  have hout := integer_old_pair_endpoints_outside room m hf hg hdis p hp
  exact ⟨integer_replacement_germ_outside_rectangle room m hf hg hη hDV hp.1 hout.1,
    integer_replacement_germ_outside_rectangle room m hf hg hη hDV hp.2.1 hout.2⟩

#print axioms integer_replacement_selfPairs
end Poincare4D.ActualIntegerPostInsertionLedger
