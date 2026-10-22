import OldRectangle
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



theorem support_lens_subset_rectangle {τ ε η : ℝ} (he : 0<ε) {z : ℂ}
    (hz : z∈complexLens) (hs : inverseSource τ ε z∈sourceSupport η) : z∈insertedRectangle τ ε := by
  have hv := source_lens_side he (inverseSource τ ε z) (by rw [source_inverse he]; exact hz)
  refine ⟨inverseSource τ ε z,?_,source_inverse he z⟩
  exact ⟨⟨by linarith [hs.1.1],by linarith [hs.1.2]⟩,⟨hv,by linarith [hs.2.2]⟩⟩

theorem replacement_outside_rectangle (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hη : 0<η) (hg : originalGermLaws room τ ε V) (hDV : D⊆V) (sg : Bool) :
    EqOn (replacement room τ ε η D sg) B.beta (complexLens \ insertedRectangle τ ε) := by
  intro z hz
  exact replacement_old room hf.1 hη hg hDV sg z (fun hs=>hz.2 (support_lens_subset_rectangle hf.1 hz.1 hs))

theorem replacement_rectangle_preimage (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hn : nativeLaws room τ ε V) (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D) (sg : Bool)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) (z : ℂ) (hz : z∈complexLens)
    (heq : replacement room τ ε η D sg (sourceMap τ ε q)=replacement room τ ε η D sg z) :
    sourceMap τ ε q=z := by
  by_cases hzin : z∈insertedRectangle τ ε
  · obtain ⟨p,hp,rfl⟩ := hzin
    rw [replacement_rectangle room hf.1 hη hrect sg q hq,
      replacement_rectangle room hf.1 hη hrect sg p hp] at heq
    exact congrArg (sourceMap τ ε) ((hn.1 sg).2.1 hq hp heq)
  · rw [replacement_rectangle room hf.1 hη hrect sg q hq,
      replacement_outside_rectangle room hf hη hg hDV sg ⟨hz,hzin⟩] at heq
    exact ((same_fitting_collision room hf hg hdis sg q hq z hz).mp heq).1.symm

theorem replacement_pair_endpoints_outside (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hn : nativeLaws room τ ε V) (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D) (sg : Bool) :
    ∀ p∈selfPairs (replacement room τ ε η D sg) complexLens,
      p.1∉insertedRectangle τ ε ∧ p.2∉insertedRectangle τ ε := by
  intro p hp
  rcases hp with ⟨hx,hy,hne,he⟩
  constructor
  · rintro ⟨q,hq,hval⟩
    have hh := replacement_rectangle_preimage room hf hn hg hdis hη hDV hrect sg q hq p.2 hy (hval ▸ he)
    exact hne (hval.symm.trans hh)
  · rintro ⟨q,hq,hval⟩
    have hh := replacement_rectangle_preimage room hf hn hg hdis hη hDV hrect sg q hq p.1 hx (hval ▸ he.symm)
    exact hne (hh.symm.trans hval)

theorem replacement_selfPairs (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hn : nativeLaws room τ ε V) (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D) (sg : Bool) :
    selfPairs (replacement room τ ε η D sg) complexLens=selfPairs B.beta complexLens := by
  ext p
  constructor
  · intro hp
    have hout := replacement_pair_endpoints_outside room hf hn hg hdis hη hDV hrect sg p hp
    rcases hp with ⟨hx,hy,hne,he⟩
    refine ⟨hx,hy,hne,?_⟩
    rw [replacement_outside_rectangle room hf hη hg hDV sg ⟨hx,hout.1⟩,
      replacement_outside_rectangle room hf hη hg hDV sg ⟨hy,hout.2⟩] at he
    exact he
  · intro hp
    have hout := old_pair_endpoints_outside room hf hg hdis p hp
    rcases hp with ⟨hx,hy,hne,he⟩
    refine ⟨hx,hy,hne,?_⟩
    rw [replacement_outside_rectangle room hf hη hg hDV sg ⟨hx,hout.1⟩,
      replacement_outside_rectangle room hf hη hg hDV sg ⟨hy,hout.2⟩]
    exact he

theorem replacement_germ_outside_rectangle (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hg : originalGermLaws room τ ε V) (hη : 0<η) (hDV : D⊆V) (sg : Bool)
    {z : ℂ} (hz : z∈complexLens) (hout : z∉insertedRectangle τ ε) :
    replacement room τ ε η D sg =ᶠ[𝓝 z] B.beta := by
  have hs : inverseSource τ ε z∉sourceSupport η := fun h=>hout (support_lens_subset_rectangle hf.1 hz h)
  have hc : IsClosed (sourceSupport η) := (isCompact_Icc.prod isCompact_Icc).isClosed
  filter_upwards [(hc.isOpen_compl.preimage (inverseSource_smooth τ ε).continuous).mem_nhds hs] with w hw
  exact replacement_old room hf.1 hη hg hDV sg w hw

theorem replacement_old_pair_germs (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (hη : 0<η) (hDV : D⊆V) (sg : Bool) :
    ∀ p∈selfPairs B.beta complexLens,
      replacement room τ ε η D sg =ᶠ[𝓝 p.1] B.beta ∧ replacement room τ ε η D sg =ᶠ[𝓝 p.2] B.beta := by
  intro p hp
  have hout := old_pair_endpoints_outside room hf hg hdis p hp
  exact ⟨replacement_germ_outside_rectangle room hf hg hη hDV sg hp.1 hout.1,
    replacement_germ_outside_rectangle room hf hg hη hDV sg hp.2.1 hout.2⟩
end Poincare4D.ActualGlobalPostInsertionLedger
