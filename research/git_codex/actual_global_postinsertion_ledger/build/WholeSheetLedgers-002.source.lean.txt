import SelfPairLedger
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



theorem old_baseline_first_sheet (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hn : nativeLaws room τ ε V) (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) :
    B.beta (sourceMap τ ε q)∈range (normalSlice O T a) ↔ q.2=0 := by
  have hb : nativeBaseline room τ ε q=B.beta (sourceMap τ ε q) := hn.2 q hq
  rw [←hb]
  change room.chart (affine τ ε (straightBaseline q))∈range (normalSlice O T a) ↔ _
  rw [room.sheet _ ((hf.2.2.2.2.1 q (hf.2.2.1 hq)).1)]
  simp [affine,straightBaseline,hf.1.ne']

theorem sourceMap_crossing_iff {τ ε : ℝ} (he : 0<ε) (q : ActualBoundaryTwistStrip.Plane) :
    sourceMap τ ε q=sourceMap τ ε (τ,1/2) ↔ q.1=τ ∧ q.2=1/2 := by
  constructor
  · intro hh
    have hp := (sourceHomeomorph τ ε he).injective hh
    exact ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩
  · rintro ⟨h1,h2⟩
    exact congrArg (sourceMap τ ε) (Prod.ext h1 h2)

theorem replacement_whole_sheet_ledgers (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hn : nativeLaws room τ ε V) (hg : originalGermLaws room τ ε V)
    (hOther : Disjoint U (range (normalSlice Q S b)))
    (h0 : 1/4<τ) (h1 : τ<3/4) (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D) (sg : Bool) :
    (∀ z∈complexLens,
      (replacement room τ ε η D sg z∈range (normalSlice O T a) ↔
        B.beta z∈range (normalSlice O T a) ∨ z=sourceMap τ ε (τ,1/2))) ∧
    B.beta (sourceMap τ ε (τ,1/2))∉range (normalSlice O T a) ∧
    (∀ z∈complexLens,
      (replacement room τ ε η D sg z∈range (normalSlice Q S b) ↔
        B.beta z∈range (normalSlice Q S b))) := by
  have hc : (τ,(1/2:ℝ))∈rectangle := ⟨⟨by linarith,by linarith⟩,⟨by norm_num,by norm_num⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro z hz
    by_cases hr : z∈insertedRectangle τ ε
    · obtain ⟨q,hq,rfl⟩ := hr
      rw [replacement_rectangle room hf.1 hη hrect sg q hq,
        old_baseline_first_sheet room hf hn q hq,sourceMap_crossing_iff hf.1]
      obtain ⟨_,_,_,_,hsheet,_,_,_⟩ := hn.1 sg
      simpa only [Prod.mk.eta] using hsheet q.1 q.2 hq.1.1 hq.1.2 hq.2.1 hq.2.2
    · have hnz : z≠sourceMap τ ε (τ,1/2) := by
        intro he; apply hr; exact ⟨(τ,1/2),hc,he.symm⟩
      rw [replacement_outside_rectangle room hf hη hg hDV sg ⟨hz,hr⟩]
      simp only [hnz,or_false]
  · rw [old_baseline_first_sheet room hf hn _ hc]
    norm_num
  · intro z hz
    by_cases hr : z∈insertedRectangle τ ε
    · obtain ⟨q,hq,rfl⟩ := hr
      have hnew : nativePatch room τ ε sg q∉range (normalSlice Q S b) :=
        fun h=>Set.disjoint_left.mp hOther ((hf.2.2.2.2.2.1 q hq).2 sg) h
      have hold : B.beta (sourceMap τ ε q)∉range (normalSlice Q S b) := by
        have hb : nativeBaseline room τ ε q=B.beta (sourceMap τ ε q) := hn.2 q hq
        rw [←hb]
        exact fun h=>Set.disjoint_left.mp hOther ((hf.2.2.2.2.2.1 q hq).1) h
      rw [replacement_rectangle room hf.1 hη hrect sg q hq]
      simp only [hnew,hold]
    · rw [replacement_outside_rectangle room hf hη hg hDV sg ⟨hz,hr⟩]
end Poincare4D.ActualGlobalPostInsertionLedger
