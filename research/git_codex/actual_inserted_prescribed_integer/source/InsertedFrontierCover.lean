import InsertedOpenGerms
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualInsertedPrescribedInteger
open ActualTwistedWholePrescribedSection ActualNativeTwistFitting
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


local notation "insInverse" => ActualGlobalBoundaryTwistInsertion.inverseSource
local notation "insSource" => ActualGlobalBoundaryTwistInsertion.sourceMap
local notation "insSupport" => ActualGlobalBoundaryTwistInsertion.sourceSupport
local notation "insReplacement" => ActualGlobalBoundaryTwistInsertion.replacement

theorem frontier_coordinate (p : Frontier) : planeCoordinates (frontierBase p)=p.val :=
  planeCoordinates.apply_symm_apply p.val

/-- A physical frontier point in the true fitting domain has v=0:
v>0 is actually inside the lens by the native room's source-interior law. -/
theorem frontier_source_height_zero (room : NativeRoom A E W F N B) {τ ε : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε)
    (hg : originalGermLaws room τ ε V) (hDV : D⊆V) (p : Frontier)
    (hd : insInverse τ ε (frontierBase p)∈D) :
    (insInverse τ ε (frontierBase p)).2=0 := by
  let q := insInverse τ ε (frontierBase p)
  have hq : insSource τ ε q=(frontierBase p:ℂ) :=
    ActualGlobalBoundaryTwistInsertion.source_inverse he _
  have hfront : planeCoordinates (insSource τ ε q)∈frontier lens := by
    rw [hq,frontier_coordinate];exact p.property
  have hlens : planeCoordinates (insSource τ ε q)∈lens :=
    ActualGlobalBoundaryTwistInsertion.lens_closed.frontier_subset hfront
  have hv := ActualGlobalBoundaryTwistInsertion.source_lens_side he q hlens
  have hb := hg.1 q (hDV hd)
  by_contra hn
  have hvp : 0<q.2 := lt_of_le_of_ne hv (Ne.symm hn)
  have hs := room.source_interior (time τ ε q) (ε*q.2) hb.1
    (mul_pos he hvp) ((le_abs_self _).trans_lt hb.2)
  exact hfront.2 hs

theorem supported_frontier_is_changed_bottom (room : NativeRoom A E W F N B)
    {τ ε η : ℝ} {U : Set X} {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) (hg : originalGermLaws room τ ε V)
    (hKD : insSupport η⊆D) (hDV : D⊆V) (p : Frontier)
    (hp : insInverse τ ε (frontierBase p)∈insSupport η) :
    ChangedBottom room ε τ p := by
  let q := insInverse τ ε (frontierBase p)
  have hv0 : q.2=0 := frontier_source_height_zero room hf.1 hg hDV p (hKD hp)
  have hu : q.1∈Icc (0:ℝ) 1 := ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
  have hrect : q∈rectangle := ⟨hu,by rw [hv0];norm_num⟩
  obtain ⟨hroom,_hscale,_hK,hmid,_hlens,_hint⟩ := hf.2.2.2.2.2.2 q hrect
  obtain ⟨w,hw,hweq⟩ := hmid
  have hpre : w=(ε*q.2,time τ ε q) := lowerRibbonSource.injective hweq
  rw [hpre] at hw
  have htime : time τ ε q∈Icc (0:ℝ) 1 := by
    constructor <;> linarith [hw.2.1,hw.2.2,E.edges.F.width_pos]
  let t : unitInterval := ⟨time τ ε q,htime⟩
  have hmin : endpointRoom E≤E.edges.F.width/16 := min_le_right _ _
  have ht0 : endpointRoom E≤(t:ℝ) := by
    change endpointRoom E≤time τ ε q
    linarith [hw.2.1,E.edges.F.width_pos]
  have ht1 : (t:ℝ)≤1-endpointRoom E := by
    change time τ ε q≤1-endpointRoom E
    linarith [hw.2.2,E.edges.F.width_pos]
  have hq : insSource τ ε q=(frontierBase p:ℂ) :=
    ActualGlobalBoundaryTwistInsertion.source_inverse hf.1 _
  have hplane : lowerRibbonSource (ε*q.2,time τ ε q)=p.val := by
    have hh := congrArg planeCoordinates hq
    simpa only [ActualGlobalBoundaryTwistInsertion.sourceMap,oldSource,
      planeCoordinates.apply_symm_apply,frontier_coordinate] using hh
  rw [hv0,mul_zero,(ribbon_sources_edge (time τ ε q)).1] at hplane
  refine ⟨q.1,hu,t,rfl,ht0,ht1,hroom,Subtype.ext hplane.symm,?_⟩
  change q=(q.1,0)
  exact Prod.ext rfl hv0

theorem actual_frontier_open_cover (room : NativeRoom A E W F N B)
    {τ ε η : ℝ} {U : Set X} {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) (hg : originalGermLaws room τ ε V)
    (hη : 0<η) (hKD : insSupport η⊆D) (hDV : D⊆V) :
    ∀ p : Frontier,(frontierBase p:ℂ)∈unchangedSet τ ε η ∨
      ((frontierBase p:ℂ)∈changedSet τ ε η D ∧ ChangedBottom room ε τ p) := by
  intro p
  by_cases hp : insInverse τ ε (frontierBase p)∈insSupport η
  · right
    have hv0 := frontier_source_height_zero room hf.1 hg hDV p (hKD hp)
    refine ⟨⟨hKD hp,?_⟩,supported_frontier_is_changed_bottom room hf hg hKD hDV p hp⟩
    change -η/2<(insInverse τ ε (frontierBase p)).2
    rw [hv0]
    linarith
  · exact Or.inl hp

end Poincare4D.ActualInsertedPrescribedInteger
