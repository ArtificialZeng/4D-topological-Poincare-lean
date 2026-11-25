import R10XTaperedFrameR2
import R10XRefuteBind

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology TopologicalSpace Filter Function IsManifold
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10X

open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 PlacementContractR4
open ActualOffLimitStage
open JointAssociation (OrderedAssociation unary)
open ActualBetaDesignR4
open R4NonVacuity (unary_nonterminal)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

attribute [local instance] MeetingChoice.metric

local notation "H4" => EuclideanHalfSpace 4

/-- PROPOSED R2 REPAIR FOR `SmoothIterationDataR45`: restricts `finite_smooth` from all of
`Stage base.tree (chunkDepth n)` (where depth-`chunkDepth n` port rims are not yet rounded)
to `offStageDomain base.infinite (chunkDepth n) (chunkDepth n)`. -/
structure SmoothIterationDataR2 (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    (Q : LevelTree) (hQ : NoTerminalVertices Q) where
  base : IterationData P E Q hQ
  finite_smooth : ∀ n (y : Stage base.tree (chunkDepth n)),
    y ∈ offStageDomain base.infinite (chunkDepth n) (chunkDepth n) →
    letI := (base.defining.smoothStage (chunkDepth n)).charts
    letI := (sourceHost Q hQ).smoothStage.charts
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (base.finite n) y ∧
      Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (base.finite n) y)

/-- PROPOSED R2 REPAIR FOR `J`: takes `F : CollaredFramedTowerR2 N Q`,
`CF : AdmissibleClosedFrameLeafR2 F.toRepairedFramedTower`, and `SmoothIterationDataR2`. -/
structure RepairedBallIterationLeafR2
    (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : CollaredFramedTowerR2 N Q) (hQ : NoTerminalVertices Q)
    (CF : AdmissibleClosedFrameLeafR2 F.toRepairedFramedTower) where
  selected : SmoothIterationDataR2 P E Q hQ
  control : RepairedBallControl selected.base
  align : CollarAlignmentR45 Q hQ
  covers_collar : range CF.toClosedFrame.map ⊆
    range (align.move ∘ (selected.base.reads control.toIterationControl).read)

/-- PROPOSED R2 REPAIR FOR `M`/`Bind` ORDERING: meeting choice aligned to the placement `p`
so `range p.collar ⊆ range meeting.B.collar` holds by construction, ruling out cut narrowing. -/
structure CollarAlignedMeetingChoiceR2 {N : Type} [TopologicalSpace N] {Q T : LevelTree}
    {F : Corrected.FramedTower N Q} (O : OrderedAssociation T) (D : SBDefiningData T)
    (p : Corrected.Placement F D.Retained) extends MeetingChoice O D where
  covers_placement_collar : range p.collar ⊆ range toMeetingChoice.meeting.B.collar

theorem smooth_regular_of_smooth_iteration_R2 {Q : LevelTree} {hQ : NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P}
    (I : SmoothIterationDataR2 P E Q hQ) (C : IterationControl I.base) :
    letI := offLimitCharts I.base.infinite
    letI := (sourceHost Q hQ).smoothStage.charts
    SmoothEmbedding4 (fun x : offLimit I.base.infinite => (I.base.reads C).read x.val) := by
  let T := I.base.tree
  let hT := I.base.infinite
  let D := I.base.defining
  let f : offLimit hT → Stage Q 5 := fun x => (I.base.reads C).read x.val
  letI : ChartedSpace H4 (offLimit hT) := offLimitCharts hT
  letI : IsManifold (𝓡∂ 4) ∞ (offLimit hT) := offLimitManifold hT
  letI : ChartedSpace H4 (Stage Q 5) := (sourceHost Q hQ).smoothStage.charts
  letI : IsManifold (𝓡∂ 4) ∞ (Stage Q 5) := (sourceHost Q hQ).smoothStage.manifold
  have hgerm (x : offLimit hT) :
      ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x ∧
        Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x) := by
    obtain ⟨n, k, hk⟩ := regular_chunk_cover I.base x
    letI : ChartedSpace H4 (Stage T (chunkDepth n)) := (D.smoothStage (chunkDepth n)).charts
    letI : IsManifold (𝓡∂ 4) ∞ (Stage T (chunkDepth n)) := (D.smoothStage (chunkDepth n)).manifold
    let c : D.FiniteChart (chunkDepth n) := ⟨chartAt H4 k.val, chart_mem_atlas H4 k.val⟩
    let e₀ := offLimitChart hT (chunkDepth n) c
    let e₁ := c.val
    have ha₀ : e₀ ∈ maximalAtlas (𝓡∂ 4) ∞ (offLimit hT) :=
      subset_maximalAtlas (⟨⟨chunkDepth n, c⟩, rfl⟩ : e₀ ∈ (offLimitCharts hT).atlas)
    have ha₁ : e₁ ∈ maximalAtlas (𝓡∂ 4) ∞ (Stage T (chunkDepth n)) :=
      subset_maximalAtlas c.property
    let φ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (offLimit hT) H4 ∞ :=
      { __ := e₀
        contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha₀
        contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha₀ }
    let ψ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (Stage T (chunkDepth n)) H4 ∞ :=
      { __ := e₁
        contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha₁
        contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha₁ }
    let χ := φ.trans ψ.symm
    have hx₀ : x ∈ e₀.source := by
      rw [offLimitChart_source]
      exact ⟨k, mem_chart_source H4 k.val, hk⟩
    have he₀x : e₀ x = e₁ k.val := by
      rw [← hk]
      exact offLimitChart_apply hT (chunkDepth n) c k
    have hx_src : x ∈ χ.source := by
      refine ⟨hx₀, ?_⟩
      change e₀ x ∈ e₁.target
      rw [he₀x]
      exact e₁.map_source (mem_chart_source H4 k.val)
    have hχx : χ x = k.val := by
      change e₁.symm (e₀ x) = k.val
      rw [he₀x, e₁.left_inv (mem_chart_source H4 k.val)]
    have hread : (I.base.finite n ∘ χ) =ᶠ[𝓝 x] f := by
      filter_upwards [χ.open_source.mem_nhds hx_src] with y hy
      obtain ⟨u, hu, rfl⟩ :=
        (Set.ext_iff.mp (offLimitChart_source hT (chunkDepth n) c) y).mp hy.1
      have hχu : χ (offLimitPoint hT (chunkDepth n) u) = u.val := by
        change e₁.symm (e₀ (offLimitPoint hT (chunkDepth n) u)) = u.val
        rw [offLimitChart_apply hT (chunkDepth n) c u, e₁.left_inv hu]
      change I.base.finite n (χ (offLimitPoint hT (chunkDepth n) u)) =
        (I.base.reads C).read (offLimitPoint hT (chunkDepth n) u).val
      rw [hχu]
      exact (I.base.finite_read C n u.val).symm
    have hld : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ χ x :=
      ⟨χ, hx_src, fun _ _ => rfl⟩
    have hχ_sm : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ χ x := hld.contMDiffAt
    have hχ_inj : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) χ x) :=
      (hld.mfderivToContinuousLinearEquiv (by simp)).injective
    have hfin := I.finite_smooth n (χ x) (hχx ▸ k.property)
    have hcomp_sm : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (I.base.finite n ∘ χ) x :=
      hfin.1.comp x hχ_sm
    have hcomp_inj : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (I.base.finite n ∘ χ) x) := by
      rw [mfderiv_comp x (hfin.1.mdifferentiableAt (by simp))
        (hχ_sm.mdifferentiableAt (by simp))]
      exact hfin.2.comp hχ_inj
    refine ⟨hcomp_sm.congr_of_eventuallyEq hread.symm, fun u v huv => ?_⟩
    apply hcomp_inj
    rw [hread.mfderiv_eq]
    simp only [ContinuousLinearMap.comp_apply, huv]
  exact ⟨fun x => (hgerm x).1, (I.base.read_embedding C).isEmbedding.comp IsEmbedding.subtypeVal,
    fun x => (hgerm x).2⟩

theorem smooth_retained_of_smooth_iteration_R2 {Q : LevelTree} {hQ : NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P}
    (I : SmoothIterationDataR2 P E Q hQ) (C : IterationControl I.base) :
    letI := ActualStableStage.retainedCharts I.base.infinite
    letI := (sourceHost Q hQ).smoothStage.charts
    SmoothEmbedding4 (fun x : I.base.defining.Retained => (I.base.reads C).read x.val) := by
  letI := ActualStableStage.retainedCharts I.base.infinite
  letI := offLimitCharts I.base.infinite
  letI := (sourceHost Q hQ).smoothStage.charts
  have hreg := smooth_regular_of_smooth_iteration_R2 I C
  have hret := retainedIntoOffLimit_smoothEmbedding I.base.infinite
  refine ⟨hreg.1.comp hret.1, hreg.2.1.comp hret.2.1, fun x => ?_⟩
  change Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4)
    ((fun y : offLimit I.base.infinite => (I.base.reads C).read y.val) ∘
      retainedIntoOffLimit I.base.infinite) x)
  rw [mfderiv_comp x (hreg.1.contMDiffAt.mdifferentiableAt (by simp))
    (hret.1.contMDiffAt.mdifferentiableAt (by simp))]
  exact (hreg.2.2 _).comp (hret.2.2 x)

def sourceOfRepairedIterationR2 {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {hQ : NoTerminalVertices Q} {F : CollaredFramedTowerR2 N Q}
    {CF : AdmissibleClosedFrameLeafR2 F.toRepairedFramedTower}
    {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR2 P (protectedEngulfingR45 U) F hQ CF) :
    R41.SourceChoice Q hQ :=
  let I := J.selected
  let C := J.control.toIterationControl I.base
  let Bdry := frontierControl_of_interior_engulfing (protectedEngulfingR45_interior U) I.base C
  let S₀ : R41.SourcePlacement (sourceHost Q hQ) :=
    { tree := I.base.tree
      defining := I.base.defining
      geometry := explicitRetainedGeometryR4 I.base.tree I.base.infinite
      intoTower := (I.base.reads C).read
      embedding := (I.base.read_embedding C).isEmbedding
      negative_eq := I.base.negative_eq C
      boundary_meet := I.base.boundary_meet C Bdry
      stage_frontier := I.base.frontier_eq C Bdry
      three_spines := I.base.spine_read C
      smooth_retained := smooth_retained_of_smooth_iteration_R2 I C
      smooth_regular := smooth_regular_of_smooth_iteration_R2 I C }
  ⟨transportSourcePlacement J.align S₀, rfl⟩

def markedLift_of_repaired_iteration_R2 {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {hQ : NoTerminalVertices Q} {F : CollaredFramedTowerR2 N Q}
    {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P)
    (CF : AdmissibleClosedFrameLeafR2 F.toRepairedFramedTower)
    (J : RepairedBallIterationLeafR2 P (protectedEngulfingR45 U) F hQ CF) :
    MarkedLiftLeaf F.base (sourceOfRepairedIterationR2 U J) where
  frame := CF.toClosedFrame
  covers := liftConditions_of_closed_range_R45 CF.toClosedFrame
    (sourceOfRepairedIterationR2 U J) J.covers_collar

def placementOfRepairedIterationR2 {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {hQ : NoTerminalVertices Q} {F : CollaredFramedTowerR2 N Q}
    {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P)
    (CF : AdmissibleClosedFrameLeafR2 F.toRepairedFramedTower)
    (J : RepairedBallIterationLeafR2 P (protectedEngulfingR45 U) F hQ CF) :
    Corrected.Placement F.base (sourceOfRepairedIterationR2 U J).source.defining.Retained :=
  let S₅₁ := sourceOfRepairedIterationR2 U J
  let L := markedLift_of_repaired_iteration_R2 U CF J
  R41.placementOf (MarkedLiftLeaf.mark S₅₁ L) S₅₁.source (MarkedLiftLeaf.lift S₅₁ L)

/-- PROPOSED REPAIRED TERMINAL REDUCTION (`R2`): replaces `F`, `CF`, `J`, `M` by their repaired
counterparts and re-derives `R41.row10Target F.base hQ`. -/
theorem row10Target_of_named_leaves_R2 {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {hQ : NoTerminalVertices Q} (F : CollaredFramedTowerR2 N Q)
    (CF : AdmissibleClosedFrameLeafR2 F.toRepairedFramedTower)
    (P : PlacementFamilyLeaf)
    (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR2 P (protectedEngulfingR45 U) F hQ CF) :
    let S₅₁ : R41.SourceChoice Q hQ := sourceOfRepairedIterationR2 U J
    let p := placementOfRepairedIterationR2 U CF J
    ∀ (O : OrderedAssociation S₅₁.source.tree)
      (M : CollarAlignedMeetingChoiceR2 O S₅₁.source.defining p)
      (Bind : letI := M.metric; R41.FullCollarBinding M.meeting p)
      (SphereSource : letI := M.metric; SphereSourceLeaf M.meeting.B S₅₁.defining_actual)
      (_B8 : SphereResidualOn M.meeting.B SphereSource.chart
        (targetOnPlacement S₅₁.source S₅₁.defining_actual
          (MarkedLiftLeaf.mark S₅₁ (markedLift_of_repaired_iteration_R2 U CF J))
          (MarkedLiftLeaf.lift S₅₁ (markedLift_of_repaired_iteration_R2 U CF J))
          M.meeting Bind
          (geometryOfProperSep M.meeting.B
            (proper_of_meeting M.meeting S₅₁.defining_actual)
            (sep_of_meeting M.meeting)))),
      R41.row10Target F.base hQ := by
  intro S₅₁ p O M Bind SphereSource B8
  letI := M.metric
  let L := markedLift_of_repaired_iteration_R2 U CF J
  let A := MarkedLiftLeaf.mark S₅₁ L
  let K := MarkedLiftLeaf.lift S₅₁ L
  let g := geometryOfProperSep M.meeting.B
    (proper_of_meeting M.meeting S₅₁.defining_actual)
    (sep_of_meeting M.meeting)
  have hB8 := sphereControl_of_residue S₅₁.source S₅₁.defining_actual A K
    M.meeting Bind g SphereSource B8
  exact ⟨S₅₁, A, K, relativeStandard_of_sphere S₅₁ A K M.meeting Bind g SphereSource hB8⟩

/-- Repaired joint chain proposition using `(taperedCollaredFramedTowerR2 Q, taperedAdmissibleClosedFrameR2 Q)`
so `CF` genuinely satisfies `AdmissibleCollar.boundary_contact` before `P, U, J`. -/
def JointChainPropR2 (Q : LevelTree) (hQ : NoTerminalVertices Q) : Prop :=
  ∃ (F : CollaredFramedTowerR2 (Stage Q 5) Q)
    (CF : AdmissibleClosedFrameLeafR2 F.toRepairedFramedTower)
    (G : GeometricTower Q 5)
    (_pin : Thm51Rows34.R2.BlockPin G),
    G = sourceHost Q hQ ∧
    (∀ z, CF.toClosedFrame.map z ∈ physicalBoundary Q 5 →
      CF.toClosedFrame.map z ∈ range (rootMark Q 5)) ∧
    ∀ (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P)
      (J : RepairedBallIterationLeafR2 P (protectedEngulfingR45 U) F hQ CF),
      let S₅₁ := sourceOfRepairedIterationR2 U J
      let p := placementOfRepairedIterationR2 U CF J
      ∀ (O : OrderedAssociation S₅₁.source.tree)
        (M : CollarAlignedMeetingChoiceR2 O S₅₁.source.defining p)
        (Bind : R41.FullCollarBinding M.meeting p)
        (SphereSource : SphereSourceLeaf M.meeting.B S₅₁.defining_actual)
        (_B8 : SphereResidualOn M.meeting.B SphereSource.chart
          (targetOnPlacement S₅₁.source S₅₁.defining_actual
            (MarkedLiftLeaf.mark S₅₁ (markedLift_of_repaired_iteration_R2 U CF J))
            (MarkedLiftLeaf.lift S₅₁ (markedLift_of_repaired_iteration_R2 U CF J))
            M.meeting Bind
            (geometryOfProperSep M.meeting.B
              (proper_of_meeting M.meeting S₅₁.defining_actual)
              (sep_of_meeting M.meeting)))),
        R41.row10Target F.base hQ

theorem joint_chain_R2 (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    JointChainPropR2 Q hQ :=
  ⟨taperedCollaredFramedTowerR2 Q, taperedAdmissibleClosedFrameR2 Q,
   sourceHost Q hQ, sourceHostPin Q hQ, rfl,
   (taperedAdmissibleClosedFrameR2 Q).boundary_contact,
   fun P U J O M Bind SphereSource B8 =>
     row10Target_of_named_leaves_R2 (taperedCollaredFramedTowerR2 Q)
       (taperedAdmissibleClosedFrameR2 Q) P U J O M Bind SphereSource B8⟩

theorem canonical_joint_chain_R2 : JointChainPropR2 unary unary_nonterminal :=
  joint_chain_R2 unary unary_nonterminal

theorem unaryPos_joint_chain_R2 : JointChainPropR2 unaryPos unaryPos_nonterminal :=
  joint_chain_R2 unaryPos unaryPos_nonterminal

theorem binaryMixed_joint_chain_R2 : JointChainPropR2 binaryMixed binaryMixed_nonterminal :=
  joint_chain_R2 binaryMixed binaryMixed_nonterminal

end Poincare4D.R10X
