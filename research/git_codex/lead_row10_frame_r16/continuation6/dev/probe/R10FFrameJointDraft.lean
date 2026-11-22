import R10FHalfspaceBoundaryR43
import R10FIntrinsicInteriorR43
import R10FPositiveExteriorR42
import R10FFrameR42
import R10FProtectedEngulfingR43
import R10FProperFromBareR43

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociationR4
open ActualOffLimitStage
open GlobalSelfPlumbing (normalRadius)
open FiniteKinkPorts (outerRadius)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open R41 R42

private theorem rootMark_val {T : LevelTree} (hT : NoTerminalVertices T) (m : ℕ)
    (a : RootTorus T) : (rootMark T m a).val = standardMark (rootKinks T) a :=
  (ActualStableStage.definingData T hT).finite_root m a

theorem stage_interior_base_lt {T : LevelTree} {m : ℕ} (G : SmoothStage T m)
    {x : Stage T m} (hx : x ∉ physicalBoundary T m) :
    ‖x.val.1.val‖ < outerRadius (rootKinks T) := by
  letI := G.charts
  let f : Stage T m → ℂ × ℂ := ambientHandle ∘ Subtype.val
  have ef : IsEmbedding f := (ambientHandle_embedding T).comp IsEmbedding.subtypeVal
  rw [← G.boundary_eq] at hx
  have hi := equal_dim_interior_range ef.continuous ef.injective
    (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx)
  have hs : range f ⊆ closedBall (0 : ℂ) (outerRadius (rootKinks T)) ×ˢ (univ : Set ℂ) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨z.val.1.property,mem_univ _⟩
  have h := interior_mono hs hi
  rw [interior_prod_eq,interior_closedBall _ (FiniteKinkPorts.outerRadius_pos _).ne'] at h
  exact mem_ball_zero_iff.mp h.1

theorem physicalBoundary_iff_root_on_stable {T : LevelTree} (hT : NoTerminalVertices T)
    {m : ℕ} (x : offStageDomain hT m m) (hx : ‖x.val.val.2.val‖ < normalRadius) :
    x.val ∈ physicalBoundary T m ↔ x.val ∈ range (rootMark T m) := by
  let G := (ActualStableStage.definingData T hT).smoothStage m
  constructor
  · intro hb
    have he : ‖x.val.val.1.val‖ = outerRadius (rootKinks T) := by
      apply le_antisymm (mem_closedBall_zero_iff.mp x.val.val.1.property)
      apply le_of_not_gt
      intro h
      exact raw_ambient_germ_is_interior G (ambient_stage_germ hT x h hx) hb
    let a : RootTorus T := ⟨⟨x.val.val.1.val,mem_sphere_zero_iff_norm.mpr he⟩,x.val.val.2⟩
    exact ⟨a,Subtype.ext (rootMark_val hT m a)⟩
  · rintro ⟨a,ha⟩
    by_contra h
    have hi := stage_interior_base_lt G h
    have he := congrArg (fun y : FullHandle T => ‖y.1.val‖) ((congrArg Subtype.val ha).symm.trans
      (rootMark_val hT m a))
    exact hi.ne (he.trans (mem_sphere_zero_iff_norm.mp a.1.property))

variable {Q : LevelTree} {hQ : NoTerminalVertices Q} {P : PlacementFamilyLeaf}
  {E : RelativeEngulfingLeaf P} (I : IterationData P E Q hQ)

theorem initial_hostBoundary_iff_root (x : Stage I.tree 5) :
    I.finite 0 x ∈ physicalBoundary Q 5 ↔ x ∈ range (rootMark I.tree 5) := by
  constructor
  · intro hx
    have h : I.finite 0 x ∈ range (rootMark Q 5) := initial_image_boundary I ▸ ⟨mem_range_self x,hx⟩
    obtain ⟨a,ha⟩ := h
    exact ⟨I.root.full a,(I.finite_embedding 0).injective ((I.root_read a).trans ha)⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := I.root.full.surjective a
    rw [I.root_read b]
    have h : rootMark Q 5 b ∈ range (I.finite 0) ∩ physicalBoundary Q 5 :=
      (initial_image_boundary I).symm ▸ mem_range_self b
    exact h.2

theorem negativeRootExposure : NegativeRootExposureLeaf I := by
  rintro _ ⟨a,rfl⟩ hpos
  let k := rootMark I.tree 5 a
  have hk : finiteInKR4 I.defining 5 k = I.defining.closedAttaching a :=
    congrArg I.defining.q (I.defining.finite_root 5 a)
  have hN : ‖k.val.2.val‖ < normalRadius := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp k.val.2.property) ?_
    intro h
    exact hpos (hk ▸ (finite_positive_iff_norm I.infinite 5 k).mpr h)
  have hk' : stageMap I.tree (by decide : 4 ≤ 5) (rootMark I.tree 4 a) = k :=
    Subtype.ext ((rootMark_val I.infinite 4 a).trans (rootMark_val I.infinite 5 a).symm)
  have hO : k ∈ offStageDomain I.infinite 5 5 :=
    hk' ▸ stageMap_succ_mem_offStageDomain I.infinite 4 (rootMark I.tree 4 a)
  let W := (offStageDomain I.infinite 5 5 : Set (Stage I.tree 5)) ∩
    {z | ‖z.val.2.val‖ < normalRadius}
  have hW : IsOpen W := (offStageDomain I.infinite 5 5).isOpen.inter
    (isOpen_lt ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm)
      continuous_const)
  refine ⟨0,k,hk,?_⟩
  apply interior_range_of_local_boundary_reflection (I.defining.smoothStage 5)
    (sourceHost Q hQ).smoothStage (I.finite 0) (I.finite_embedding 0) hW ⟨hO,hN⟩
  intro z hz
  exact (initial_hostBoundary_iff_root I z).trans
    (physicalBoundary_iff_root_on_stable I.infinite ⟨z,hz.1⟩ hz.2).symm

end Poincare4D.R10F.R43
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open JointAssociation (OrderedAssociation)
open JointAssociationR4 ActualBetaDesignR4
open R41 R42
open R10F (MeetingChoice)
open R10F.Corrected (FramedTower)

def protectedEngulfing {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P) :
    RelativeEngulfingLeaf P :=
  (relativeEngulfing_with_interior_balls P U).choose

theorem protectedEngulfing_balls {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P) :
    EngulfingBallsInInterior (protectedEngulfing U) :=
  (relativeEngulfing_with_interior_balls P U).choose_spec

theorem frontierControl_iff_initial_ball_boundary {Q : LevelTree}
    {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P}
    (I : IterationData P E Q hQ) (C : IterationControl I) :
    FrontierControlLeaf I ↔ InitialBallBoundaryLeaf I :=
  ⟨fun h => (host_boundary_iff_balls I).1 h.host_boundary,
    frontierControl_of_negative_and_initial_balls I C (negativeRootExposure I)⟩

theorem frontierControl_of_interior_engulfing {Q : LevelTree}
    {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (H : EngulfingBallsInInterior E)
    (I : IterationData P E Q hQ) (C : IterationControl I) : FrontierControlLeaf I :=
  (frontierControl_iff_initial_ball_boundary I C).2 (initialBallBoundary_of_interior_balls H I)

theorem frontierControl_of_protected_engulfing {Q : LevelTree}
    {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P)
    (J : FiniteBallIterationLeaf P (protectedEngulfing U) Q hQ) :
    FrontierControlLeaf J.selected :=
  frontierControl_of_interior_engulfing (protectedEngulfing_balls U) J.selected J.selected_control

theorem gapAvoidsPositive_iff_bareGap_compact {T : LevelTree} {O : OrderedAssociation T}
    {D : PlacementContractR3.SBDefiningData T} {Y : Type} [MetricSpace Y]
    (M : MeetingR4 O D Y) (Dactual : R10F.DefinesActual D) :
    GapAvoidsPositiveLeaf M ↔ BareGapCompactLeaf M :=
  (proper_iff_avoids_positive M Dactual).symm.trans (proper_iff_bareGap_compact M Dactual)

/-- The protected chart route fixes the construction of the engulfing family.
It supplies the frontier proof on the actual corrected stage from the selected
finite iteration. -/
theorem row10Target_of_protected_engulfing_leaves {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q} (F : FramedTower N Q)
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P)
    (J : FiniteBallIterationLeaf P (protectedEngulfing U) Q hQ)
    (Charts : RegularReadLeaf J.selected) :
    let Bdry := frontierControl_of_protected_engulfing U J
    let S₅₁ : R41.SourceChoice Q hQ := R41.sourceOfLeaves J Bdry (regularChart_of_regular_read J.selected Charts)
    ∀ (L : R41.MarkedLiftLeaf F S₅₁)
      (O : OrderedAssociation S₅₁.source.tree)
      (S : R41.MarkedSiblingFamily O)
      (B : R41.BranchChartFamily O S₅₁.source.defining)
      (Fork : R41.ForkExtensionFamily S B)
      (M : MeetingChoice O S₅₁.source.defining)
      (_Frontier : letI := M.metric;
        R41.BranchBinding (R41.geometry_of_siblings_and_forks Fork) M.meeting)
      (Bind : letI := M.metric;
        R41.FullCollarBinding M.meeting (R41.placementOf (R41.MarkedLiftLeaf.mark S₅₁ L) S₅₁.source
          (R41.MarkedLiftLeaf.lift S₅₁ L)))
      (Gaps : letI := M.metric; BareGapCompactLeaf M.meeting)
      (SphereSource : letI := M.metric; SphereSourceLeaf M.meeting.B S₅₁.defining_actual)
      (B8 : letI := M.metric; SphereResidualOn M.meeting.B SphereSource.chart
        (targetOnPlacement S₅₁.source S₅₁.defining_actual (R41.MarkedLiftLeaf.mark S₅₁ L)
          (R41.MarkedLiftLeaf.lift S₅₁ L) M.meeting Bind (geometryOfProperSep M.meeting.B
            ((proper_iff_bareGap_compact M.meeting S₅₁.defining_actual).2 Gaps)
            (sep_of_meeting M.meeting)))),
      R41.row10Target F hQ := by
  intro Bdry S₅₁ L O S B Fork M Frontier Bind Gaps SphereSource B8
  letI := M.metric
  have hGaps := (gapAvoidsPositive_iff_bareGap_compact M.meeting S₅₁.defining_actual).2 Gaps
  exact R42.row10Target_of_named_leaves F P (protectedEngulfing U) J Bdry Charts
    L O S B Fork M Frontier Bind hGaps SphereSource B8

end Poincare4D.R10F.R43
