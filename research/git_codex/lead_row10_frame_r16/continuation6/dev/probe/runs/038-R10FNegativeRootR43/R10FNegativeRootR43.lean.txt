import R10FHalfspaceBoundaryR43
import R10FIntrinsicInteriorR43
import R10FPositiveExteriorR42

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
