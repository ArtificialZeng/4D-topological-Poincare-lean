import ActualFirstSuccessorComposite
import ActualUpperParentConnector

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (Ambient portRadius normalRadius)
open SmoothStageLead
open PlacementContractR3 (Stage blockIn physicalBoundary)

variable (T : LevelTree) (v : Vertex T 6)

abbrev FirstParentOutsideSource := FiniteNormalGerms.outsideSource (T.kinkCount 6 v)

def firstParentOutsideChart : C(FirstParentOutsideSource T v,Branch T v 1) :=
  (branchBlock T v (Nat.zero_le 1) ⟨v,rfl⟩).comp
    ⟨FiniteNormalGerms.outsideChart (T.sign 6 v),(FiniteNormalGerms.isOpenEmbedding_outsideChart _).continuous⟩

theorem firstParentOutsideChart_isOpenEmbedding :
    IsOpenEmbedding (firstParentOutsideChart T v) := by
  let j := stageBlockMap T 7 6 (by decide) v none
  have h : IsOpenEmbedding j := isOpenEmbedding_stageBlockMap T 7 6 (by decide) v none
  refine ⟨IsEmbedding.of_comp (firstParentOutsideChart T v).continuous continuous_subtype_val h.isEmbedding,?_⟩
  have he : range (firstParentOutsideChart T v) = Subtype.val ⁻¹' range j := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p,rfl⟩
    · rintro ⟨p,hp⟩
      exact ⟨p,Subtype.ext hp⟩
  rw [he]
  exact h.isOpen_range.preimage continuous_subtype_val

theorem firstParentOutsideChart_off_boundary (p : FirstParentOutsideSource T v) :
    (firstParentOutsideChart T v p).val ∉ physicalBoundary T 7 :=
  interiorImage_not_physicalBoundary T 7 6 (by decide) v
    (stageBlockMap_mem T 7 6 (by decide) v none p)

private theorem parentOutsideRect {x y : ℝ} {z : ℂ}
    (hx : x ∈ ParentBackbone T v) (hy : y ∈ Ioc portRadius 1) (hz : ‖z‖ < normalRadius) :
    ((⟨x,y⟩ : ℂ),z) ∈ FirstParentOutsideSource T v := by
  change (‖(⟨x,y⟩ : ℂ)‖ < FiniteKinkPorts.outerRadius _ ∧
    ∀ a : FiniteKinkPorts.Label (T.kinkCount 6 v),
      portRadius < dist ⟨x,y⟩ (FiniteKinkPorts.center a)) ∧ _
  have hy0 := le_of_lt ((by norm_num : (0 : ℝ) < portRadius).trans hy.1)
  refine ⟨⟨?_,?_⟩,hz⟩
  · rw [show (⟨x,y⟩ : ℂ) = (x:ℂ) + (y:ℂ)*Complex.I by apply Complex.ext <;> simp]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hx.1,Real.norm_of_nonneg hy0]
    unfold FiniteKinkPorts.outerRadius
    linarith [hx.2,hy.2]
  · intro a
    rw [dist_eq_norm]
    have h := Complex.abs_im_le_norm ((⟨x,y⟩ : ℂ) - FiniteKinkPorts.center a)
    change |y - (FiniteKinkPorts.center a).im| ≤ _ at h
    rw [show (FiniteKinkPorts.center a).im = 0 by rfl,sub_zero,abs_of_nonneg hy0] at h
    exact hy.1.trans_le h

def firstSpineBackbonePoint (x : ParentBackbone T v) : FirstSuccessorComplex T v :=
  firstSuccessorParentCell T v
    (adjunctionLower (i := firstLegTip T v) (firstCombExit T v)
      (adjunctionLower (i := firstLegTip T v) (firstBranchFoot T v) x))

def firstSpineLegPoint (w : BranchVertex T v 1) (t : I) : FirstSuccessorComplex T v :=
  firstSuccessorParentCell T v
    (adjunctionLower (i := firstLegTip T v) (firstCombExit T v)
      (adjunctionCell (firstLegTip T v) (firstBranchFoot T v) (w,t)))

theorem firstSpineBackbone_chart_read (x : ParentBackbone T v) :
    ∃ p : FirstParentOutsideSource T v,
      p.val = (⟨(x:ℝ),1⟩,0) ∧
      firstSuccessorComplexMap T v (firstSpineBackbonePoint T v x) = firstParentOutsideChart T v p := by
  refine ⟨⟨_, parentOutsideRect T v x.property (by norm_num [portRadius]) (by norm_num [normalRadius])⟩,rfl,?_⟩
  rfl

theorem firstSpineLeg_chart_read (w : BranchVertex T v 1) (t : I) :
    ∃ p : FirstParentOutsideSource T v, p.val = firstBranchCoord T v w t ∧
      firstSuccessorComplexMap T v (firstSpineLegPoint T v w t) = firstParentOutsideChart T v p := by
  let a := firstOutsideExit T v w
  have hlo : portRadius < a.val.1.im := by
    rw [firstOutsideExit_base]
    exact firstOutsideBase_height_pos T v w (t := 1) entryOne_ne_zero
  have hhi : a.val.1.im < 1 := by
    rw [firstOutsideExit_base]
    exact (firstOutsideBase_height T v w 1).trans_lt (by norm_num)
  have htn : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have htn' : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  have hcoord : firstBranchCoord T v w t ∈ FirstParentOutsideSource T v := by
    refine parentOutsideRect T v (firstBranchFoot T v w).2 ?_ ?_
    · change portRadius < (1-(t:ℝ))*a.val.1.im+(t:ℝ) ∧
          (1-(t:ℝ))*a.val.1.im+(t:ℝ) ≤ 1
      have hdiff := mul_nonneg t.2.1 (sub_nonneg.mpr hhi.le)
      have habove := mul_nonneg htn (sub_nonneg.mpr hhi.le)
      exact ⟨by nlinarith,by nlinarith⟩
    · rw [norm_smul,Real.norm_of_nonneg htn]
      exact (mul_le_of_le_one_left (norm_nonneg _) htn').trans_lt a.2.2
  exact ⟨⟨_,hcoord⟩,rfl,rfl⟩

def firstBackboneVertexCoord (w : BranchVertex T v 1) : Ambient :=
  (⟨(firstBranchFoot T v w:ℝ),1⟩,0)

def firstBackboneLegDirection (w : BranchVertex T v 1) : Ambient :=
  let p := (firstOutsideExit T v w).val
  (⟨0,p.1.im-1⟩,p.2)

/-- The ray from a parent backbone vertex has strictly negative base-height
component, while both backbone directions have zero height component. -/
theorem firstBackboneLegDirection_transverse (w : BranchVertex T v 1) :
    (firstBackboneLegDirection T v w).1.im < 0 := by
  change (firstOutsideExit T v w).val.1.im - 1 < 0
  rw [firstOutsideExit_base]
  exact sub_neg.mpr ((firstOutsideBase_height T v w 1).trans_lt (by norm_num))

theorem firstSpineLeg_affine (w : BranchVertex T v 1) (t : I) :
    firstBranchCoord T v w t =
      firstBackboneVertexCoord T v w + (1-(t:ℝ)) • firstBackboneLegDirection T v w := by
  apply Prod.ext
  · apply Complex.ext
    · simp [firstBranchCoord,firstBackboneVertexCoord,firstBackboneLegDirection,firstBranchFoot]
    · simp [firstBranchCoord,firstBackboneVertexCoord,firstBackboneLegDirection]
      ring
  · simp [firstBranchCoord,firstBackboneVertexCoord,firstBackboneLegDirection]

end Poincare4D.ActualMitosis
