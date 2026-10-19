import Poincare4D.ActualNormalFieldDerivative
import Poincare4D.CorrectedPlumbingPushOff
import Poincare4D.GlobalPlumbingInteriorCharts

/-! Genuine whole-neighborhood outside-chart coordinates for the actual
corrected quotient map and original core, with no supplied position premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CorrectedPushOffGerms
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingCore GlobalPlumbingPushOff
open GlobalPlumbingInteriorCharts

abbrev ZeroNeighborhood (b : Bool) := ball (NormalSectionZeros.zeroPoint b) (1/8:ℝ)

theorem actualNormal_near (negative b : Bool) (w : Plane) {z : Plane}
    (hz : z∈ZeroNeighborhood b) :
    actualNormal negative w z=NormalSectionLocalIndices.normalGraph negative w z := by
  unfold actualNormal NormalSectionLocalIndices.normalGraph NormalSectionLocalIndices.polynomial
  rw [NormalSectionZeros.field_near_zeroPoint b hz]

theorem quadratic_norm_lt_one {b : Bool} {z : Plane} (hz : z∈ZeroNeighborhood b) :
    ‖NormalSectionLocalIndices.polynomial z‖<1 := by
  have hn:=NormalSectionZeros.near_zeroPoint_norm hz
  have hs : ‖z^2‖≤4 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  calc
    ‖NormalSectionLocalIndices.polynomial z‖=‖z^2+(9/4:Plane)‖/9 := by
      rw [NormalSectionLocalIndices.polynomial,norm_div]; norm_num
    _≤(4+9/4)/9 := div_le_div_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add hs (by norm_num))) (by norm_num)
    _<1 := by norm_num

theorem actualNormal_norm_lt_radius (negative b : Bool) (w : NormalDisk) {z : Plane}
    (hz : z∈ZeroNeighborhood b) : ‖actualNormal negative (w:Plane) z‖<normalRadius := by
  rw [actualNormal_near negative b (w:Plane) hz]
  change ‖(w:Plane)*KinkyPlumbing.planeTwist (!negative) (NormalSectionLocalIndices.polynomial z)‖<normalRadius
  rw [norm_mul,KinkyPlumbing.norm_planeTwist]
  calc
    ‖(w:Plane)‖*‖NormalSectionLocalIndices.polynomial z‖≤normalRadius*‖NormalSectionLocalIndices.polynomial z‖ :=
      mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp w.property) (norm_nonneg _)
    _<normalRadius*1 := mul_lt_mul_of_pos_left (quadratic_norm_lt_one hz) (by norm_num)
    _=normalRadius := mul_one _

def zeroSourceChart (b : Bool) (z : ZeroNeighborhood b) : SourceDisk :=
  ⟨z,mem_closedBall_zero_iff.mpr (by have h:=NormalSectionZeros.near_zeroPoint_norm z.property; linarith)⟩

theorem isOpenEmbedding_zeroSourceChart (b : Bool) : IsOpenEmbedding (zeroSourceChart b) := by
  have hm : MapsTo (Homeomorph.refl Plane) (ZeroNeighborhood b) (closedBall (0:Plane) 3) := by
    intro z hz
    exact (zeroSourceChart b ⟨z,hz⟩).property
  exact (Homeomorph.refl Plane).isOpenEmbedding.restrict hm isOpen_ball

def zeroCenter (b : Bool) : ZeroNeighborhood b :=
  ⟨NormalSectionZeros.zeroPoint b,mem_ball_self (by norm_num)⟩

@[simp] theorem zeroSourceChart_center (b : Bool) :
    zeroSourceChart b (zeroCenter b)=NormalSectionZeros.zeroSource b := rfl

def outsideGraphPoint (negative b : Bool) (w : NormalDisk) (z : ZeroNeighborhood b) : outsideSource :=
  ⟨actualGraph negative (w:Plane) z,by
    have hn:=NormalSectionZeros.near_zeroPoint_norm z.property
    have hf:=NormalSectionZeros.near_zeroPoint_far_from_center z.property false
    have ht:=NormalSectionZeros.near_zeroPoint_far_from_center z.property true
    refine ⟨by change ‖(z:Plane)‖<3; linarith,?_,?_,actualNormal_norm_lt_radius negative b w z.property⟩
    · change portRadius<dist (z:Plane) 1
      norm_num [GlobalSelfPlumbing.center,portRadius] at hf ⊢
      linarith
    · change portRadius<dist (z:Plane) (-1)
      norm_num [GlobalSelfPlumbing.center,portRadius] at ht ⊢
      linarith⟩

def outsideCorePoint (b : Bool) (z : ZeroNeighborhood b) : outsideSource :=
  ⟨((z:Plane),0),by
    have h:=(outsideGraphPoint false b normalZero z).property
    change ((z:Plane),actualNormal false 0 (z:Plane))∈outsideSource at h
    simpa only [actualNormal,zero_mul] using h⟩

/-- The actual corrected global map, not merely its value at the zero,
has this expression on the entire explicit radius-1/8 source neighborhood. -/
theorem correctedPush_outsideChart (negative b : Bool) (w : NormalDisk) (z : ZeroNeighborhood b) :
    CorrectedPlumbingPushOff.correctedPush negative w (zeroSourceChart b z)=
      outsideChart negative (outsideGraphPoint negative b w z) := by
  have ho : zeroSourceChart b z∈outerPiece :=
    (NormalSectionZeros.near_zeroPoint_mem_outsideBase z.property).1
  rw [CorrectedPlumbingPushOff.correctedPush,
    VariablePlumbingPushOff.sectionPush_on_outerPiece negative _ ⟨_,ho⟩]
  apply congrArg (outsideInclusion negative)
  apply Prod.ext
  · apply Subtype.ext; rfl
  · apply Subtype.ext; rfl

theorem core_outsideChart (negative b : Bool) (z : ZeroNeighborhood b) :
    core negative (zeroSourceChart b z)=outsideChart negative (outsideCorePoint b z) := by
  have ho : zeroSourceChart b z∈outerPiece :=
    (NormalSectionZeros.near_zeroPoint_mem_outsideBase z.property).1
  rw [core_on_outerPiece negative ⟨_,ho⟩]
  rfl

theorem correctedPush_mem_outsideChart (negative b : Bool) (w : NormalDisk) (z : ZeroNeighborhood b) :
    CorrectedPlumbingPushOff.correctedPush negative w (zeroSourceChart b z)∈range (outsideChart negative) :=
  ⟨_,(correctedPush_outsideChart negative b w z).symm⟩

theorem zero_core_mem_outsideChart (negative b : Bool) :
    core negative (NormalSectionZeros.zeroSource b)∈range (outsideChart negative) := by
  rw [←zeroSourceChart_center]
  exact ⟨_,(core_outsideChart negative b (zeroCenter b)).symm⟩

def outsideRangeHomeomorph (negative : Bool) : outsideSource≃ₜrange (outsideChart negative) :=
  (isOpenEmbedding_outsideChart negative).isEmbedding.toHomeomorph

/-- The genuine chart inverse reads exactly the actual graph coordinates. -/
theorem correctedPush_outside_inverse (negative b : Bool) (w : NormalDisk) (z : ZeroNeighborhood b) :
    (outsideRangeHomeomorph negative).symm
      ⟨CorrectedPlumbingPushOff.correctedPush negative w (zeroSourceChart b z),
        correctedPush_mem_outsideChart negative b w z⟩=outsideGraphPoint negative b w z := by
  apply (outsideRangeHomeomorph negative).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  exact correctedPush_outsideChart negative b w z

end Poincare4D.CorrectedPushOffGerms
