import A9XOrdinaryProfile5
import A9XRightBendSupport4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Metric Topology
namespace Poincare4D.A9X
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open DifferentialGeometry.Topology (loopCircle)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)
open GlobalSelfPlumbing (normalRadius portRadius)

def ordinaryBand (negative : Bool) : Set ℝ :=
  Icc (-joinBandWidth negative) (joinBandWidth negative)

def ordinaryOpenBand (negative : Bool) : Set ℝ :=
  Ioo (-joinBandWidth negative) (joinBandWidth negative)

abbrev OrdinaryJoinParameter (negative : Bool) := ↥(ordinaryBand negative)

theorem ordinaryParameter_bound {negative : Bool} (s : OrdinaryJoinParameter negative) :
    |s.val| ≤ joinBandWidth negative := abs_le.mpr s.property

private def ordinaryPhaseAffine (right : Bool) : ℝ ≃ₜ ℝ where
  toFun s := if right then 1/2+s else -s
  invFun s := if right then s-1/2 else -s
  left_inv s := by cases right <;> simp
  right_inv s := by cases right <;> simp
  continuous_toFun := by cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  continuous_invFun := by cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

def ordinaryJoinPhase (right : Bool) (s : ℝ) : loopCircle :=
  ((ordinaryPhaseAffine right s : ℝ) : loopCircle)

def ordinaryMarkReal {Q : LevelTree} (a : PortIndex Q 1) (right : Bool) (s : ℝ) : BendMarkSphere a :=
  (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (ordinaryJoinPhase right s)

def ordinaryJoinMark {Q : LevelTree} (a : PortIndex Q 1) (right : Bool) :
    C(OrdinaryJoinParameter (Q.sign 1 a.1 a.2),BendMarkSphere a) :=
  ⟨fun s => ordinaryMarkReal a right s.val,
    ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.continuous.comp
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (ordinaryPhaseAffine right).continuous)).comp
      continuous_subtype_val⟩

def ordinaryClosedMark {Q : LevelTree} (a : PortIndex Q 1) (right : Bool) : Set (BendMarkSphere a) :=
  range (ordinaryJoinMark a right)

def ordinaryOpenMark {Q : LevelTree} (a : PortIndex Q 1) (right : Bool) : Set (BendMarkSphere a) :=
  ordinaryMarkReal a right '' ordinaryOpenBand (Q.sign 1 a.1 a.2)

theorem ordinaryClosedMark_closed {Q : LevelTree} (a : PortIndex Q 1) (right : Bool) :
    IsClosed (ordinaryClosedMark a right) := by
  let : CompactSpace (OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isCompact_range (ordinaryJoinMark a right).continuous).isClosed

theorem ordinaryOpenMark_open {Q : LevelTree} (a : PortIndex Q 1) (right : Bool) :
    IsOpen (ordinaryOpenMark a right) :=
  (((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.isOpenMap.comp
    (QuotientAddGroup.isOpenMap_coe : IsOpenMap ((↑) : ℝ → loopCircle))).comp
    (ordinaryPhaseAffine right).isOpenMap) _ isOpen_Ioo

theorem ordinaryOpenMark_subset {Q : LevelTree} (a : PortIndex Q 1) (right : Bool) :
    ordinaryOpenMark a right ⊆ ordinaryClosedMark a right := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨⟨s,hs.1.le,hs.2.le⟩,rfl⟩

theorem ordinaryMark_off_open_boundary {Q : LevelTree} (a : PortIndex Q 1) (right : Bool)
    (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2))
    (hs : ordinaryJoinMark a right s ∉ ordinaryOpenMark a right) :
    |s.val| = joinBandWidth (Q.sign 1 a.1 a.2) := by
  apply le_antisymm (ordinaryParameter_bound s)
  by_contra! hl
  exact hs ⟨s.val,abs_lt.mp hl,rfl⟩

private theorem ordinaryPhase_mem (b right : Bool) (s : OrdinaryJoinParameter b) :
    ordinaryPhaseAffine right s.val ∈ Ico (-(1/8) : ℝ) (-(1/8)+1) := by
  have hn := (abs_le.mp (ordinaryParameter_bound s)).1
  have hp := (abs_le.mp (ordinaryParameter_bound s)).2
  have h := (joinBandWidth_bounds b).2.1
  cases right <;> dsimp [ordinaryPhaseAffine] <;> constructor <;> linarith

private theorem ordinaryMark_injective {Q : LevelTree} (a : PortIndex Q 1) (right : Bool) :
    Function.Injective (ordinaryJoinMark a right) := by
  intro s t h
  have he := (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.injective h
  exact Subtype.ext ((ordinaryPhaseAffine right).injective
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (ordinaryPhase_mem _ right s) (ordinaryPhase_mem _ right t)).mp he))

def ordinaryReadMark {Q : LevelTree} (a : PortIndex Q 1) (right : Bool) :
    OrdinaryJoinParameter (Q.sign 1 a.1 a.2) ≃ₜ ordinaryClosedMark a right := by
  letI : CompactSpace (OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective (ordinaryJoinMark a right) (ordinaryMark_injective a right))
    ((ordinaryJoinMark a right).continuous.subtype_mk (mem_range_self (f := ordinaryJoinMark a right)))

theorem ordinaryReadMark_apply {Q : LevelTree} (a : PortIndex Q 1) (right : Bool)
    (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :
    (ordinaryReadMark a right s).val = ordinaryJoinMark a right s := rfl

theorem ordinaryClosedMarks_disjoint {Q : LevelTree} (a : PortIndex Q 1) :
    Disjoint (ordinaryClosedMark a false) (ordinaryClosedMark a true) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨s,hs⟩ ⟨t,ht⟩
  have h := (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.injective (hs.trans ht.symm)
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (ordinaryPhase_mem _ false s)
    (ordinaryPhase_mem _ true t)).mp h
  change -s.val = 1/2+t.val at he
  have hb := (joinBandWidth_bounds (Q.sign 1 a.1 a.2)).2.1
  linarith [(abs_le.mp (ordinaryParameter_bound s)).1,(abs_le.mp (ordinaryParameter_bound t)).1]

end Poincare4D.A9X
