import A9XLeftBend4
import A9XRawCoreStage4

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open DifferentialGeometry.Topology (loopCircle)
open BoundaryPeriodicLocal (leftParameter rightParameter gap)
open GlobalSelfPlumbing (normalRadius portRadius)

def leftBendInterval : Set ℝ := Icc (-(1/64) : ℝ) (1/64)
def leftBendOpenInterval : Set ℝ := Ioo (-(1/64) : ℝ) (1/64)

abbrev LeftBendParameter := ↥leftBendInterval

theorem leftBendParameter_bound (s : LeftBendParameter) : |s.val| ≤ 1/64 :=
  abs_le.mpr s.property

theorem leftBendLongitudinal_mem (s : LeftBendParameter) :
    Real.pi/2 + s.val ∈ Icc (leftParameter true) (rightParameter true) :=
  (leftBendRaw_literal s.val (leftBendParameter_bound s) 0).choose

def leftBendTime (s : LeftBendParameter) : unitInterval :=
  generatorTimeAt true (Real.pi/2 + s.val) (leftBendLongitudinal_mem s)

private def bendPhaseAffine : ℝ ≃ₜ ℝ where
  toFun s := (s + gap)/(rightParameter true - leftParameter true)/2
  invFun q := 2*q*(rightParameter true - leftParameter true) - gap
  left_inv s := by
    have h := (sub_pos.mpr (generatorParameter_width true)).ne'
    dsimp only
    field_simp
    ring
  right_inv s := by
    have h := (sub_pos.mpr (generatorParameter_width true)).ne'
    dsimp only
    field_simp
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem bendPhaseAffine_read (s : LeftBendParameter) :
    bendPhaseAffine s.val = (leftBendTime s).val / 2 := by
  change (s.val + gap)/(rightParameter true-leftParameter true)/2 =
    (Real.pi/2 + s.val - leftParameter true)/(rightParameter true-leftParameter true)/2
  have he : leftParameter true = Real.pi/2 - gap := rfl
  rw [he]
  ring

def bendMarkReal {Q : LevelTree} (a : PortIndex Q 1) (s : ℝ) :
    sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)) :=
  (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm ((bendPhaseAffine s : ℝ) : loopCircle)

theorem bendMarkReal_continuous {Q : LevelTree} (a : PortIndex Q 1) :
    Continuous (bendMarkReal a) :=
  (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.continuous.comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp bendPhaseAffine.continuous)

def leftBendMark {Q : LevelTree} (a : PortIndex Q 1) :
    C(LeftBendParameter,sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :=
  ⟨fun s => bendMarkReal a s.val,(bendMarkReal_continuous a).comp continuous_subtype_val⟩

theorem leftBendMark_read {Q : LevelTree} (a : PortIndex Q 1) (s : LeftBendParameter) :
    leftBendMark a s =
      (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase (leftBendTime s)) := by
  change (FiniteOuterCoordinates.circleCoordinate _).symm ((bendPhaseAffine s.val : ℝ) : loopCircle) = _
  rw [bendPhaseAffine_read]
  rfl

private theorem leftBendMark_injective {Q : LevelTree} (a : PortIndex Q 1) :
    Function.Injective (leftBendMark a) := by
  intro s t hs
  have he := (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.injective hs
  have hi (q : LeftBendParameter) : bendPhaseAffine q.val ∈ Ico (0 : ℝ) (0 + 1) := by
    rw [bendPhaseAffine_read]
    exact ⟨by linarith [(leftBendTime q).property.1],by linarith [(leftBendTime q).property.2]⟩
  exact Subtype.ext (bendPhaseAffine.injective
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hi s) (hi t)).mp he))

def leftBendClosedMark {Q : LevelTree} (a : PortIndex Q 1) :
    Set (sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :=
  range (leftBendMark a)

def leftBendOpenMark {Q : LevelTree} (a : PortIndex Q 1) :
    Set (sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :=
  bendMarkReal a '' leftBendOpenInterval

theorem leftBendClosedMark_closed {Q : LevelTree} (a : PortIndex Q 1) :
    IsClosed (leftBendClosedMark a) := by
  let : CompactSpace LeftBendParameter := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isCompact_range (leftBendMark a).continuous).isClosed

theorem leftBendOpenMark_open {Q : LevelTree} (a : PortIndex Q 1) :
    IsOpen (leftBendOpenMark a) := by
  have ha : IsOpenMap ((↑) : ℝ → loopCircle) := QuotientAddGroup.isOpenMap_coe
  exact (((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.isOpenMap.comp ha).comp
    bendPhaseAffine.isOpenMap) _ isOpen_Ioo

theorem leftBendOpenMark_subset {Q : LevelTree} (a : PortIndex Q 1) :
    leftBendOpenMark a ⊆ leftBendClosedMark a := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨⟨s,hs.1.le,hs.2.le⟩,rfl⟩

theorem leftBendMark_off_open_eq {Q : LevelTree} (a : PortIndex Q 1) (s : LeftBendParameter)
    (h : leftBendMark a s ∉ leftBendOpenMark a) : |s.val| = 1/64 := by
  have hle := leftBendParameter_bound s
  apply le_antisymm hle
  by_contra! hn
  have hm := abs_lt.mp hn
  exact h ⟨s.val,hm,rfl⟩

def leftBendOnMark {Q : LevelTree} (a : PortIndex Q 1) :
    LeftBendParameter ≃ₜ leftBendClosedMark a := by
  letI : CompactSpace LeftBendParameter := isCompact_iff_compactSpace.mp isCompact_Icc
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective (leftBendMark a) (leftBendMark_injective a))
    ((leftBendMark a).continuous.subtype_mk (mem_range_self (f := leftBendMark a)))

theorem leftBendOnMark_apply {Q : LevelTree} (a : PortIndex Q 1) (s : LeftBendParameter) :
    (leftBendOnMark a s).val = leftBendMark a s := rfl

end Poincare4D.A9X
