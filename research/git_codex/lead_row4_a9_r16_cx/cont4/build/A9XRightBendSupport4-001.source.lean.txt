import A9XRightBend4
import A9XLeftBendSupport4

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open DifferentialGeometry.Topology (loopCircle)
open BoundaryPeriodicLocal (leftParameter rightParameter gap)
open GlobalSelfPlumbing (normalRadius portRadius)

abbrev BendMarkSphere {Q : LevelTree} (a : PortIndex Q 1) :=
  sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a))

def reflectBendMark {Q : LevelTree} (a : PortIndex Q 1) :
    C(BendMarkSphere a,BendMarkSphere a) :=
  ⟨fun z => (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm
    (((1/2 : ℝ) : loopCircle) - FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a) z),
    (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.continuous.comp
      (continuous_const.sub (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).continuous)⟩

theorem reflectBendMark_involutive {Q : LevelTree} (a : PortIndex Q 1) :
    Function.Involutive (reflectBendMark a) := by
  intro z
  change (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm
    (((1/2 : ℝ) : loopCircle) -
       (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a))
         ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm
           (((1/2 : ℝ) : loopCircle) - _))) = z
  rw [Homeomorph.apply_symm_apply,sub_sub_cancel,Homeomorph.symm_apply_apply]

def rightBendMark {Q : LevelTree} (a : PortIndex Q 1) :
    C(LeftBendParameter,BendMarkSphere a) :=
  (reflectBendMark a).comp (leftBendMark a)

theorem rightBendLongitudinal_mem (s : LeftBendParameter) :
    3*Real.pi/2-s.val ∈ Icc (leftParameter true) (rightParameter true) :=
  (rightBendRaw_literal s.val (leftBendParameter_bound s) 0).choose

def rightBendTime (s : LeftBendParameter) : unitInterval :=
  generatorTimeAt true (3*Real.pi/2-s.val) (rightBendLongitudinal_mem s)

theorem rightBendTime_read (s : LeftBendParameter) :
    (rightBendTime s).val = 1 - (leftBendTime s).val := by
  change (3*Real.pi/2-s.val-leftParameter true)/(rightParameter true-leftParameter true) =
    1 - (Real.pi/2+s.val-leftParameter true)/(rightParameter true-leftParameter true)
  have h : rightParameter true - leftParameter true ≠ 0 :=
    (sub_pos.mpr (generatorParameter_width true)).ne'
  field_simp
  rw [show leftParameter true = Real.pi/2-gap from rfl,
    show rightParameter true = 3*Real.pi/2+gap from rfl]
  ring

theorem rightBendMark_read {Q : LevelTree} (a : PortIndex Q 1) (s : LeftBendParameter) :
    rightBendMark a s =
      (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase (rightBendTime s)) := by
  change reflectBendMark a (leftBendMark a s) = _
  rw [leftBendMark_read]
  change (FiniteOuterCoordinates.circleCoordinate _).symm
    (((1/2 : ℝ) : loopCircle) - (FiniteOuterCoordinates.circleCoordinate _)
      ((FiniteOuterCoordinates.circleCoordinate _).symm (generatorLocalPhase (leftBendTime s)))) = _
  rw [Homeomorph.apply_symm_apply]
  congr 1
  change ((1/2 : ℝ) : loopCircle) - ((((leftBendTime s).val /2) : ℝ) : loopCircle) =
    ((((rightBendTime s).val/2) : ℝ) : loopCircle)
  rw [← AddCircle.coe_sub,rightBendTime_read]
  congr 1
  ring

def rightBendClosedMark {Q : LevelTree} (a : PortIndex Q 1) : Set (BendMarkSphere a) :=
  reflectBendMark a ⁻¹' leftBendClosedMark a

def rightBendOpenMark {Q : LevelTree} (a : PortIndex Q 1) : Set (BendMarkSphere a) :=
  reflectBendMark a ⁻¹' leftBendOpenMark a

theorem rightBendClosedMark_closed {Q : LevelTree} (a : PortIndex Q 1) :
    IsClosed (rightBendClosedMark a) :=
  (leftBendClosedMark_closed a).preimage (reflectBendMark a).continuous

theorem rightBendOpenMark_open {Q : LevelTree} (a : PortIndex Q 1) :
    IsOpen (rightBendOpenMark a) :=
  (leftBendOpenMark_open a).preimage (reflectBendMark a).continuous

theorem rightBendOpenMark_subset {Q : LevelTree} (a : PortIndex Q 1) :
    rightBendOpenMark a ⊆ rightBendClosedMark a :=
  preimage_mono (leftBendOpenMark_subset a)

theorem rightBendClosedMark_eq_range {Q : LevelTree} (a : PortIndex Q 1) :
    rightBendClosedMark a = range (rightBendMark a) := by
  ext z
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨s,(congrArg (reflectBendMark a) hs).trans (reflectBendMark_involutive a z)⟩
  · rintro ⟨s,rfl⟩
    change reflectBendMark a (reflectBendMark a (leftBendMark a s)) ∈ leftBendClosedMark a
    rw [reflectBendMark_involutive a]
    exact mem_range_self s

theorem rightBendMark_off_open_eq {Q : LevelTree} (a : PortIndex Q 1) (s : LeftBendParameter)
    (hs : rightBendMark a s ∉ rightBendOpenMark a) : |s.val| = 1/64 := by
  apply leftBendMark_off_open_eq a
  intro h
  apply hs
  change reflectBendMark a (reflectBendMark a (leftBendMark a s)) ∈ leftBendOpenMark a
  rwa [reflectBendMark_involutive a]

def rightBendRead {Q : LevelTree} (a : PortIndex Q 1) :
    C(rightBendClosedMark a,LeftBendParameter) :=
  ⟨fun z => (leftBendOnMark a).symm ⟨reflectBendMark a z.val,z.property⟩,
    (leftBendOnMark a).symm.continuous.comp
      (((reflectBendMark a).continuous.comp continuous_subtype_val).subtype_mk _)⟩

theorem rightBendRead_apply {Q : LevelTree} (a : PortIndex Q 1) (z : rightBendClosedMark a) :
    rightBendMark a (rightBendRead a z) = z.val := by
  change reflectBendMark a (leftBendMark a ((leftBendOnMark a).symm _)) = _
  rw [← leftBendOnMark_apply,Homeomorph.apply_symm_apply,reflectBendMark_involutive a]

theorem rightBendRead_at_mark {Q : LevelTree} (a : PortIndex Q 1) (s : LeftBendParameter)
    (hs : rightBendMark a s ∈ rightBendClosedMark a) :
    rightBendRead a ⟨rightBendMark a s,hs⟩ = s := by
  apply (leftBendOnMark a).injective
  apply Subtype.ext
  change ((leftBendOnMark a) ((leftBendOnMark a).symm
    ⟨reflectBendMark a (reflectBendMark a (leftBendMark a s)),_⟩)).val = _
  rw [Homeomorph.apply_symm_apply]
  exact reflectBendMark_involutive a _

private theorem leftBendTime_lt_half (s : LeftBendParameter) : (leftBendTime s).val < 1/2 := by
  change (Real.pi/2+s.val-leftParameter true)/(rightParameter true-leftParameter true) < 1/2
  apply (div_lt_iff₀ (sub_pos.mpr (generatorParameter_width true))).mpr
  change Real.pi/2+s.val-(Real.pi/2-gap) <
    1/2 * ((3*Real.pi/2+gap)-(Real.pi/2-gap))
  linarith [s.property.2,Real.two_le_pi]

theorem bendClosedMarks_disjoint {Q : LevelTree} (a : PortIndex Q 1) :
    Disjoint (leftBendClosedMark a) (rightBendClosedMark a) := by
  rw [rightBendClosedMark_eq_range]
  apply Set.disjoint_left.mpr
  rintro z ⟨s,hs⟩ ⟨t,ht⟩
  have h := hs.trans ht.symm
  rw [leftBendMark_read,rightBendMark_read] at h
  have h' := (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.injective h
  change (((leftBendTime s).val/2 : ℝ) : loopCircle) = (((rightBendTime t).val/2 : ℝ) : loopCircle) at h'
  have hI (u : unitInterval) : u.val/2 ∈ Ico (0 : ℝ) (0+1) :=
    ⟨by linarith [u.property.1],by linarith [u.property.2]⟩
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (hI (leftBendTime s)) (hI (rightBendTime t))).mp h'
  rw [rightBendTime_read] at he
  linarith [leftBendTime_lt_half s,leftBendTime_lt_half t]

end Poincare4D.A9X
