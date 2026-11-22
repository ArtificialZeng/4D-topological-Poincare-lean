import A9XDiskRegular6
import A9XCoreImmersion5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

def JoinedCoreStageRegularOn {Q : LevelTree} (S : SmoothStage Q 2) (a : PortIndex Q 1)
    (V : Set Plane) : Prop :=
  letI := S.charts
  ∀ z ∈ V,
    let g := fun w : Plane => (joinedCore a w).val
    ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ g z ∧
      Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) g z)

def JoinedCoreAttachingRegular {Q : LevelTree} (S : SmoothStage Q 2) (a : PortIndex Q 1) : Prop :=
  JoinedCoreStageRegularOn S a (sphere (0 : Plane) (FiniteKinkPorts.outerRadius (childCount Q 1 a)))

def JoinedCoreStrictExteriorRegular {Q : LevelTree} (S : SmoothStage Q 2) (a : PortIndex Q 1) : Prop :=
  JoinedCoreStageRegularOn S a {z | FiniteKinkPorts.outerRadius (childCount Q 1 a) < ‖z‖}

/-- The disk portion is supplied, leaving exactly the attaching circle
and the strict exterior. -/
theorem joinedCoreStageRegular_iff_residues {Q : LevelTree} (S : SmoothStage Q 2) (a : PortIndex Q 1) :
    JoinedCoreStageRegular S a ↔ JoinedCoreAttachingRegular S a ∧ JoinedCoreStrictExteriorRegular S a := by
  constructor
  · intro h
    exact ⟨fun z _ => h z,fun z _ => h z⟩
  · rintro ⟨hA,hE⟩ z
    rcases lt_trichotomy ‖z‖ (FiniteKinkPorts.outerRadius (childCount Q 1 a)) with hz | hz | hz
    · exact joinedCore_regular_in_strict_disk S a z hz
    · exact hA z (mem_sphere_zero_iff_norm.mpr hz)
    · exact hE z hz

theorem joinedCore_attaching_value {Q : LevelTree} (a : PortIndex Q 1)
    (x : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (childCount Q 1 a))) :
    let d : FiniteKinkCore.SourceDisk (childCount Q 1 a) :=
      ⟨x.val,mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp x.property).le⟩
    (joinedCore a x.val).val = extendedCoreDiskStage Q a d ∧
      (joinedCore a x.val).val = extendedCoreCylinderStage Q a (x,1) := by
  let h := mem_sphere_zero_iff_norm.mp x.property
  let d : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨x.val,mem_closedBall_zero_iff.mpr h.le⟩
  let y : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) := ⟨x.val,h.ge⟩
  refine ⟨joinTrack_disk a 1 d,?_⟩
  calc
    (joinedCore a x.val).val = (joinedCore a d.val).val := rfl
    _ = extendedCoreDiskStage Q a d := joinTrack_disk a 1 d
    _ = extendedCoreCylinderStage Q a (x,1) := extendedCore_boundary_agrees Q a x

theorem joinedCore_attaching_circle_actual {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) :
    ∃ x : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (childCount Q 1 a)),
      (joinedCore a x.val).val ∉ physicalBoundary Q 2 := by
  let r := FiniteKinkPorts.outerRadius (childCount Q 1 a)
  let x : sphere (0 : Plane) r := ⟨(r : ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [Complex.norm_real,Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos _).le])⟩
  exact ⟨x,joinTrack_off_physicalBoundary S a 1 x.val⟩

end Poincare4D.A9X
