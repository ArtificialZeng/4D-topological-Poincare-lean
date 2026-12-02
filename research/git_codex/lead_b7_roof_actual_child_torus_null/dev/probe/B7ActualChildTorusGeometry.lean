import B7RoofTorusRead

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex childCount)
open PlacementContractR3 (Stage blockIn)
open Row4Design (branchSet rootPortOf)
open GlobalSelfPlumbing (normalRadius)
open GlobalPlumbingCore (normalZero)
open DifferentialGeometry.Topology (loopCircle)

variable {Q : LevelTree} {J : Input Q} (D : Radii J) (a : PortIndex Q 0)

abbrev MarkParams (Q : LevelTree) (a : PortIndex Q 0) :=
  FiniteKinkPorts.OuterTorus (seam Q a).val.count

abbrev MarkCircle (Q : LevelTree) (a : PortIndex Q 0) :=
  sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (seam Q a).val.count)

abbrev ChildDisk (Q : LevelTree) (a : PortIndex Q 0) :=
  FiniteKinkCore.SourceDisk (seam Q a).val.count

def centerParameter (n : ℕ) : FiniteKinkPorts.OuterTorus n :=
  ((FiniteOuterCoordinates.circleCoordinate n).symm (0 : loopCircle),normalZero)

private theorem center_attach_count {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n)
    (r : ℕ) (hr : count k = r) :
    CoreFramedTubeBridge.explicitAttachMap sign count k (centerParameter (count k)) =
      CoreFramedTubeBridge.explicitAttachMap sign (fun _ => r) k (centerParameter r) := by
  subst r
  rfl

private theorem joint_eq_parentCenter (w : Vertex Q 1) (b : PortIndex Q 0)
    (hb : Q.children 0 w = b) :
    B7UpperAccess.joint Q b =
      blockIn Q 3 0 (Nat.zero_le _) (Q.children 0 w).1
        (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (Q.children 0 w).1)
          (fun _ => Q.kinkCount 1 w) (Q.children 0 w).2 (centerParameter (Q.kinkCount 1 w))) := by
  subst b
  exact congrArg (blockIn Q 3 0 (Nat.zero_le _) (Q.children 0 w).1)
    (center_attach_count (Q.sign 0 (Q.children 0 w).1)
      (fun k => childCount Q 0 ⟨(Q.children 0 w).1,k⟩)
      (Q.children 0 w).2 (Q.kinkCount 1 w)
      (by
        change Q.kinkCount 1 ((Q.children 0).symm (Q.children 0 w)) = Q.kinkCount 1 w
        rw [Equiv.symm_apply_apply]))

/-- The common marked anchor is the phase-zero point on the zero normal section
in the actual marked torus coordinates. -/
theorem markedTorusHomeo_center :
    markedTorusHomeo a (centerParameter (seam Q a).val.count) = markedAnchor D a := by
  apply Subtype.ext
  change (markedTorus a (centerParameter (seam Q a).val.count)).val = B7UpperAccess.joint Q a
  rw [markedTorus_parent]
  exact (joint_eq_parentCenter ((Q.children 0).symm a) a ((Q.children 0).apply_symm_apply a)).symm

theorem markedAnchor_coords :
    (markedTorusHomeo a).symm (markedAnchor D a) = centerParameter (seam Q a).val.count := by
  rw [← markedTorusHomeo_center D a, Homeomorph.symm_apply_apply]

/-- The original depth-one child block belongs to the entire old branch. -/
theorem seamChild_subset_branch :
    range (blockIn Q 3 ((seam Q a).val.d+1) (seam Q a).val.hd (seam Q a).val.w) ⊆ branchSet Q 2 a := by
  intro x hx
  have ha : rootPortOf Q 0 ((Q.children 0).symm a) = a := (Q.children 0).apply_symm_apply a
  exact mem_iUnion.mpr ⟨(0 : Fin 3),mem_iUnion.mpr
    ⟨(Q.children 0).symm a,mem_iUnion.mpr ⟨ha,hx⟩⟩⟩

/-- The complete actual child core disk, included in its original branch. -/
def childCoreDisk : C(ChildDisk Q a, ↥(branchSet Q 2 a)) := by
  let s := (seam Q a).val
  let f := (blockIn Q 3 (s.d+1) s.hd s.w).comp (FiniteKinkCore.coreDisk (Q.sign (s.d+1) s.w))
  exact ⟨fun p => ⟨f p,seamChild_subset_branch a (mem_range_self _)⟩, f.continuous.subtype_mk _⟩

def circleInChildDisk : C(MarkCircle Q a, ChildDisk Q a) :=
  ⟨fun z => ⟨z.val,sphere_subset_closedBall z.property⟩, continuous_subtype_val.subtype_mk _⟩

def zeroLongitude : C(MarkCircle Q a, ↥(branchSet Q 2 a)) :=
  let m : C(MarkParams Q a, ↥(torus Q a)) := ⟨markedTorusHomeo a,(markedTorusHomeo a).continuous⟩
  (subsetMap (torus_in_branch D a)).comp
    (m.comp ⟨fun z => (z,normalZero),continuous_id.prodMk continuous_const⟩)

theorem childCoreDisk_boundary (z : MarkCircle Q a) :
    childCoreDisk a (circleInChildDisk a z) = zeroLongitude D a z := by
  apply Subtype.ext
  let s := (seam Q a).val
  change blockIn Q 3 (s.d+1) s.hd s.w
    (FiniteKinkCore.coreDisk _ (circleInChildDisk a z)) =
    blockIn Q 3 (s.d+1) s.hd s.w (FiniteCorrectedOuterMark.correctedMark _ (z,normalZero))
  rw [FiniteCorrectedOuterMark.correctedMark_center]
  exact congrArg (blockIn Q 3 (s.d+1) s.hd s.w) (FiniteKinkCore.core_outerCircle _ z)

end Poincare4D.B7RoofCover
