import Poincare4D.ExplicitKinkCore
import Poincare4D.KinkyGeneratorFilling
import DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionSeparation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
An actual double-point loop in the Hausdorff image of the explicit global disk.
The next child is another copy of that actual singular disk image, attached
along its actual embedded boundary. Its actual core composition fills the old
double-point loop. These are core adjunction spaces, not four-manifold handle
neighborhoods.
-/

noncomputable section

namespace Poincare4D.ActualKinkLoop

open Set Metric Topology
open DifferentialGeometry.Topology
open ContinuousMap unitInterval

/-- Geometric data actually supplied by the explicit one-double-point disk. -/
structure CoreData where
  map : C(Disk 2, ExplicitKinkCore.E4)
  first : Disk 2
  second : Disk 2
  first_ne_second : first ≠ second
  first_interior : first ∈ diskInterior 2
  second_interior : second ∈ diskInterior 2
  map_first_zero : map first = 0
  map_second_zero : map second = 0
  fiber_eq_iff : ∀ x y, map x = map y ↔
    x = y ∨ (x = first ∧ y = second) ∨ (x = second ∧ y = first)
  boundary_injOn : Set.InjOn map (diskSphere 2)

theorem coreData_nonempty : Nonempty CoreData := by
  obtain ⟨f, a, b, hf, hab, ha, hb, hfa, hfb, hfiber, hboundary⟩ :=
    ExplicitKinkCore.exists_disk_with_one_double_point 1 one_ne_zero
  exact ⟨⟨⟨f, hf⟩, a, b, hab, ha, hb, hfa, hfb, hfiber, hboundary⟩⟩

/-- A single shared selection of the actual explicit disk, used by consumers. -/
def model : CoreData := Classical.choice coreData_nonempty

/-- Match the two upstream conventions for the actual Euclidean closed disk. -/
def closedCellDisk (n : ℕ) : ClosedCell n ≃ₜ Disk n where
  toFun x := ⟨x.1, mem_closedBall_zero_iff.mpr x.2⟩
  invFun x := ⟨x.1, mem_closedBall_zero_iff.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The exact geometric unit circle is parameterized by the quotient circle. -/
def complexCircleBoundary : Circle ≃ₜ CellBoundary 2 where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr (z : ℂ), by simp⟩
  invFun x := ⟨Complex.orthonormalBasisOneI.repr.symm x.1, by
    change Complex.orthonormalBasisOneI.repr.symm x.1 ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact x.2⟩
  left_inv x := by apply Subtype.ext; exact Complex.orthonormalBasisOneI.repr.symm_apply_apply x
  right_inv x := by apply Subtype.ext; exact Complex.orthonormalBasisOneI.repr.apply_symm_apply x.1
  continuous_toFun :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk
      (fun z => by simpa using (Circle.norm_coe (z : Circle)))
  continuous_invFun :=
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk
      (fun x => by
        change Complex.orthonormalBasisOneI.repr.symm x.1 ∈ sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact x.2)

def boundaryCircle : CellBoundary 2 ≃ₜ loopCircle :=
  complexCircleBoundary.symm.trans (AddCircle.homeomorphCircle one_ne_zero).symm

namespace CoreData

abbrev Image (d : CoreData) := Set.range d.map

instance (d : CoreData) : CompactSpace d.Image :=
  isCompact_iff_compactSpace.mp (isCompact_range d.map.continuous)

def imageCore (d : CoreData) : C(Disk 2, d.Image) :=
  ⟨fun x => ⟨d.map x, ⟨x, rfl⟩⟩, d.map.continuous.subtype_mk _⟩

@[simp] theorem imageCore_val (d : CoreData) (x : Disk 2) :
    (d.imageCore x).1 = d.map x := rfl

theorem imageCore_first_eq_second (d : CoreData) :
    d.imageCore d.first = d.imageCore d.second := by
  apply Subtype.ext
  exact d.map_first_zero.trans d.map_second_zero.symm

/-- The actual straight segment in the source disk joining the two preimages. -/
def connector (d : CoreData) : Path d.first d.second where
  toFun t := ⟨Path.segment d.first.1 d.second.1 t,
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).segment_subset d.first.2 d.second.2
      ((Path.range_segment _ _).le ⟨t, rfl⟩)⟩
  continuous_toFun := (Path.segment d.first.1 d.second.1).continuous.subtype_mk _
  source' := by apply Subtype.ext; exact (Path.segment d.first.1 d.second.1).source
  target' := by apply Subtype.ext; exact (Path.segment d.first.1 d.second.1).target

theorem connector_injective (d : CoreData) : Function.Injective d.connector := by
  intro s t hst
  apply Path.segment_injective_of_ne (a := d.first.1) (b := d.second.1)
    (fun h => d.first_ne_second (Subtype.ext h))
  exact congrArg (fun x : Disk 2 => x.1) hst

def basepoint (d : CoreData) : d.Image := d.imageCore d.first

/-- The explicit path closes precisely because the two distinct source points
have equal images. -/
def doublePointLoop (d : CoreData) : Path d.basepoint d.basepoint :=
  ((d.connector).map d.imageCore.continuous).cast rfl d.imageCore_first_eq_second

def circleLoop (d : CoreData) : C(loopCircle, d.Image) := pathToCircle d.doublePointLoop

def boundaryLoop (d : CoreData) : C(CellBoundary 2, d.Image) :=
  d.circleLoop.comp ⟨boundaryCircle, boundaryCircle.continuous⟩

theorem circleLoop_interval (d : CoreData) (t : I) :
    d.circleLoop ((t : ℝ) : loopCircle) = d.imageCore (d.connector t) :=
  pathToCircle_coe d.doublePointLoop t

/-- The actual identified segment is an embedded circle: there are no extra
identifications beyond its two endpoints. -/
theorem circleLoop_injective (d : CoreData) : Function.Injective d.circleLoop := by
  intro θ η hθη
  obtain ⟨s, rfl⟩ := unitInterval_to_loopCircle_surjective θ
  obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective η
  rw [d.circleLoop_interval, d.circleLoop_interval] at hθη
  have hmap := congrArg Subtype.val hθη
  rcases (d.fiber_eq_iff (d.connector s) (d.connector t)).mp hmap with
    heq | ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact congrArg (fun u : I => ((u : ℝ) : loopCircle)) (d.connector_injective heq)
  · have hs0 : s = 0 := d.connector_injective (hs.trans d.connector.source.symm)
    have ht1 : t = 1 := d.connector_injective (ht.trans d.connector.target.symm)
    rw [hs0, ht1]
    exact (AddCircle.coe_period (1 : ℝ)).symm
  · have hs1 : s = 1 := d.connector_injective (hs.trans d.connector.target.symm)
    have ht0 : t = 0 := d.connector_injective (ht.trans d.connector.source.symm)
    rw [hs1, ht0]
    exact AddCircle.coe_period (1 : ℝ)

theorem circleLoop_isClosedEmbedding (d : CoreData) : IsClosedEmbedding d.circleLoop :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap d.circleLoop.continuous
    d.circleLoop_injective d.circleLoop.continuous.isClosedMap

theorem boundaryLoop_isClosedEmbedding (d : CoreData) : IsClosedEmbedding d.boundaryLoop :=
  d.circleLoop_isClosedEmbedding.comp boundaryCircle.isClosedEmbedding

def closedCellCore (d : CoreData) : C(ClosedCell 2, d.Image) :=
  d.imageCore.comp ⟨closedCellDisk 2, (closedCellDisk 2).continuous⟩

/-- The actual boundary of the child singular disk, rather than a separately
supplied extension or nullhomotopy. -/
def childBoundary (d : CoreData) : C(CellBoundary 2, d.Image) :=
  d.closedCellCore.comp ⟨cellBoundaryInclusion 2, continuous_cellBoundaryInclusion 2⟩

theorem childBoundary_isClosedEmbedding (d : CoreData) :
    IsClosedEmbedding d.childBoundary := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap d.childBoundary.continuous
    ?_ d.childBoundary.continuous.isClosedMap
  intro x y hxy
  have h : d.map ((closedCellDisk 2) (cellBoundaryInclusion 2 x)) =
      d.map ((closedCellDisk 2) (cellBoundaryInclusion 2 y)) := congrArg Subtype.val hxy
  have heq := d.boundary_injOn
    (by exact mem_diskSphere.mpr x.2) (by exact mem_diskSphere.mpr y.2) h
  apply Subtype.ext
  exact congrArg (fun z : Disk 2 => z.1) heq

/-- Two copies of the actual singular disk image are attached along the actual
child boundary, using the actual old double-point loop as attaching map. -/
abbrev Next (d : CoreData) := AdjunctionSpace d.childBoundary d.boundaryLoop

instance (d : CoreData) : T2Space d.Next :=
  Manifold.Attachment.adjunction_t2Space d.childBoundary d.boundaryLoop
    d.childBoundary_isClosedEmbedding.injective d.boundaryLoop_isClosedEmbedding.injective
    d.childBoundary.continuous d.boundaryLoop.continuous

theorem nextChild_isClosedEmbedding (d : CoreData) :
    IsClosedEmbedding (adjunctionCell d.childBoundary d.boundaryLoop) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionCell d.childBoundary d.boundaryLoop
    d.childBoundary_isClosedEmbedding.injective d.boundaryLoop_isClosedEmbedding.injective
    d.childBoundary.continuous d.boundaryLoop.continuous

def oldInclusion (d : CoreData) : C(d.Image, d.Next) :=
  ⟨adjunctionLower d.boundaryLoop, continuous_adjunctionLower d.childBoundary d.boundaryLoop⟩

theorem oldInclusion_isClosedEmbedding (d : CoreData) : IsClosedEmbedding d.oldInclusion :=
  Manifold.Attachment.isClosedEmbedding_adjunctionLower d.childBoundary d.boundaryLoop
    d.childBoundary_isClosedEmbedding.injective d.boundaryLoop_isClosedEmbedding.injective
    d.childBoundary.continuous d.boundaryLoop.continuous

def nextCoreFilling (d : CoreData) : C(ClosedCell 2, d.Next) :=
  KinkyGeneratorFilling.adjunctionCoreFilling d.childBoundary d.boundaryLoop d.closedCellCore

def nextDiskCore (d : CoreData) : C(Disk 2, d.Next) :=
  (⟨adjunctionCell d.childBoundary d.boundaryLoop,
    continuous_adjunctionCell d.childBoundary d.boundaryLoop⟩ :
      C(d.Image, d.Next)).comp d.imageCore

theorem nextDiskCore_eq_filling (d : CoreData) (x : Disk 2) :
    d.nextDiskCore x = d.nextCoreFilling ((closedCellDisk 2).symm x) := rfl

/-- The child retains its own genuine double point. Gluing does not replace it
with a nonsingular ordinary disk or introduce extra child-core collisions. -/
theorem nextDiskCore_eq_iff (d : CoreData) (x y : Disk 2) :
    d.nextDiskCore x = d.nextDiskCore y ↔
      x = y ∨ (x = d.first ∧ y = d.second) ∨ (x = d.second ∧ y = d.first) := by
  change adjunctionCell d.childBoundary d.boundaryLoop (d.imageCore x) =
    adjunctionCell d.childBoundary d.boundaryLoop (d.imageCore y) ↔ _
  rw [d.nextChild_isClosedEmbedding.injective.eq_iff]
  exact (Subtype.ext_iff).trans (d.fiber_eq_iff x y)

theorem nextCoreFilling_boundary (d : CoreData) (s : CellBoundary 2) :
    d.nextCoreFilling (cellBoundaryInclusion 2 s) = d.oldInclusion (d.boundaryLoop s) :=
  KinkyGeneratorFilling.adjunctionCoreFilling_boundary d.childBoundary d.boundaryLoop
    d.closedCellCore (ContinuousMap.id _) (fun _ => rfl) s

theorem attached_doublePointLoop_nullhomotopic (d : CoreData) :
    (d.oldInclusion.comp d.boundaryLoop).Nullhomotopic :=
  KinkyGeneratorFilling.attachedBoundary_nullhomotopic d.childBoundary d.boundaryLoop
    d.closedCellCore (ContinuousMap.id _) (fun _ => rfl)

theorem attached_circleLoop_nullhomotopic (d : CoreData) :
    (d.oldInclusion.comp d.circleLoop).Nullhomotopic := by
  have h := d.attached_doublePointLoop_nullhomotopic.comp_left
    (⟨boundaryCircle.symm, boundaryCircle.symm.continuous⟩ : C(loopCircle, CellBoundary 2))
  have heq : (d.oldInclusion.comp d.boundaryLoop).comp
      (⟨boundaryCircle.symm, boundaryCircle.symm.continuous⟩ : C(loopCircle, CellBoundary 2)) =
      d.oldInclusion.comp d.circleLoop := by
    ext θ
    exact congrArg d.oldInclusion (congrArg d.circleLoop (boundaryCircle.apply_symm_apply θ))
  exact heq ▸ h

/-- In particular it is the actual old segment path class itself that becomes
trivial after attachment, without any supplied group or homotopy field. -/
theorem next_kills_actual_doublePointPath (d : CoreData) :
    FundamentalGroup.map d.oldInclusion d.basepoint
      (CategoryTheory.End.of (Path.Homotopic.Quotient.mk d.doublePointLoop)) = 1 := by
  apply CategoryTheory.End.ext
  apply Path.Homotopic.Quotient.eq.mpr
  apply (pathToCircle_nullhomotopic_iff (d.doublePointLoop.map d.oldInclusion.continuous)).mp
  rw [pathToCircle_natural]
  exact d.attached_circleLoop_nullhomotopic

theorem next_kills_doublePointLoop_class (d : CoreData) (s : CellBoundary 2)
    (g : FundamentalGroup (CellBoundary 2) s) :
    FundamentalGroup.map d.oldInclusion (d.boundaryLoop s)
      (FundamentalGroup.map d.boundaryLoop s g) = 1 :=
  KinkyGeneratorFilling.adjunction_kills_attaching_core_class d.childBoundary d.boundaryLoop
    d.closedCellCore (ContinuousMap.id _) (fun _ => rfl) s g

end CoreData
end Poincare4D.ActualKinkLoop
