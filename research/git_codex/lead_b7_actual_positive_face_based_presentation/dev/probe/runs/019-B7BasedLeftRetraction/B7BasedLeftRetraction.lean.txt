import B7BasedVerticalPaths
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
open DifferentialGeometry.Topology.VanKampen
namespace Poincare4D.B7Based
open B7PositiveRoot B7PositiveFaceCover
open B7Roof (sign rootBlock)
open FiniteBranchingPlumbingTower (LevelTree rootVertex)

variable (Q : LevelTree) (k : Fin (Q.kinkCount 0 (rootVertex Q)))

def leftRetract : C(spaceU Q k,↥(roofUCore Q k)) :=
  ⟨fun x => ⟨(roofUMotion Q k (1,x)).val,roofUMotion_one Q k x⟩,
    ((continuous_subtype_val.comp (roofUMotion Q k).continuous).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩

def leftCoreIn : C(↥(roofUCore Q k),spaceU Q k) :=
  ⟨Set.inclusion (roofUCore_subset Q k), continuous_subtype_val.subtype_mk _⟩

def leftCoreEquiv : spaceU Q k ≃ₕ ↥(roofUCore Q k) where
  toFun := leftRetract Q k
  invFun := leftCoreIn Q k
  left_inv := ⟨(show (ContinuousMap.id _).Homotopy ((leftCoreIn Q k).comp (leftRetract Q k)) from {
    toFun := roofUMotion Q k
    continuous_toFun := (roofUMotion Q k).continuous
    map_zero_left := roofUMotion_zero Q k
    map_one_left := fun _ => rfl }).symm⟩
  right_inv := by
    have h : (leftRetract Q k).comp (leftCoreIn Q k) = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun y : spaceU Q k => y.val)
        (roofUMotion_fixed Q k 1 (leftCoreIn Q k x) x.2)
    rw [h]

abbrev leftCoreBase := leftRetract Q k (uMark Q k false)

def leftCoreGroup :
    FundamentalGroup (spaceU Q k) (uMark Q k false) ≃*
      FundamentalGroup ↥(roofUCore Q k) (leftCoreBase Q k) :=
  DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv (leftCoreEquiv Q k) _ _ rfl

theorem leftCoreGroup_read :
    (leftCoreGroup Q k).toMonoidHom = FundamentalGroup.mapOfEq (leftRetract Q k) rfl := rfl

theorem leftRetract_native_end (e : Bool) :
    (leftRetract Q k (uMark Q k e)).val.val =
      rootBlock Q (FiniteKinkPlumbing.outsideInclusion (sign Q)
        (FiniteKinkPorts.outsidePort ⟨(k,e),rimPortToTorus nativeRimPort⟩)) := by
  change ((H Q) (push (sign Q) k 1 (((roofUHomeo Q k).symm
    (roofUHomeo Q k (objectU (sign Q) k e))).val))).val = _
  rw [Homeomorph.symm_apply_apply]
  exact roof_endMark Q k e nativeRimPort ⟨objectTime e,objectTime_mem e⟩

def leftSlice (e : Bool) : C(TorusPhases,spaceU Q k) :=
  ⟨fun q => interToLeft (roofU Q k) (roofV Q k) (roofWHomeo Q k
      (overlapIntoW (sign Q) k e
        (verticalEndPort (sign Q k) e q,⟨objectTime e,objectTime_mem e⟩))),
    (interToLeft _ _).continuous.comp ((roofWHomeo Q k).continuous.comp
      ((continuous_overlapIntoW (sign Q) k e).comp
        ((continuous_verticalEndPort (sign Q k) e).prodMk continuous_const)))⟩

private def sliceParam (e : Bool) (q : TorusPhases) : RimPort × ↥(overlapBand e) :=
  (verticalEndPort (sign Q k) e q,⟨objectTime e,objectTime_mem e⟩)

private def sliceInU (e : Bool) (q : TorusPhases) : ↥(U (sign Q) k) :=
  ⟨(overlapRead (sign Q) k e (sliceParam Q k e q)).val,
    (overlapPiece_subset (sign Q) k e (overlapRead (sign Q) k e (sliceParam Q k e q)).2).1⟩

private theorem leftSlice_chart (e : Bool) (q : TorusPhases) :
    leftSlice Q k e q = roofUHomeo Q k (sliceInU Q k e q) := rfl

theorem leftSlice_coord (e : Bool) (q : TorusPhases) :
    (leftSlice Q k e q).val = H Q (atCylinder (sign Q) k (q,objectTime e)) := by
  have h : portPhases (sign Q k) e (verticalEndPort (sign Q k) e q) = q :=
    congrArg Prod.fst (cylinderEnd_verticalEndPort (sign Q k) e q)
  change H Q (atCylinder (sign Q) k
    (portPhases (sign Q k) e (verticalEndPort (sign Q k) e q),objectTime e)) = _
  rw [h]

theorem leftRetract_slice_end (e : Bool) (q : TorusPhases) :
    (leftRetract Q k (leftSlice Q k e q)).val.val =
      rootBlock Q (FiniteKinkPlumbing.outsideInclusion (sign Q)
        (FiniteKinkPorts.outsidePort ⟨(k,e),rimPortToTorus (verticalEndPort (sign Q k) e q)⟩)) := by
  rw [leftSlice_chart]
  change ((H Q) (push (sign Q) k 1 (((roofUHomeo Q k).symm
    (roofUHomeo Q k (sliceInU Q k e q))).val))).val = _
  rw [Homeomorph.symm_apply_apply]
  exact roof_endMark Q k e (verticalEndPort (sign Q k) e q) ⟨objectTime e,objectTime_mem e⟩

theorem leftRetract_signed_loop (e : Bool) {q : TorusPhases} (p : Path q q) (t : I) :
    (p.map (((leftRetract Q k).comp (leftSlice Q k e)).continuous) t).val.val =
      rootBlock Q (FiniteKinkPlumbing.outsideInclusion (sign Q)
        (FiniteKinkPorts.outsidePort ⟨(k,e),rimPortToTorus (verticalEndPort (sign Q k) e (p t))⟩)) :=
  leftRetract_slice_end Q k e (p t)

end Poincare4D.B7Based
