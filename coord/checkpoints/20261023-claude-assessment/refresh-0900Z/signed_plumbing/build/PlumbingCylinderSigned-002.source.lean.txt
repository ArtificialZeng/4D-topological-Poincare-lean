import PlumbingCylinderTrajectory

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPlumbingMappingCylinder
open Set Metric Topology unitInterval
open GlobalSelfPlumbing

/-- Restriction of the original signed plumbing realization to its actual
positive boundary; this is the existing intrinsic local boundary. -/
def boundaryHomeomorph (negative : Bool) : ActualBoundary negative ≃ₜ CrossBoundary :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).subtype (fun p => by
      change ¬ (_ < normalRadius ∨ _ < normalRadius) ↔ _
      exact not_or.trans (and_congr not_lt not_lt))

/-- Restriction to the complement of the original local axes. -/
def awayHomeomorph (negative : Bool) : ActualAway negative ≃ₜ CrossAway :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).subtype (fun p => by
      change ¬ (_ = 0 ∨ _ = 0) ↔ _
      exact not_or)

def signedPlumbingCylinder (negative : Bool) :
    (ActualBoundary negative × PositiveTime) ≃ₜ ActualAway negative :=
  ((boundaryHomeomorph negative).prodCongr (Homeomorph.refl PositiveTime)).trans
    (modelHomeomorph.trans (awayHomeomorph negative).symm)

theorem signedPlumbingCylinder_eq (negative : Bool) (b : ActualBoundary negative)
    (t : PositiveTime) :
    (signedPlumbingCylinder negative (b,t) : LocalPatch negative) =
      GlobalPlumbingRetraction.localHomotopy negative
        (unitInterval.symm (unitTime t),b.val) := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).injective
  apply Subtype.ext
  change ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius))
    ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).symm
      (modelForward (boundaryHomeomorph negative b,t)).val)).val = _
  rw [Homeomorph.apply_symm_apply, GlobalPlumbingRetraction.localHomotopy,
    Homeomorph.apply_symm_apply]
  change modelRay (boundaryHomeomorph negative b) t.val =
    LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C
      (unitInterval.symm (unitTime t),(boundaryHomeomorph negative b).val.val)
  have hc : GlobalPlumbingRetraction.C = 2 := by norm_num [GlobalPlumbingRetraction.C]
  rw [hc]
  exact modelRay_eq_homotopy (boundaryHomeomorph negative b) (unitTime t)

theorem signedPlumbingCylinderTarget_holds : signedPlumbingCylinderTarget := by
  intro negative
  exact ⟨signedPlumbingCylinder negative,signedPlumbingCylinder_eq negative⟩

/-- The zero-time end is the original projection, not a replacement chosen
from an unrelated deformation retract. -/
def boundaryProjection (negative : Bool) :
    C(ActualBoundary negative, GlobalPlumbingCore.localAxes negative) :=
  ⟨fun b => ⟨GlobalPlumbingRetraction.localHomotopy negative (1,b.val),
      GlobalPlumbingRetraction.localHomotopy_one_mem_axes negative b.val⟩,
    ((GlobalPlumbingRetraction.continuous_localHomotopy negative).comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

def cylinderRealization (negative : Bool) : C(ActualBoundary negative × I,LocalPatch negative) :=
  ⟨fun p => GlobalPlumbingRetraction.localHomotopy negative (unitInterval.symm p.2,p.1.val),
    (GlobalPlumbingRetraction.continuous_localHomotopy negative).comp
      ((unitInterval.continuous_symm.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))⟩

@[simp] theorem cylinderRealization_zero (negative : Bool) (b : ActualBoundary negative) :
    cylinderRealization negative (b,0) = (boundaryProjection negative b).val := by
  simp [cylinderRealization,boundaryProjection]

@[simp] theorem cylinderRealization_one (negative : Bool) (b : ActualBoundary negative) :
    cylinderRealization negative (b,1) = b.val := by
  simp [cylinderRealization]

theorem cylinderRealization_positive (negative : Bool) (b : ActualBoundary negative)
    (t : PositiveTime) :
    cylinderRealization negative (b,unitTime t) =
      (signedPlumbingCylinder negative (b,t)).val :=
  (signedPlumbingCylinder_eq negative b t).symm

/-- At zero the exact identifications are precisely the actual projection's
fibers, the relation used by the mapping cylinder. -/
theorem cylinderRealization_zero_eq_iff (negative : Bool) (b c : ActualBoundary negative) :
    cylinderRealization negative (b,0) = cylinderRealization negative (c,0) ↔
      boundaryProjection negative b = boundaryProjection negative c := by
  rw [cylinderRealization_zero,cylinderRealization_zero]
  exact Subtype.val_inj

/-- Every full signed port parameter follows its existing contraction.
The same identity is valid at zero and at the original free end. -/
theorem cylinder_port (negative : Bool) (s : I) (p : Ports) :
    GlobalPlumbingRetraction.localHomotopy negative (unitInterval.symm s,localPorts negative p) =
      localPorts negative (p.1,GlobalPlumbingRetraction.portContraction (unitInterval.symm s) p.2) :=
  GlobalPlumbingRetraction.localHomotopy_port negative (unitInterval.symm s) p

theorem cylinder_port_normal (s : I) (v : closedBall (0 : Plane) normalRadius) :
    (GlobalPlumbingRetraction.normalContraction (unitInterval.symm s) v : Plane) =
      s.val • v.val := by
  simp only [GlobalPlumbingRetraction.normalContraction,unitInterval.coe_symm_eq]
  congr 1
  ring

end Poincare4D.ActualPlumbingMappingCylinder
