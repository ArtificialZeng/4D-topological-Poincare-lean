import Poincare4D.ExplicitFiniteGeneratorTubes
import Poincare4D.TubeCoreCoordinates

noncomputable section
set_option autoImplicit false
namespace Poincare4D.SeamCornerProbe
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing

/-- First half of the periodic family, for EVERY transverse parameter. -/
theorem periodicFamily_first_half (negative : Bool) (t : I) (q : BoundaryPeriodicFamily.Transverse) :
    BoundaryPeriodicFamily.periodicFamily negative ((((t:ℝ)/2:ℝ):loopCircle),q) =
      BoundaryPeriodicFamily.localFamily negative (t,q) := by
  let s : I := ⟨(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
  change BoundaryPeriodicFamily.periodicFamily negative (((s:ℝ):loopCircle),q)=_
  rw [BoundaryPeriodicFamily.periodicFamily_interval]
  simp only [ParametricCirclePasting.closedPath,Path.trans_apply]
  rw [dite_eq_left (by change (t:ℝ)/2≤1/2;linarith [t.2.2])]
  apply congrArg (fun a : I=>BoundaryPeriodicFamily.localFamily negative (a,q))
  apply Subtype.ext
  change 2*((t:ℝ)/2)=(t:ℝ)
  ring

/-- Second half, for EVERY transverse parameter. -/
theorem periodicFamily_second_half (negative : Bool) (t : I) (q : BoundaryPeriodicFamily.Transverse) :
    BoundaryPeriodicFamily.periodicFamily negative ((((1+(t:ℝ))/2:ℝ):loopCircle),q) =
      BoundaryPeriodicFamily.outsideFamily negative (unitInterval.symm t,q) := by
  let s : I := ⟨(1+(t:ℝ))/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
  change BoundaryPeriodicFamily.periodicFamily negative (((s:ℝ):loopCircle),q)=_
  rw [BoundaryPeriodicFamily.periodicFamily_interval]
  simp only [ParametricCirclePasting.closedPath,Path.trans_apply]
  split_ifs with h
  · have ht : t=0 := Subtype.ext (by change (t:ℝ)=0;change (1+(t:ℝ))/2≤1/2 at h;linarith [t.2.1])
    subst t
    change BoundaryPeriodicFamily.localFamily negative (⟨2*((1+(0:ℝ))/2),_⟩,q)=_
    have he : (⟨2*((1+(0:ℝ))/2),by norm_num⟩:I)=1 := Subtype.ext (by norm_num)
    rw [he,BoundaryPeriodicFamily.faces_one,unitInterval.symm_zero]
  · apply congrArg (fun a : I=>BoundaryPeriodicFamily.outsideFamily negative (a,q))
    apply Subtype.ext
    change 1-(2*((1+(t:ℝ))/2)-1)=1-(t:ℝ)
    ring

/-- The local-half point in its plumbing patch, for every transverse parameter. -/
def localPoint (negative : Bool) (t : I) (q : BoundaryPeriodicFamily.Transverse) : LocalPatch negative :=
  GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
    (BoundaryPeriodicLocal.physicalPoint
      (BoundaryPeriodicLocal.localCoordinates negative
        (BoundaryPeriodicLocal.longitudinal negative t,(q.1:ℝ),q.2))
      (BoundaryPeriodicLocal.sigma_mem_of_between negative _ _ _
        (BoundaryPeriodicLocal.longitudinal_mem negative t)
        (abs_lt.mpr (BoundaryPeriodicFamily.localTransverse q).1.2)))

theorem localPoint_formula (negative : Bool) (t : I) (q : BoundaryPeriodicFamily.Transverse) :
    localInclusion negative (localPoint negative t q) =
      (BoundaryPeriodicFamily.localFamily negative (t,q) : Space negative) := rfl

theorem localPoint_realization (negative : Bool) (t : I) (q : BoundaryPeriodicFamily.Transverse) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) (localPoint negative t q) =
      BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative
        (BoundaryPeriodicLocal.longitudinal negative t,(q.1:ℝ),q.2)) :=
  congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

/-- The protected single-kink tube on the full closed disk, read in the periodic family. -/
example (negative : Bool) (z : loopCircle) (w : closedBall (0:Plane) (ExplicitProtectedTube.radius negative)) :
    ExplicitProtectedTube.tube negative (z,w) = BoundaryPeriodicFamily.periodicFamily negative
      (z,(⟨(w:Plane).re,ExplicitPeriodicTube.re_mem_width (ExplicitProtectedTube.radius_lt_width negative) w⟩,
        (w:Plane).im)) := ExplicitProtectedTube.tube_apply negative z w

/-- Finite transfer: the finite tube's old coordinates. -/
example {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (p : ExplicitFiniteGeneratorTubes.SolidTorus sign k) :
    FiniteKinkGeneratorTubes.oldMap sign (ExplicitFiniteGeneratorTubes.coordinateLift sign k p) =
      ⟨k,(ExplicitProtectedTube.tube (sign k) (p.1,ExplicitFiniteGeneratorTubes.diskInclusion sign k p.2) :
        Space (sign k))⟩ := ExplicitFiniteGeneratorTubes.coordinateLift_spec sign k p

end Poincare4D.SeamCornerProbe
