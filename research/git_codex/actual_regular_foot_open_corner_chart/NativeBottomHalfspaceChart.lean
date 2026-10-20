import OriginalRegularFootCoordinates
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualRegularFootOpenCornerChart
open ProperCobordism

abbrev NonnegativeNormal := Ici (0:ℝ)
abbrev OpenFootModel := (ℝ × EuclideanSpace ℝ (Fin 3)) × NonnegativeNormal

variable {P : Type} [TopologicalSpace P] (U : Opens P)

def bottomHalfspaceForward (w : CappedCylinder (U:Set P)) : P×NonnegativeNormal :=
  (w.val.1,⟨(w.val.2:ℝ),w.val.2.property.1⟩)

/-- A continuous total inverse extension; on the actual target the clamp is
inactive, while its values always lie below the missing top of native W. -/
def bottomHalfspaceInverse (q : P×NonnegativeNormal) : CappedCylinder (U:Set P) :=
  ⟨(q.1,⟨min (q.2:ℝ) (1/2),
    ⟨le_min q.2.property (by norm_num),(min_le_right _ _).trans (by norm_num)⟩⟩),
    by
      left
      change min (q.2:ℝ) (1/2)<1
      exact (min_le_right _ _).trans_lt (by norm_num)⟩

/-- A genuine native bottom chart, including the physical boundary, with
open source and target in their actual relative topologies. -/
def bottomHalfspaceChart : OpenPartialHomeomorph (CappedCylinder (U:Set P))
    (P×NonnegativeNormal) where
  toFun := bottomHalfspaceForward U
  invFun := bottomHalfspaceInverse U
  source := {w | (w.val.2:ℝ)<1/2}
  target := {q | (q.2:ℝ)<1/2}
  map_source' := fun _ hw=>hw
  map_target' := by
    intro q hq
    change min (q.2:ℝ) (1/2)<1/2
    rw [min_eq_left hq.le]
    exact hq
  left_inv' := by
    intro w hw
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact min_eq_left hw.le
  right_inv' := by
    intro q hq
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact min_eq_left hq.le
  open_source := isOpen_lt (by fun_prop) continuous_const
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := by
    apply Continuous.continuousOn
    unfold bottomHalfspaceForward
    fun_prop
  continuousOn_invFun := by
    apply Continuous.continuousOn
    unfold bottomHalfspaceInverse
    fun_prop

theorem bottomHalfspaceChart_bottom (p : P) :
    bottom (U:Set P) p∈(bottomHalfspaceChart U).source := by
  change (0:ℝ)<1/2
  norm_num

theorem native_mem_bottom_iff (w : CappedCylinder (U:Set P)) :
    w∈range (bottom (U:Set P)) ↔ (w.val.2:ℝ)=0 := by
  constructor
  · rintro ⟨p,rfl⟩
    rfl
  · intro ht
    refine ⟨w.val.1,?_⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact Subtype.ext ht.symm

/-- Affine height compensation on the whole true halfspace. The normal
coordinate remains the actual nonnegative native time. -/
def heightCompensation (a : ℝ) : OpenFootModel ≃ₜ OpenFootModel where
  toFun q := ((q.1.1-a+(q.2:ℝ),q.1.2),q.2)
  invFun q := ((a+q.1.1-(q.2:ℝ),q.1.2),q.2)
  left_inv q := by
    change ((a+(q.1.1-a+(q.2:ℝ))-(q.2:ℝ),q.1.2),q.2)=((q.1.1,q.1.2),q.2)
    exact Prod.ext (Prod.ext (by ring) rfl) rfl
  right_inv q := by
    change (((a+q.1.1-(q.2:ℝ))-a+(q.2:ℝ),q.1.2),q.2)=((q.1.1,q.1.2),q.2)
    exact Prod.ext (Prod.ext (by ring) rfl) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Poincare4D.ActualRegularFootOpenCornerChart
