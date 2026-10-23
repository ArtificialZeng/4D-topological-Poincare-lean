import ActualAttachingTubeMain
import RelativeCylinderTarget
import Mathlib.Topology.OpenPartialHomeomorph.Basic

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAttachingCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockCorner RelativeMappingCylinderCollapse
variable {n : ℕ}

theorem originalTube_mem_positive (sign : Fin n → Bool) (k : Fin n)
    (p : ExplicitFiniteGeneratorTubes.SolidTorus sign k) :
    ExplicitFiniteGeneratorTubes.tube sign k p ∈ positiveBoundary sign := by
  apply subset_closure
  refine ⟨ExplicitFiniteGeneratorTubes.tube_mem_boundary sign k p,?_⟩
  intro h
  rw [negativeFace_eq_raw] at h
  obtain ⟨a,ha⟩ := h
  exact ExplicitFiniteGeneratorTubes.tube_avoids_outerCollar sign k p
    ⟨(a,0),(FiniteChildOuterCollar.collar_zero sign a).trans ha⟩

def originalPositiveTube (sign : Fin n → Bool) (k : Fin n) :
    C(ExplicitFiniteGeneratorTubes.SolidTorus sign k,PositiveBoundary sign) where
  toFun p := ⟨ExplicitFiniteGeneratorTubes.tube sign k p,originalTube_mem_positive sign k p⟩
  continuous_toFun := (ExplicitFiniteGeneratorTubes.tube sign k).continuous.subtype_mk _

def originalCore (sign : Fin n → Bool) (k : Fin n) : Set (PositiveBoundary sign) :=
  range (fun z : loopCircle => originalPositiveTube sign k (z,ExplicitFiniteGeneratorTubes.center sign k))

def radialClosedDisk (δ : ℝ) (t : I) (w : closedBall (0 : Plane) δ) : closedBall (0 : Plane) δ :=
  ⟨(1 - (t : ℝ)) • (w : Plane), by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])).trans
      (mem_closedBall_zero_iff.mp w.2)⟩

/-- The actual global neighborhood deformation, not a successful input. -/
def actualAttachingCoreNDRTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n),
    ∃ D : NDRData (PositiveBoundary sign) (originalCore sign k),
      (∀ (t : I) (z : loopCircle)
        (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
        D.motion (t,originalPositiveTube sign k (z,w)) =
          originalPositiveTube sign k (z,radialClosedDisk (ExplicitFiniteGeneratorTubes.radius sign k) t w)) ∧
      (∀ (z : loopCircle)
        (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
        (D.distance (originalPositiveTube sign k (z,w)) : ℝ) =
          min (‖(w : Plane)‖ / ExplicitFiniteGeneratorTubes.radius sign k) 1) ∧
      ∃ K : Set (PositiveBoundary sign), IsCompact K ∧
        Disjoint K {b | b.val ∈ range (FiniteChildOuterCollar.collar sign)} ∧
        (∀ (t : I) b, b ∉ K → D.motion (t,b) = b)

end Poincare4D.ActualAttachingCoreNDR
