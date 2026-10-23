import Poincare4D.MappingCylinderHomotopy
import DifferentialGeometry.Topology.Homotopy.DeformationRetract

noncomputable section
set_option autoImplicit false
namespace Poincare4D.RelativeMappingCylinderCollapse
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology

universe u v

/-- Actual neighbourhood deformation data, with the whole fixed set specified.
This is an explicit input; this module does not assert that every inclusion has it. -/
structure NDRData (B : Type u) [TopologicalSpace B] (A : Set B) where
  distance : C(B,I)
  motion : C(I × B,B)
  zero_iff : ∀ b, distance b = 0 ↔ b ∈ A
  start : ∀ b, motion (0,b) = b
  fixed : ∀ t b, b ∈ A → motion (t,b) = b
  finish : ∀ b, (distance b : ℝ) < 1 → motion (1,b) ∈ A

def motionTime (s t d : I) : I :=
  ⟨min ((s : ℝ) * t / d) 1,
    le_min (div_nonneg (mul_nonneg s.2.1 t.2.1) d.2.1) zero_le_one,
    min_le_right _ _⟩

def cylinderHeight (s t d : I) : I :=
  ⟨max ((1-(s : ℝ)) * t) ((t : ℝ)-d),
    (mul_nonneg (sub_nonneg.mpr s.2.2) t.2.1).trans (le_max_left _ _),
    max_le
      ((mul_le_mul_of_nonneg_right (by linarith [s.2.1] : 1-(s : ℝ) ≤ 1) t.2.1).trans
        (by simpa using t.2.2))
      ((sub_le_self _ d.2.1).trans t.2.2)⟩

def cylinderMotion {B : Type u} [TopologicalSpace B] {A : Set B}
    (D : NDRData B A) (p : I × (B × I)) : B × I :=
  (D.motion (motionTime p.1 p.2.2 (D.distance p.2.1),p.2.1),
    cylinderHeight p.1 p.2.2 (D.distance p.2.1))

def bottomAndRays {B : Type u} (A : Set B) : Set (B × I) :=
  {p | p.2 = 0 ∨ p.1 ∈ A}

def relativeCylinderTarget : Prop :=
  ∀ (B : Type u) [TopologicalSpace B] (A : Set B) (D : NDRData B A),
    Continuous (cylinderMotion D) ∧
    (∀ p, cylinderMotion D (0,p) = p) ∧
    (∀ t p, p ∈ bottomAndRays A → cylinderMotion D (t,p) = p) ∧
    (∀ p, cylinderMotion D (1,p) ∈ bottomAndRays A)

def relativeMappingCylinderTarget : Prop :=
  ∀ (B : Type u) (X : Type v) [TopologicalSpace B] [TopologicalSpace X]
    (A : Set B) (D : NDRData B A) (f : C(B,X)),
    ∃ H : C(I × MappingCylinder f,MappingCylinder f),
      (∀ p, H (0,p) = p) ∧
      (∀ t x, H (t,mappingCylinderOriginal f x) = mappingCylinderOriginal f x) ∧
      (∀ s b, b ∈ A → ∀ t,
        H (s,mappingCylinderProduct f (b,t)) = mappingCylinderProduct f (b,t)) ∧
      (∀ p, H (1,p) ∈ range (mappingCylinderOriginal f) ∪
        (mappingCylinderProduct f '' (A ×ˢ (univ : Set I)))) ∧
      (∀ s b t, H (s,mappingCylinderProduct f (b,t)) =
        mappingCylinderProduct f (cylinderMotion D (s,(b,t))))

end Poincare4D.RelativeMappingCylinderCollapse
