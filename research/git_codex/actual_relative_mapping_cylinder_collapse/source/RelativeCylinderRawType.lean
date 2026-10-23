import RelativeCylinderTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RelativeMappingCylinderCollapse
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
universe u v
def exactCylinderStatement : Prop :=
  ∀ (B : Type u) [TopologicalSpace B] (A : Set B) (D : NDRData B A),
    Continuous (cylinderMotion D) ∧
    (∀ p, cylinderMotion D (0,p) = p) ∧
    (∀ t p, p ∈ bottomAndRays A → cylinderMotion D (t,p) = p) ∧
    (∀ p, cylinderMotion D (1,p) ∈ bottomAndRays A)

def exactMappingCylinderStatement : Prop :=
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


example : relativeCylinderTarget.{u} = exactCylinderStatement.{u} := rfl
example : relativeMappingCylinderTarget.{u,v} = exactMappingCylinderStatement.{u,v} := rfl
end Poincare4D.RelativeMappingCylinderCollapse
