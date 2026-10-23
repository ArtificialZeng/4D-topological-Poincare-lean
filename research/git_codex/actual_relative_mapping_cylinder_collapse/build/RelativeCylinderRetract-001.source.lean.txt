import RelativeCylinderQuotient

noncomputable section
set_option autoImplicit false
namespace Poincare4D.RelativeMappingCylinderCollapse
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy

universe u v
variable {B : Type u} {X : Type v} [TopologicalSpace B] [TopologicalSpace X] {A : Set B}

def relativeRetraction (D : NDRData B A) (f : C(B,X)) :
    C(MappingCylinder f,relativeCore f A) :=
  ⟨fun p => ⟨relativeMotion D f (1,p),relativeMotion_finish D f p⟩,
    ((continuous_relativeMotion D f).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem relativeMotion_fixed (D : NDRData B A) (f : C(B,X)) (s : I)
    (p : MappingCylinder f) (hp : p ∈ relativeCore f A) : relativeMotion D f (s,p) = p := by
  rcases hp with ⟨x,rfl⟩ | ⟨⟨b,t⟩,hb,rfl⟩
  · exact relativeMotion_original D f s x
  · exact relativeMotion_ray_fixed D f s b hb.1 t

/-- The entire target and every prescribed core ray are fixed throughout. -/
def relativeSDR (D : NDRData B A) (f : C(B,X)) :
    StrongDeformationRetract (relativeCore f A) where
  retraction := relativeRetraction D f
  homotopy := {
    toHomotopy := {
      toContinuousMap := relativeHomotopy D f
      map_zero_left := relativeMotion_start D f
      map_one_left := fun _ => rfl }
    prop' := fun t x hx => relativeMotion_fixed D f t x hx }

/-- A nonempty calibration of the actual input structure, not a claim that
all subsets admit neighbourhood deformation data. -/
def intervalZeroNDR : NDRData I ({0} : Set I) where
  distance := ContinuousMap.id I
  motion := ⟨fun p => MappingCylinderHomotopy.contractionTime p.1 p.2,
    MappingCylinderHomotopy.continuous_contractionTime⟩
  zero_iff := fun _ => Iff.rfl
  start := fun b => Subtype.ext (by simp [MappingCylinderHomotopy.contractionTime])
  fixed := by
    intro t b hb
    have h : b = 0 := hb
    subst b
    apply Subtype.ext
    simp [MappingCylinderHomotopy.contractionTime]
  finish := by
    intro b _
    apply Subtype.ext
    simp [MappingCylinderHomotopy.contractionTime]

theorem interval_relative_resident :
    Nonempty (StrongDeformationRetract
      (relativeCore (ContinuousMap.id I) ({0} : Set I))) :=
  ⟨relativeSDR intervalZeroNDR (ContinuousMap.id I)⟩

end Poincare4D.RelativeMappingCylinderCollapse
