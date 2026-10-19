import PoincareUniverseLift

noncomputable section

open scoped ContinuousMap

namespace Poincare4D.UniverseTopologicalReduction

universe u

/-- A genuine high-universe instance of the original four-dimensional charted sphere. -/
@[instance_reducible]
def liftedSphere4ChartedSpace : ChartedSpace Euclidean4 (ULift.{u} Sphere4) :=
  (Homeomorph.ulift : ULift.{u} Sphere4 ≃ₜ Sphere4).symm.chartedSpace

/-- The lowering theorem applies to an actual original-hypothesis high-universe resident. -/
theorem liftedSphere4_small : Small.{0} (ULift.{u} Sphere4) := by
  let : ChartedSpace Euclidean4 (ULift.{u} Sphere4) := liftedSphere4ChartedSpace
  exact homotopySphere4_small
    (Homeomorph.ulift : ULift.{u} Sphere4 ≃ₜ Sphere4).toHomotopyEquiv

/-- Explicit nonempty original-hypothesis data, with no proof of Poincare assumed. -/
theorem liftedSphere4_original_hypotheses :
    let : ChartedSpace Euclidean4 (ULift.{u} Sphere4) := liftedSphere4ChartedSpace
    T2Space (ULift.{u} Sphere4) ∧
      Nonempty (ULift.{u} Sphere4 ≃ₕ Sphere4) := by
  exact ⟨inferInstance, ⟨(Homeomorph.ulift : ULift.{u} Sphere4 ≃ₜ Sphere4).toHomotopyEquiv⟩⟩

/-- Its Type0 model has a genuine homeomorphism from the original high-universe space. -/
def liftedSphere4ShrinkHomeomorph :
    let : Small.{0} (ULift.{u} Sphere4) := liftedSphere4_small
    ULift.{u} Sphere4 ≃ₜ Shrink.{0} (ULift.{u} Sphere4) := by
  let : Small.{0} (ULift.{u} Sphere4) := liftedSphere4_small
  exact Shrink.homeomorph _

end Poincare4D.UniverseTopologicalReduction
