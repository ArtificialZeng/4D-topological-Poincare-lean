import NativeInteriorWorkingTarget
import Mathlib.Geometry.Manifold.ImmersionDiff

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- This lift is used only when the whole declared source really maps into the interior. -/
def nativeInteriorLift {Z : Type} (f : Z → X) (h : ∀ z, JFour.IsInteriorPoint (f z)) :
    Z → nativeInteriorOpen X := fun z => ⟨f z, h z⟩

def nativeInteriorLiftTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (E H Z : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace Z] [ChartedSpace H Z]
    (I : ModelWithCorners ℝ E H) (f : Z → X) (_hf : ContMDiff I JFour ∞ f)
    (hinterior : ∀ z, JFour.IsInteriorPoint (f z)),
    letI := nativeInteriorAtlas X
    let fI := nativeInteriorLift f hinterior
    ContMDiff I IFour ∞ fI ∧
    (∀ z, Injective (mfderiv I IFour fI z) ↔ Injective (mfderiv I JFour f z)) ∧
    (∀ z, IsDiffImmersionAt I IFour fI z ↔ IsDiffImmersionAt I JFour f z) ∧
    (IsProperMap f → IsProperMap fI)

end Poincare4D.NativeInteriorWorkingRegion
