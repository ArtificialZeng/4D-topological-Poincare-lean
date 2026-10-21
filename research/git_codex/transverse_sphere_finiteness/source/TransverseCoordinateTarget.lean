import CleanSphereArcsTarget
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff

namespace Poincare4D.TransverseSphereFiniteness
open CleanSphereArcs

abbrev Euclidean4 := EuclideanSpace ℝ (Fin 4)

/-- Literal difference of the two coordinate sheet maps. -/
def sheetDifference (f g : Plane → Euclidean4) (p : Plane × Plane) : Euclidean4 :=
  f p.1 - g p.2

/-- Strict differentiability with an invertible derivative is the raw IFT input.
Isolation and finiteness are conclusions, never fields of this predicate. -/
def coordinateCoincidenceTarget : Prop :=
  ∀ (f g : Plane → Euclidean4), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    ∀ (p : Plane × Plane), f p.1 = g p.2 →
    ∀ (L : (Plane × Plane) ≃L[ℝ] Euclidean4),
      HasStrictFDerivAt (sheetDifference f g) (L : (Plane × Plane) →L[ℝ] Euclidean4) p →
      ∃ U : Set (Plane × Plane), IsOpen U ∧ p ∈ U ∧
        ∀ q ∈ U, f q.1 = g q.2 → q = p

end Poincare4D.TransverseSphereFiniteness
