import Poincare4D.FinitePhysicalInteriorCover
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Smooth charts on the SAME original finite plumbing physical interior.
No boundary rounding, Stage smooth structure, or Kirby framing is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteInteriorSmoothAtlas
open Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology GlobalSelfPlumbing FiniteOrientationTransitions

abbrev Interior {n : ℕ} (sign : Fin n → Bool) :=
  ↥((FiniteKinkBoundary.boundarySet sign)ᶜ)

def interiorMap {n : ℕ} (sign : Fin n → Bool) (i : ChartIndex n)
    (p : sourceSet i) : Interior sign :=
  ⟨chartMap sign i p, chartMap_not_mem_boundary sign i p⟩

/-- The chosen smooth charts must invert the ACTUAL local/outside/seam maps
on their entire original domains, with exactly their original ranges. -/
def finiteInteriorSmoothAtlasTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    ∃ C : ChartedSpace Ambient (Interior sign),
      (letI := C; IsManifold 𝓘(ℝ, Ambient) ∞ (Interior sign)) ∧
      ∀ x : Interior sign, ∃ i : ChartIndex n,
        (C.chartAt x).source = range (interiorMap sign i) ∧
        ∀ p : sourceSet i, C.chartAt x (interiorMap sign i p) = (p : Ambient)

end Poincare4D.ActualFiniteInteriorSmoothAtlas
