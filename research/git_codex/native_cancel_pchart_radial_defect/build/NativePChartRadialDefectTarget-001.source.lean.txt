import NativeCancelModel

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefect
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ModelField
open DifferentialGeometry.Topology.Morse.CellAttachment CancelModel

/-- The actual nonnormalized p-side radial defect, retaining the origin. -/
def radialDefect (e y : Fin 5 → ℝ) : ℝ :=
  morseNorm 5 y^2-axial e y*morseNorm 5 y

/-- Literal derivative rate. At y=0 the numerator vanishes and the true
rate is zero, proved in the main module without differentiating norm at zero. -/
def radialDefectRate (e y v : Fin 5 → ℝ) : ℝ :=
  2*dot y v-axial e v*morseNorm 5 y-axial e y*dot y v/morseNorm 5 y

/-- Every true Fin5 curve derivative produces the true radial-defect
curve derivative at EVERY point, with no nonzero or desired-norm premise.
The fixed e is arbitrary; no unit-axis assumption is necessary. -/
def radialDefectTarget : Prop :=
  ∀ (e : Fin 5 → ℝ) (y : ℝ → Fin 5 → ℝ) (v : Fin 5 → ℝ) (s : ℝ),
    HasDerivAt y v s →
    HasDerivAt (fun t => radialDefect e (y t)) (radialDefectRate e (y s) v) s

#check radialDefectTarget
#print radialDefectTarget
end Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefect
