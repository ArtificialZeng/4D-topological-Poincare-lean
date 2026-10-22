import CutoffRadialRoot
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCutoffRadialRoot
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ActualJointRoundingContract

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X → ℝ} {c η : ℝ}
  {D : MorseChart 5 2 (by decide) c I f}

def parameterSet (b : ℝ) : Set (ℝ×Neg) :=
  {p | p.1∈Icc 0 1 ∧ ‖p.2‖^2≤3*b/4}

def jointRoot (q : RoundingData D η) (b : ℝ) (hb : 0<b) (hq : Ratios q b)
    (p : ℝ×Neg) : ℝ := radialRoot q b hb hq p.1 (‖p.2‖^2)

/-- Actual local smooth extensions at every point, including parameter endpoints.
The totalized selection is not claimed smooth outside its parameter domain. -/
def actualCutoffRadialSmoothTarget : Prop :=
  ∀ (q : RoundingData D η) (b : ℝ) (hb : 0<b) (hq : Ratios q b)
    (p : ℝ×Neg), p∈parameterSet b →
    ∃ φ : ℝ×Neg → ℝ,
      ContDiffAt ℝ ∞ φ p ∧ φ p=jointRoot q b hb hq p ∧
      ∀ᶠ z in 𝓝 p, 0<φ z ∧
        (z∈parameterSet b → φ z=jointRoot q b hb hq z) ∧
        ∀ y : Pos, ‖y‖=1 →
          modelSublevelFamily (by decide : 2≤5) c q.ε q.r q.δ q.R₀ q.R₁ z.1
            (radialPoint z.2 y (φ z))=0

end Poincare4D.ActualCutoffRadialRoot
