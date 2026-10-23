import NativeStationaryCleanTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualHalfDiskLensCoordinates

def toLens (z : ℂ) : ℝ × ℝ :=
  ((1 + z.re / (1 + z.im)) / 2, z.im / (2 * (1 + z.im)))

def fromLens (p : ℝ × ℝ) : ℂ :=
  ⟨(2 * p.1 - 1) / (1 - 2 * p.2), 2 * p.2 / (1 - 2 * p.2)⟩

def sourceHalfPlane : Set ℂ := {z | -1 < z.im}
def targetHalfPlane : Set (ℝ × ℝ) := {p | p.2 < 1 / 2}
def upperHalfDisk : Set ℂ := {z | Complex.normSq z ≤ 1 ∧ 0 ≤ z.im}

/-- Exact geometric obligation: the original polynomial lens, not a newly
defined image; the same rational circle clock used by the Whitney bands. -/
def halfDiskLensCoordinatesTarget : Prop :=
  ∃ D : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ℂ (ℝ × ℝ) ∞,
    (D : ℂ → ℝ × ℝ) = toLens ∧ (D.symm : ℝ × ℝ → ℂ) = fromLens ∧
    D.source = sourceHalfPlane ∧ D.target = targetHalfPlane ∧
    upperHalfDisk ⊆ D.source ∧ WholeWhitneyCollar.lens ⊆ D.target ∧
    D '' upperHalfDisk = WholeWhitneyCollar.lens ∧
    (∀ t : ℝ, D (t : ℂ) = WholeWhitneyCollar.diam ((t + 1) / 2)) ∧
    (∀ t : ℝ, D (WhitneyBoundaryRealization.UpperArc.circle t) =
      WholeWhitneyCollar.upper ((t + 1) / 2))

end Poincare4D.ActualHalfDiskLensCoordinates
