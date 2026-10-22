import ChartRelativePasting
import Mathlib.Data.Finset.Lattice.Fold

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl
open CoreReembedding.WhitneyGeneralPosition
open Poincare4D.ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The exact original-data finite margin, including a useful stronger clause
on ALL of B, even if the family of future constraints is empty. -/
def finiteChartMarginTarget : Prop :=
  ∀ {ι : Type*} [Fintype ι]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ → X) (_hδ : Continuous δ) (B : Set ℂ) (_hB : IsCompact B)
    (_hchart : MapsTo δ B e.source)
    (A : ι → Set ℂ) (O : ι → Set X)
    (_hA : ∀ i, IsCompact (A i)) (_hO : ∀ i, IsOpen (O i))
    (_hAO : ∀ i, MapsTo δ (A i) (O i)),
    ∃ ε : ℝ, 0 < ε ∧
      (∀ z ∈ B, ∀ y : Ambient, ‖y-e (δ z)‖ < ε → y ∈ e.target) ∧
      ∀ i z, z ∈ A i ∩ B → ∀ y : Ambient,
        ‖y-e (δ z)‖ < ε → y ∈ e.target ∧ e.symm y ∈ O i

/-- Complete actual chartPath/chartPaste consumer: the one uniform margin is
constructed from compact original geometry, not supplied as a success input.
The perturbation remains in the current chart AND all future source ranges. -/
def finiteChartPreservationTarget : Prop :=
  ∀ {ι : Type*} [Fintype ι]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ → X) (_hδ : Continuous δ) (B : Set ℂ) (_hB : IsCompact B)
    (_hchart : MapsTo δ B e.source)
    (A : ι → Set ℂ) (O : ι → Set X)
    (_hA : ∀ i, IsCompact (A i)) (_hO : ∀ i, IsOpen (O i))
    (_hAO : ∀ i, MapsTo δ (A i) (O i)),
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (c g : ℂ → Ambient) (V : Set ℂ) (_hV : IsOpen V) (_hVB : V ⊆ B)
      (_heq : EqOn c (e ∘ δ) V) (_hsmall : ∀ z ∈ V, ‖g z-c z‖ < ε),
      (∀ t z, z ∈ V → coordinateSegment c g (t,z) ∈ e.target) ∧
      (∀ (t : unitInterval) i, MapsTo (fun z => chartPath e δ c g V (t,z)) (A i) (O i)) ∧
      ∀ i, MapsTo (chartPaste e δ g V) (A i) (O i)

end Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl
