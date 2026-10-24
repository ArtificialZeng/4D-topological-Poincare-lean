import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualArcAnnulusBadDifferenceNext
open Set Metric

/-- The BAD DIFFERENCE set of an arc piece `a` on `I ⊆ ℝ` and an annulus piece `b` on `J ⊆ ℝ²`. -/
def badDifference {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ → V) (I : Set ℝ) (b : ℝ × ℝ → V) (J : Set (ℝ × ℝ)) : Set V :=
  (fun p : ℝ × (ℝ × ℝ) => b p.2 - a p.1) '' (I ×ˢ J)

/-- The bad set of a point `p` against an arc piece `a` on `I`. -/
def pointBad {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (p : V) (a : ℝ → V) (I : Set ℝ) : Set V :=
  (fun s => a s - p) '' I

/-- **UNPROVED specification (CL-ACTUAL-ARC-ANNULUS-BAD-DIFFERENCE).** GP-a of Freedman 1982 p.389, with dimension
count `1 + 2 < 4` and the companion `0 + 1 < 2`.
- The bad difference set has `dimH ≤ 3` and a dense complement.
- `v ∉ badDifference ↔` the translated arc misses the annulus, exactly.
- One arbitrarily small `v` avoids every pair of a countable family.
- Literal ℝ⁴ / ℂ² / ℝ² instances are included.

NOT claimed: construction of the actual arcs or annular shadows, an ambient (supported) isotopy, physical-boundary
preservation, Stage PS, 4.3, K4, DET. -/
def arcAnnulusBadDifferenceTarget : Prop :=
    -- (1) one arc piece and one annulus piece in a real 4-dimensional space
    (∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V], Module.finrank ℝ V = 4 →
      ∀ (a : ℝ → V) (I : Set ℝ) (b : ℝ × ℝ → V) (J : Set (ℝ × ℝ)),
        DifferentiableOn ℝ a I → DifferentiableOn ℝ b J →
        dimH (badDifference a I b J) ≤ 3 ∧ Dense (badDifference a I b J)ᶜ ∧
        (∀ v : V, v ∉ badDifference a I b J ↔ Disjoint ((fun s => a s + v) '' I) (b '' J))) ∧
    -- (2) countable (hence finite) families: a uniform 3-dimensional bound and ONE arbitrarily small vector
    (∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V], Module.finrank ℝ V = 4 →
      ∀ (ι κ : Type v) [Countable ι] [Countable κ] (a : ι → ℝ → V) (I : ι → Set ℝ)
        (b : κ → ℝ × ℝ → V) (J : κ → Set (ℝ × ℝ)),
        (∀ i, DifferentiableOn ℝ (a i) (I i)) → (∀ j, DifferentiableOn ℝ (b j) (J j)) →
        dimH (⋃ ij : ι × κ, badDifference (a ij.1) (I ij.1) (b ij.2) (J ij.2)) ≤ 3 ∧
        ∀ ε : ℝ, 0 < ε → ∃ v : V, ‖v‖ < ε ∧ ∀ i j, Disjoint ((fun s => a i s + v) '' I i) (b j '' J j)) ∧
    -- (3) the literal ℝ⁴, and the physical coordinates ℂ × ℂ of the original readouts
    (∀ (ι κ : Type v) [Countable ι] [Countable κ] (a : ι → ℝ → EuclideanSpace ℝ (Fin 4)) (I : ι → Set ℝ)
      (b : κ → ℝ × ℝ → EuclideanSpace ℝ (Fin 4)) (J : κ → Set (ℝ × ℝ)),
      (∀ i, DifferentiableOn ℝ (a i) (I i)) → (∀ j, DifferentiableOn ℝ (b j) (J j)) →
      ∀ ε : ℝ, 0 < ε → ∃ v : EuclideanSpace ℝ (Fin 4), ‖v‖ < ε ∧ ∀ i j, Disjoint ((fun s => a i s + v) '' I i) (b j '' J j)) ∧
    (∀ (ι κ : Type v) [Countable ι] [Countable κ] (a : ι → ℝ → (ℂ × ℂ)) (I : ι → Set ℝ)
      (b : κ → ℝ × ℝ → (ℂ × ℂ)) (J : κ → Set (ℝ × ℝ)),
      (∀ i, DifferentiableOn ℝ (a i) (I i)) → (∀ j, DifferentiableOn ℝ (b j) (J j)) →
      ∀ ε : ℝ, 0 < ε → ∃ v : (ℂ × ℂ), ‖v‖ < ε ∧ ∀ i j, Disjoint ((fun s => a i s + v) '' I i) (b j '' J j)) ∧
    -- (4) companion 0 + 1 < 2: countably many points against countably many arc pieces in a real 2-dimensional space
    (∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V], Module.finrank ℝ V = 2 →
      ∀ (P : Set V), P.Countable → ∀ (κ : Type v) [Countable κ] (a : κ → ℝ → V) (I : κ → Set ℝ),
        (∀ j, DifferentiableOn ℝ (a j) (I j)) →
        (∀ (p v : V) (j : κ), p + v ∈ a j '' I j ↔ v ∈ pointBad p (a j) (I j)) ∧
        dimH (⋃ pj : P × κ, pointBad (pj.1 : V) (a pj.2) (I pj.2)) ≤ 1 ∧
        ∀ ε : ℝ, 0 < ε → ∃ v : V, ‖v‖ < ε ∧ ∀ p ∈ P, ∀ j, p + v ∉ a j '' I j) ∧
    -- (5) the literal ℝ² companion
    (∀ (P : Set (EuclideanSpace ℝ (Fin 2))), P.Countable → ∀ (κ : Type v) [Countable κ]
      (a : κ → ℝ → EuclideanSpace ℝ (Fin 2)) (I : κ → Set ℝ), (∀ j, DifferentiableOn ℝ (a j) (I j)) →
      ∀ ε : ℝ, 0 < ε → ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < ε ∧ ∀ p ∈ P, ∀ j, p + v ∉ a j '' I j)

end Poincare4D.ActualArcAnnulusBadDifferenceNext

#print axioms Poincare4D.ActualArcAnnulusBadDifferenceNext.arcAnnulusBadDifferenceTarget
