import RegularSphereArcs

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualRepairedSphereCleanArcs
open Set Function Metric
open scoped ContDiff
open DifferentialGeometry.Topology (CellBoundary)

/-- The two arcs lie on the same repaired sphere and opposing disk. Their
physical traces are injective and meet precisely at the chosen incidences. -/
def cleanPhysicalArcsTarget : Prop :=
  ∀ (X ι : Type) [Finite ι] (S : CellBoundary 3 → X) (g : ℂ → X)
    (R : ℝ), 0 < R →
    ∀ (E : ι ≃ {z : CellBoundary 3 × closedBall (0:ℂ) R // S z.1 = g (z.2:ℂ)}),
    Injective (fun k => S (E k).val.1) →
    {z : CellBoundary 3 × CellBoundary 3 | z.1 ≠ z.2 ∧ S z.1 = S z.2}.Finite →
    {z : closedBall (0:ℂ) R × closedBall (0:ℂ) R |
      z.1 ≠ z.2 ∧ g (z.1:ℂ) = g (z.2:ℂ)}.Finite →
    ∀ i j : ι, i ≠ j → ((E i).val.2 : ℂ) ∈ ball (0:ℂ) R →
    ((E j).val.2 : ℂ) ∈ ball (0:ℂ) R →
    let badSphere : Set (CellBoundary 3) :=
      Prod.fst '' {z : CellBoundary 3 × CellBoundary 3 | z.1 ≠ z.2 ∧ S z.1 = S z.2} ∪
      (fun k : ι => (E k).val.1) '' {k | k ≠ i ∧ k ≠ j}
    let badDisk : Set (closedBall (0:ℂ) R) :=
      Prod.fst '' {z : closedBall (0:ℂ) R × closedBall (0:ℂ) R |
        z.1 ≠ z.2 ∧ g (z.1:ℂ) = g (z.2:ℂ)} ∪
      (fun k : ι => (E k).val.2) '' {k | k ≠ i ∧ k ≠ j}
    ∃ (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ),
      Γ 0 = (E i).val.1 ∧ Γ 1 = (E j).val.1 ∧
      Δ 0 = (E i).val.2.val ∧ Δ 1 = (E j).val.2.val ∧
      Injective Γ ∧ Injective Δ ∧
      ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
      ContDiff ℝ ∞ Δ ∧
      (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
      (∀ t : ℝ, deriv Δ t ≠ 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        Γ t ∉ badSphere ∧ Δ t ∈ ball (0:ℂ) R ∧ Δ t ∉ Subtype.val '' badDisk) ∧
      InjOn (S ∘ Γ) (Icc (0:ℝ) 1) ∧ InjOn (g ∘ Δ) (Icc (0:ℝ) 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        S (Γ s) = g (Δ t) ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)

end Poincare4D.ActualRepairedSphereCleanArcs
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.cleanPhysicalArcsTarget
