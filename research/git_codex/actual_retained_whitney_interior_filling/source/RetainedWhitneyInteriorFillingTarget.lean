import RetainedWhitneyLensFillingTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology

namespace Poincare4D.ActualRetainedWhitneyInteriorFilling
open Poincare4D.WhitneyBoundaryCircle
open ActualWhitneyCircle (ClosedDisk)
open WholeWhitneyCollar (Lens Plane lens lensDiam lensUpper BoundaryComparison)
open ActualRetainedWhitneyLensFilling (retainedWhitneyCircleRead matchedCircleWithLensFillingForPairProperty)
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

/-- Interior replacement of this continuous filling, fixed near its full frontier. -/
def retainedWhitneyInteriorFillingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (A B : ℝ → X) (F : C(Lens,X)),
    (∀ t : unitInterval, F (lensDiam t) = A t) →
    (∀ t : unitInterval, F (lensUpper t) = B t) →
    (∀ t : unitInterval, JFour.IsInteriorPoint (A t)) →
    (∀ t : unitInterval, JFour.IsInteriorPoint (B t)) →
    ∃ (F' : C(Lens,X)) (N : Set Plane),
      IsOpen N ∧ frontier lens ⊆ N ∧
      (∀ z : Lens, JFour.IsInteriorPoint (F' z)) ∧
      (∀ z : Lens, z.val ∈ N → F' z = F z) ∧
      (∀ t : unitInterval, F' (lensDiam t) = A t) ∧
      (∀ t : unitInterval, F' (lensUpper t) = B t) ∧
      ∃ H : C(unitInterval × Lens, X),
        (∀ z : Lens, H (0,z) = F z ∧ H (1,z) = F' z) ∧
        (∀ t (z : Lens), z.val ∈ N → H (t,z) = F z)

def matchedCircleWithInteriorLensFillingForPairProperty {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι) : Prop :=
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
        (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
          S (Γ s) = g (Δ t) ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
        let A := S ∘ Γ
        let B := g ∘ Δ
        ContMDiff 𝓘(ℝ,ℝ) JFour ∞ A ∧ ContMDiff 𝓘(ℝ,ℝ) JFour ∞ B ∧
        (∀ t ∈ Icc (0:ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour A t (1:ℝ) ≠ 0) ∧
        (∀ t ∈ Icc (0:ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour B t (1:ℝ) ≠ 0) ∧
        ∃ e : C(loopCircle, X), IsClosedEmbedding e ∧
          (∀ s : unitInterval, e (firstHalf s) = A (s : ℝ)) ∧
          (∀ s : unitInterval, e (secondHalf s) = B (s : ℝ)) ∧
          Set.range e =
            Set.range (fun s : unitInterval => A (s : ℝ)) ∪
            Set.range (fun s : unitInterval => B (s : ℝ)) ∧
          (∀ t ∈ Icc (0 : ℝ) (1/2), e (t : loopCircle) = A (2*t)) ∧
          (∀ t ∈ Icc (1/2 : ℝ) 1, e (t : loopCircle) = B (2-2*t)) ∧
          ContMDiffOn 𝓘(ℝ,ℝ) JFour ∞
            (fun t : ℝ => e (t : loopCircle)) (Ioo (0 : ℝ) (1/2)) ∧
          ContMDiffOn 𝓘(ℝ,ℝ) JFour ∞
            (fun t : ℝ => e (t : loopCircle)) (Ioo (1/2 : ℝ) 1) ∧
          (∀ t ∈ Ioo (0 : ℝ) (1/2),
            mfderiv 𝓘(ℝ,ℝ) JFour
              (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
          (∀ t ∈ Ioo (1/2 : ℝ) 1,
            mfderiv 𝓘(ℝ,ℝ) JFour
              (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
          e.Nullhomotopic ∧
          ∃ (E : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,X)) (F : C(Lens,X)),
            BoundaryComparison E ∧
            (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ =
              e (retainedWhitneyCircleRead z)) ∧
            (∀ z : Lens, F z = D (E z)) ∧
            (∀ t : unitInterval, F (lensDiam t) = A t) ∧
            (∀ t : unitInterval, F (lensUpper t) = B t) ∧
            ∃ (F' : C(Lens,X)) (N : Set Plane),
                IsOpen N ∧ frontier lens ⊆ N ∧
                (∀ z : Lens, JFour.IsInteriorPoint (F' z)) ∧
                (∀ z : Lens, z.val ∈ N → F' z = F z) ∧
                (∀ t : unitInterval, F' (lensDiam t) = A t) ∧
                (∀ t : unitInterval, F' (lensUpper t) = B t) ∧
                ∃ H : C(unitInterval × Lens, X),
                  (∀ z : Lens, H (0,z) = F z ∧ H (1,z) = F' z) ∧
                  (∀ t (z : Lens), z.val ∈ N → H (t,z) = F z)

def matchedCircleInteriorFillingTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι),
    (∀ p, JFour.IsInteriorPoint (S p)) →
    (∀ y, JFour.IsInteriorPoint (g y)) →
    matchedCircleWithLensFillingForPairProperty S g R E i j →
    matchedCircleWithInteriorLensFillingForPairProperty S g R E i j

end Poincare4D.ActualRetainedWhitneyInteriorFilling
#print axioms Poincare4D.ActualRetainedWhitneyInteriorFilling.retainedWhitneyInteriorFillingTarget
#print axioms Poincare4D.ActualRetainedWhitneyInteriorFilling.matchedCircleInteriorFillingTarget
