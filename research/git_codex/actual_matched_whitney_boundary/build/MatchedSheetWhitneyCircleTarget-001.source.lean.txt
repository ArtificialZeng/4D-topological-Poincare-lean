import TwoHalfNullCircleTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle

namespace Poincare4D.ActualMatchedWhitneyBoundary
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualOriginalCleanBoundaryArcs (cleanArcPairProperty)
open ActualOriginalResidualGroupLabels (retainedUnitWhiskers)
open WhiskeredWhitney

/-- The actual regular Whitney boundary from the same clean arcs becomes
nullhomotopic when the retained labels of its two corners agree. -/
def matchedSheetWhitneyCircleTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : C(CellBoundary 3,X)) (g : ℂ → X) (R : ℝ), 0 < R →
    ∀ (hg : Continuous (fun y : closedBall (0:ℂ) R => g y.val))
      (E : ι ≃ expandedSphereHits S g R)
      (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R)
      (hu : S qUnit = g (y0:ℂ)),
    let f : C(closedBall (0:ℂ) R,X) := ⟨fun y => g y.val,hg⟩
    let W := retainedUnitWhiskers S f qUnit y0 hu
    ∀ (L : ι → FundamentalGroup X (g (y0:ℂ))),
      (∀ (i : ι) (p : Path qUnit (E i).val.1) (q : Path y0 (E i).val.2),
        L i = whiskeredIntersectionLabel W (E i).property p q) →
      ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
      (∀ p, Injective (mfderiv SphereModel JFour S p)) →
      (∀ y ∈ closedBall (0:ℂ) R, Injective (mfderiv IPlane JFour g y)) →
      cleanArcPairProperty S g R E →
      ∀ i j : ι, i ≠ j → L i = L j →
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
          e.Nullhomotopic

end Poincare4D.ActualMatchedWhitneyBoundary
#print axioms Poincare4D.ActualMatchedWhitneyBoundary.matchedSheetWhitneyCircleTarget
