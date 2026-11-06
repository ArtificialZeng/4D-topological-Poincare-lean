import NativeWhitneyArcSquareCore
import OriginalSignedCornerMain

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle

namespace Poincare4D.ActualOriginalSignedPairSquares
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualImmersionSelfPairs (tangentTransport)
open ActualRetainedWhitneyCorners (matchedCircleWithCornersForPairProperty)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualCompressionCapSign (positiveFrame)

/-- A square on these particular sphere and disk germs with the original
native coordinate chart at the selected hit. -/
def originalNativeCornerSquareAtProperty {X ι : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i : ι)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) : Prop :=
    let p := (E i).val.1
    let y : ℂ := (E i).val.2
    let A := S ∘ Γ
    let B := g ∘ Δ
    let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ p
    ∃ (c₀ c : PartialDiffeomorph JFour 𝓘(ℝ,E2 × E2) X (E2 × E2) ∞) (r : ℝ),
      S p ∈ c.source ∧ c (S p) = 0 ∧
      c.source ⊆ c₀.source ∧ c.target ⊆ c₀.target ∧
      (c : X → E2 × E2) = c₀ ∧ (c.symm : E2 × E2 → X) = c₀.symm ∧
      0 < r ∧ c.target = ball (0 : E2) r ×ˢ ball (0 : E2) r ∧
      (∀ u ∈ ball (0 : E2) r,
        y + sphereComplexCoordinates u ∈ closedBall (0 : ℂ) R ∧
        g (y + sphereComplexCoordinates u) ∈ c.source ∧
        c (g (y + sphereComplexCoordinates u)) = (u,0) ∧
        (u,0) ∈ c.target ∧ c.symm (u,0) = g (y + sphereComplexCoordinates u)) ∧
      (∀ v ∈ ball (0 : E2) r,
        κ p + v ∈ κ.target ∧ S (κ.symm (κ p + v)) ∈ c.source ∧
        c (S (κ.symm (κ p + v))) = (0,v) ∧
        (0,v) ∈ c.target ∧ c.symm (0,v) = S (κ.symm (κ p + v))) ∧
      (∀ x ∈ c.source, (x ∈ range S ↔ (c x).1 = 0) ∧
        (x ∈ g '' closedBall (0 : ℂ) R ↔ (c x).2 = 0)) ∧
      let α : ℝ → E2 := fun s => (c (A s)).2
      let β : ℝ → E2 := fun t => (c (B t)).1
      let H : ℝ × ℝ → X := fun z => c.symm (β z.2, α z.1)
      ∃ ε : ℝ, 0 < ε ∧
        let interval := ball (0:ℝ) ε
        α 0 = 0 ∧ β 0 = 0 ∧
        ContDiffOn ℝ ∞ α interval ∧ ContDiffOn ℝ ∞ β interval ∧
        InjOn α interval ∧ InjOn β interval ∧
        (∀ t ∈ interval, fderiv ℝ α t (1:ℝ) ≠ 0 ∧ fderiv ℝ β t (1:ℝ) ≠ 0) ∧
        (∀ t ∈ interval, A t ∈ c.source ∧ B t ∈ c.source ∧ Δ t ∈ ball (0:ℂ) R ∧
          c (A t) = (0,α t) ∧ c (B t) = (β t,0)) ∧
        ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ H (interval ×ˢ interval) ∧
        InjOn H (interval ×ˢ interval) ∧
        (∀ t ∈ interval, H (t,0) = A t ∧ H (0,t) = B t) ∧
        ∀ z ∈ interval ×ˢ interval,
          H z ∈ c.source ∧ c (H z) = (β z.2,α z.1) ∧
          (H z ∈ range S ↔ z.2 = 0) ∧
          (H z ∈ g '' closedBall (0 : ℂ) R ↔ z.1 = 0)

def matchedCircleWithBothSquaresForPairProperty {X ι : Type} [TopologicalSpace X] [T2Space X]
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
          ∃ (h0 : A 0 = B 0) (h1 : A 1 = B 1),
            LinearIndependent ℝ ![
              tangentTransport h0 (mfderiv 𝓘(ℝ,ℝ) JFour A 0 (1:ℝ)),
              mfderiv 𝓘(ℝ,ℝ) JFour B 0 (1:ℝ)] ∧
            LinearIndependent ℝ ![
              tangentTransport h1 (mfderiv 𝓘(ℝ,ℝ) JFour A 1 (1:ℝ)),
              mfderiv 𝓘(ℝ,ℝ) JFour B 1 (1:ℝ)] ∧
          originalNativeCornerSquareAtProperty S g R E i Γ Δ ∧
          originalNativeCornerSquareAtProperty S g R E j
            (fun t => Γ (1-t)) (fun t => Δ (1-t))

def originalSignedPairSquaresTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S S' : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (E' : ι ≃ expandedSphereHits S' g R)
    (i j : ι) (σi σj : ℤ),
    ContMDiff SphereModel JFour ∞ S' → ContMDiff IPlane JFour ∞ g →
    (∀ p, JFour.IsInteriorPoint (S' p)) →
    Injective (fun k => S' (E' k).val.1) →
    (∀ k : ι, ∀ u w : EuclideanSpace ℝ (Fin 2),
      orientedSpherePlaneCoefficient oX S' g (E' k).val.1 (E' k).val.2
        (E' k).property u w =
      orientedSpherePlaneCoefficient oX S g (E k).val.1 (E k).val.2
        (E k).property u w) →
    (∀ u w : EuclideanSpace ℝ (Fin 2), positiveFrame (E i).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property u w = σi) →
    (∀ u w : EuclideanSpace ℝ (Fin 2), positiveFrame (E j).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E j).val.1 (E j).val.2
        (E j).property u w = σj) →
    σi ≠ 0 → σj ≠ 0 →
    matchedCircleWithCornersForPairProperty S' g R E' i j →
    matchedCircleWithBothSquaresForPairProperty S' g R E' i j

end Poincare4D.ActualOriginalSignedPairSquares
#print axioms Poincare4D.ActualOriginalSignedPairSquares.originalSignedPairSquaresTarget
