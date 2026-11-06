import NativeWhitneyTwistCorrectPrescribedTarget
import NativeWhitneyPipingSourceArcTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyPipingPhysicalArc
open WholeWhitneyCollar (upper)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualImmersionSelfPairs (selfPairs)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)

/-- A physical piping arc on the same relative replacement of the literal
corrected disk, with a whole-lens fiber read and the whole-cap intersection. -/
def nativeWhitneyPipingPhysicalArcTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D)
    (β : ℂ → X) (O : Set ℂ),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    let cap := g '' closedBall (0 : ℂ) R
    let hits := {z : ℂ × ℂ | z.1 ∈ interior complexLens ∧
      z.2 ∈ closedBall (0 : ℂ) R ∧ β z.1 = g z.2}
    closure O ⊆ interior complexLens → EqOn β d (closure O)ᶜ →
    ContMDiff IPlane JFour ∞ β →
    (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) →
    (∀ z ∈ frontier complexLens, ∀ w ∈ complexLens, β z = β w → z = w) →
    (selfPairs β complexLens).Finite → hits.Finite →
    ∀ (p y : ℂ) (t₀ : ℝ), (p,y) ∈ hits →
    (∀ w ∈ complexLens, β w = β p → w = p) →
    t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
    let q := planeCoordinates.symm (upper t₀)
    ∃ γ : ℝ → ℂ,
      γ 0 = p ∧ γ 1 = q ∧ Injective γ ∧ ContDiff ℝ ∞ γ ∧
      (∀ t : ℝ, deriv γ t ≠ 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ interior complexLens) ∧
      deriv (pipingUpperHeight ∘ γ) 1 =
        (planeCoordinates (deriv γ 1)).2 - (1-2*t₀)*(planeCoordinates (deriv γ 1)).1 ∧
      0 < deriv (pipingUpperHeight ∘ γ) 1 ∧
      ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (β ∘ γ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour (β ∘ γ) t (1 : ℝ) ≠ 0) ∧
      IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 => β (γ t.val)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ complexLens, β w = β (γ t) → w = γ t) ∧
      β (γ 0) = g y ∧ β (γ 1) = g (D.Δ t₀) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, β (γ t) ∈ cap ↔ t = 0 ∨ t = 1) ∧
      (β ∘ γ) '' Icc (0 : ℝ) 1 ∩ cap = {g y,g (D.Δ t₀)}

end Poincare4D.ActualNativeWhitneyPipingPhysicalArc
#print axioms Poincare4D.ActualNativeWhitneyPipingPhysicalArc.nativeWhitneyPipingPhysicalArcTarget
