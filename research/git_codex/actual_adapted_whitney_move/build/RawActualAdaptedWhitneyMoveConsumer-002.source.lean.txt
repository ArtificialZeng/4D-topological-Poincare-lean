import ActualAdaptedWhitneyMoveCore
import DifferentialGeometry.Topology.Manifold.PartialChartSupportedExtension
import NativeInteriorCharts
import Mathlib.Data.Set.Card

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualAdaptedWhitneyMove
open ManifoldRelativeImmersion
open ReferenceWhitneyIsotopy

/-- Genuine adapted chart and whole-chart original sheet preimages only. -/
theorem rawActualAdaptedWhitneyMoveConsumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Sheet0 Sheet1 : Set X) (η : ℝ) (hη : 0 < η)
    (c : OpenPartialHomeomorph Standard X)
    (hc : ContMDiffOn 𝓘(ℝ,Standard) JFour ∞ c c.source)
    (hci : ContMDiffOn JFour 𝓘(ℝ,Standard) ∞ c.symm c.target)
    (hdom : whitneyDom 4 η ⊆ c.source)
    (hSheet0 : ∀ y ∈ c.source, c y ∈ Sheet0 ↔ y ∈ whitneyA 4 2)
    (hSheet1 : ∀ y ∈ c.source, c y ∈ Sheet1 ↔ y ∈ whitneyB 4 2),
    ∃ C : Set X, IsCompact C ∧ C ⊆ c '' whitneyDom 4 η ∧
      c '' whitneyDom 4 η ⊆ c.target ∧
      c (whitneyPt 4 (-1)) ≠ c (whitneyPt 4 1) ∧
      c (whitneyPt 4 (-1)) ∈ C ∧ c (whitneyPt 4 1) ∈ C ∧
      ∃ D : ℝ → Standard ≃ₘ[ℝ] Standard,
        ContDiff ℝ ∞ (fun q : ℝ × Standard => D q.1 q.2) ∧
        ContDiff ℝ ∞ (fun q : ℝ × Standard => (D q.1).symm q.2) ∧
        (∀ y ∈ whitneyA 4 2, D 1 y ∉ whitneyB 4 2) ∧
        (∀ t, MapsTo (D t) c.source c.source) ∧
        (∀ t, MapsTo (D t).symm c.source c.source) ∧
        ∃ Φ : ℝ → X ≃ₘ⟮JFour,JFour⟯ X,
          ContMDiff (𝓘(ℝ,ℝ).prod JFour) JFour ∞ (fun q : ℝ × X => Φ q.1 q.2) ∧
          ContMDiff (𝓘(ℝ,ℝ).prod JFour) JFour ∞ (fun q : ℝ × X => (Φ q.1).symm q.2) ∧
          (∀ t x, x ∉ C → Φ t x = x ∧ (Φ t).symm x = x) ∧
          (∀ t, t ≤ 0 → ∀ x, Φ t x = x) ∧
          (∀ t, 1 ≤ t → ∀ x, Φ t x = Φ 1 x) ∧
          (∀ t, Φ t '' c.target = c.target) ∧
          (∀ t, (Φ t).symm '' c.target = c.target) ∧
          (∀ t y, y ∈ c.source →
            Φ t (c y) = c (D t y) ∧ (Φ t).symm (c y) = c ((D t).symm y)) ∧
          ((Sheet0 ∩ Sheet1) ∩ c.target = {c (whitneyPt 4 (-1)),c (whitneyPt 4 1)}) ∧
          Disjoint ((Φ 1 '' Sheet0) ∩ c.target) (Sheet1 ∩ c.target) ∧
          (Φ 1 '' Sheet0) ∩ Sheet1 = (Sheet0 ∩ Sheet1) \ {c (whitneyPt 4 (-1)),c (whitneyPt 4 1)} :=
  actualAdaptedWhitneyMoveTarget_holds

end Poincare4D.ActualAdaptedWhitneyMove
#print axioms Poincare4D.ActualAdaptedWhitneyMove.rawActualAdaptedWhitneyMoveConsumer
