import ActualSheetWhitneyCircleCore
import SimplyConnectedSourceComparison

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped unitInterval
open DifferentialGeometry.Topology (CellBoundary)
namespace Poincare4D.ActualMatchedWhitneyBoundary
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualOriginalResidualGroupLabels (retainedUnitWhiskers)
open WhiskeredWhitney

/-- The actual parameterized physical arcs are homotopic relative to their
endpoints in the original working space when their retained labels match. -/
def matchedWhitneyPathsTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X]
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
      ∀ (i j : ι), L i = L j →
        ∀ (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ),
          Continuous Γ → Continuous Δ →
          Γ 0 = (E i).val.1 → Γ 1 = (E j).val.1 →
          Δ 0 = (E i).val.2.val → Δ 1 = (E j).val.2.val →
          (∀ t ∈ Icc (0:ℝ) 1, Δ t ∈ closedBall (0:ℂ) R) →
          ∃ a b : Path (S (E i).val.1) (S (E j).val.1),
            (∀ t : unitInterval, a t = S (Γ t.val)) ∧
            (∀ t : unitInterval, b t = g (Δ t.val)) ∧
            a.Homotopic b ∧ (a.trans b.symm).Homotopic (Path.refl (S (E i).val.1))

end Poincare4D.ActualMatchedWhitneyBoundary
#print axioms Poincare4D.ActualMatchedWhitneyBoundary.matchedWhitneyPathsTarget
