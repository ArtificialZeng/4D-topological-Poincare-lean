import AnnularTarget
import DifferentialGeometry.Topology.Handle.Defs

/-! Frozen specification only. No theorem is asserted proved in this packet.
The supplied data are the actual local correction, never a global extension.
The normal parameter and both old closed radii remain literal. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualAttachingHandleReparam
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ActualSmoothMorseNormalProducts (E2 NormalSphereProduct NormalProductModel)
open NormalTubeParallelTransversality ActualMeridianLocalNormalForm
open ActualMarkedTubeGerm ActualRelativeMarkedNormalCorrection
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Output for the same sphere chart and same nonlinear correction. `F` is an
attaching-source reparametrization, while `E` extends it over the whole 3-handle.
Only topological regularity at the radial centre is required. -/
def handleReparamLaws (D : Opens (CellBoundary 3))
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞)
    (H : PartialDiffeomorph 𝓘(ℝ,E2 × E2) 𝓘(ℝ,E2 × E2) (E2 × E2) (E2 × E2) ∞)
    (κ₂ κ₃ e₂ e₃ : ℝ)
    (F : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2))
    (E : StandardHandle 3 2 ≃ₜ StandardHandle 3 2) : Prop :=
  (∀ q, (F q).2 = q.2) ∧
  (∀ q, (F.symm q).2 = q.2) ∧
  (∀ m, F (m, 0) = (m, 0)) ∧
  (∃ K : Set (CellBoundary 3 × E2), IsCompact K ∧ K ⊆ (D : Set (CellBoundary 3)) ×ˢ univ ∧
    ∀ q ∉ K, F q = q ∧ F.symm q = q) ∧
  (∀ N z : E2, ‖N‖ ≤ κ₂ → ‖z‖ ≤ κ₃ →
    F ((R.symm ((e₂ / κ₂) • N)).val, z) =
      ((R.symm (H.symm ((e₂ / κ₂) • N, (e₃ / κ₃) • z)).1).val, z)) ∧
  (∀ q, (E q).2 = q.2) ∧
  (∀ x, E (x, closedCellCenter 2) = (x, closedCellCenter 2)) ∧
  (∀ w, E (closedCellCenter 3, w) = (closedCellCenter 3, w)) ∧
  (∀ (m : CellBoundary 3) (w : ClosedCell 2),
    E (cellBoundaryInclusion 3 m, w) =
      (cellBoundaryInclusion 3 (F (m, κ₃ • w.val)).1, w))

/-- Analytic/topological leaf: genuine local H hypotheses, no successful global
map, isotopy, matching, orientation or cancellation input. -/
def attachingHandleReparamTarget : Prop :=
  ∀ (D : Opens (CellBoundary 3))
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞)
    (H : PartialDiffeomorph 𝓘(ℝ,E2 × E2) 𝓘(ℝ,E2 × E2) (E2 × E2) (E2 × E2) ∞)
    (κ₂ κ₃ η e₂ e₃ : ℝ),
    0 < κ₂ → 0 < κ₃ → 0 < η → 0 < e₂ → e₂ < η → 0 < e₃ → e₃ < η →
    Metric.closedBall (0 : E2) η ×ˢ Metric.closedBall (0 : E2) η ⊆ H.target →
    (∀ p ∈ H.source, (H p).2 = p.2) →
    (∀ N z : E2, ‖N‖ ≤ η → ‖z‖ ≤ η → (H.symm (N,z)).1 ∈ R.target) →
    (∀ N : E2, ‖N‖ ≤ η → H.symm (N,0) = (N,0)) →
    ∃ F E, handleReparamLaws D R H κ₂ κ₃ e₂ e₃ F E

/-- Mandatory original-data adapter: the local conditions must be derived from
the SAME proved N4d.1/N4d.3 witnesses, not added to the original raw premise.
N5 is needed upstream to obtain the annular overlap radii, not for this extension.
No claim is made here that either sign of B₀ is positive. -/
def actualCorrectionHandleReparamTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
    (h0 : ‖(0 : E2)‖ < r₂) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0,h03⟩,m)).val))
    (m₀ : CellBoundary 3) (κ₂ κ₃ a b : ℝ)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
      (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0,h03⟩,m)).val) hσ) E2 ∞)
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X))
    (c : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ,E2 × E2) X (E2 × E2) ∞)
    (Γ : PartialDiffeomorph 𝓘(ℝ,E2 × E2) 𝓘(ℝ,E2 × E2) (E2 × E2) (E2 × E2) ∞)
    (a₁ δ ε : ℝ) (J : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (P V : Set X)
    (r₁ ρ η : ℝ)
    (H : PartialDiffeomorph 𝓘(ℝ,E2 × E2) 𝓘(ℝ,E2 × E2) (E2 × E2) (E2 × E2) ∞)
    (e₂ e₃ : ℝ),
    0 < κ₂ → 0 < κ₃ →
    germLaws O₂ T₂ Os Ts h03 hσ κ₂ κ₃ a b R ξ Ψ c Γ a₁ δ ε →
    correctionLaws O₂ T₂ Os Ts h0 h03 hσ m₀ κ₂ κ₃ R ξ Ψ c Γ a₁ δ J P V r₁ ρ η H →
    0 < e₂ → e₂ < η → 0 < e₃ → e₃ < η →
    ∃ F E, handleReparamLaws _ R H κ₂ κ₃ e₂ e₃ F E

end Poincare4D.ActualAttachingHandleReparam
