import HandleReparam

/-! Frozen next producer. No theorem below asserts these targets proved.
The measured normal block has either sign. The original chart and whole
original closed normal disk stay fixed; only the OUTPUT round radius is chosen.
No whole-W equivalence, N5 producer or cancellation is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSignedBeltDisk
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ActualSmoothMorseNormalProducts (E2 NormalSphereProduct NormalProductModel)
open NormalTubeParallelTransversality ActualMeridianLocalNormalForm
open ActualMarkedTubeGerm ActualRelativeMarkedNormalCorrection
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The literal two signed reference normal parameters: false=id, true flips
coordinate zero. The sign is measured from the ORIGINAL block, not selected to
force positive orientation. -/
def signedParameter (negative : Bool) (w : E2) : E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => if negative && (i == 0) then -(w i) else w i)

/-- The exact whole original disk, its inverse, and the extension over the
ORIGINAL two-handle source. `K` is not an ambient W map. `Eb` preserves the
first handle coordinate and its core; the whole attaching region is preserved
as a SET, not claimed pointwise fixed. -/
def signedBeltDiskLaws
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (B : E2 →L[ℝ] E2) (e : ℝ) (negative : Bool) (ell : ℝ)
    (K : CellBoundary 3 ≃ₜ CellBoundary 3)
    (Eb : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) : Prop :=
  (negative = true ↔ LinearMap.det (B : E2 →ₗ[ℝ] E2) < 0) ∧
  0 < ell ∧ Metric.closedBall (0:E2) ell ⊆ ξ.target ∧
  K (ξ.symm 0) = ξ.symm 0 ∧
  (∃ C : Set (CellBoundary 3), IsCompact C ∧ C ⊆ ξ.source ∧
    ∀ y ∉ C, K y = y ∧ K.symm y = y) ∧
  (∀ w : E2, ‖w‖ ≤ 1 →
    K (ξ.symm (B (e • w))) = ξ.symm (ell • signedParameter negative w) ∧
    K.symm (ξ.symm (ell • signedParameter negative w)) = ξ.symm (B (e • w))) ∧
  (∀ p, (Eb p).1 = p.1 ∧ (Eb.symm p).1 = p.1) ∧
  (∀ n, Eb (n, closedCellCenter 3) = (n, closedCellCenter 3)) ∧
  (∀ p, ‖((Eb p).2 : EuclideanSpace ℝ (Fin 3))‖ = ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖) ∧
  (∀ (n : ClosedCell 2) (y : CellBoundary 3),
    Eb (n, cellBoundaryInclusion 3 y) = (n, cellBoundaryInclusion 3 (K y)) ∧
    Eb.symm (n, cellBoundaryInclusion 3 y) = (n, cellBoundaryInclusion 3 (K.symm y))) ∧
  Eb '' attachingRegion 2 3 = attachingRegion 2 3

/-- Full old ellipsoid is the actual input; there is no successful normalization,
positive determinant, new tube or chosen-at-will replacement disk hypothesis. -/
def signedBeltDiskTarget : Prop :=
  ∀ (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (B : E2 →L[ℝ] E2) (e : ℝ),
    0 < e → LinearMap.det (B : E2 →ₗ[ℝ] E2) ≠ 0 →
    (∀ z : E2, ‖z‖ ≤ e → B z ∈ ξ.target) →
    ∃ negative ell K Eb, signedBeltDiskLaws ξ B e negative ell K Eb

/-- Mandatory SAME package adapter: invertibility and the full ellipsoid
membership are consequences of correctionLaws and overlapLaws. These are the
actual upstream witnesses, whose global overlap branch retains N5 explicitly. -/
def actualSignedBeltDiskTarget : Prop :=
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
    overlapLaws O₂ T₂ Os Ts h03 hσ κ₂ κ₃ R ξ Ψ Γ J η H e₂ e₃ →
    ∃ negative ell K Eb,
      signedBeltDiskLaws ξ (normalBlock Γ 0) e₃ negative ell K Eb

end Poincare4D.ActualSignedBeltDisk

#print axioms Poincare4D.ActualSignedBeltDisk.signedBeltDiskTarget
#print axioms Poincare4D.ActualSignedBeltDisk.actualSignedBeltDiskTarget
