import SignedBelt
import ReferencePairModel

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSignedReferencePairNextSpec
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ActualSmoothMorseNormalProducts (E2 NormalSphereProduct NormalProductModel)
open NormalTubeParallelTransversality ActualMeridianLocalNormalForm
open ActualMarkedTubeGerm ActualRelativeMarkedNormalCorrection ActualSignedBeltDisk
open Geometric23Cancellation
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Literal bottom cap of the fixed reference cylinder, with its entire old disk parameter. -/
def cylinderCap (w : ClosedCell 2) : CellBoundary 3 :=
  let p : ReferencePair.cyl := ⟨(0,(w:E2)),le_rfl,by norm_num,w.property⟩
  ⟨(ReferencePair.cylBall p : ReferencePair.E3),
    (ReferencePair.cylBall_boundary p).mp ⟨p.property,Or.inl rfl⟩⟩

/-- Literal sloped cap of the fixed reference cone. No smoothness at N=0 is asserted. -/
def coneCap (N : ClosedCell 2) : CellBoundary 3 :=
  let p : StandardPair.cone3 := ⟨((N:E2),1-‖(N:E2)‖),
    sub_nonneg.mpr N.property,by linarith⟩
  ⟨(ReferencePair.coneBall p : ReferencePair.E3),
    (ReferencePair.coneBall_boundary p).mp ⟨p.property,Or.inr (by change ‖(N:E2)‖+(1-‖(N:E2)‖)=1; ring)⟩⟩

/-- Actual pointwise caps and their inverse markings; no cap-equivalence success is a raw input. -/
def referenceCapLaws (D : Opens (CellBoundary 3))
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞)
    (ell e₂ : ℝ) (K₂ K₃ : CellBoundary 3 ≃ₜ CellBoundary 3) : Prop :=
  (∀ w : ClosedCell 2,
    K₂ (ξ.symm (ell • (w:E2))) = cylinderCap w ∧
    K₂.symm (cylinderCap w) = ξ.symm (ell • (w:E2))) ∧
  (∀ N : ClosedCell 2,
    K₃ (R.symm (e₂ • (N:E2))).val = coneCap N ∧
    K₃.symm (coneCap N) = (R.symm (e₂ • (N:E2))).val)

/-- Whole original handle source extensions. Attaching regions are only setwise preserved. -/
def wholeHandleCapLaws (K₂ K₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
    (E₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
    (E₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2) : Prop :=
  (∀ p, (E₂ p).1=p.1 ∧ (E₂.symm p).1=p.1) ∧
  (∀ p, (E₃ p).2=p.2 ∧ (E₃.symm p).2=p.2) ∧
  (∀ (N : ClosedCell 2) (y : CellBoundary 3),
    E₂ (N,cellBoundaryInclusion 3 y)=(N,cellBoundaryInclusion 3 (K₂ y)) ∧
    E₂.symm (N,cellBoundaryInclusion 3 y)=(N,cellBoundaryInclusion 3 (K₂.symm y))) ∧
  (∀ (m : CellBoundary 3) (w : ClosedCell 2),
    E₃ (cellBoundaryInclusion 3 m,w)=(cellBoundaryInclusion 3 (K₃ m),w) ∧
    E₃.symm (cellBoundaryInclusion 3 m,w)=(cellBoundaryInclusion 3 (K₃.symm m),w)) ∧
  (∀ N, E₂ (N,closedCellCenter 3)=(N,closedCellCenter 3)) ∧
  (∀ w, E₃ (closedCellCenter 3,w)=(closedCellCenter 3,w)) ∧
  E₂ '' attachingRegion 2 3=attachingRegion 2 3 ∧
  E₃ '' attachingRegion 3 2=attachingRegion 3 2

/-- New geometric producer: no supplied sphere map, successful cap identification or final cancellation. -/
def originalChartReferenceCapsTarget : Prop :=
  ∀ (D : Opens (CellBoundary 3))
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞) (ell e₂ : ℝ),
    0<ell → 0<e₂ →
    Metric.closedBall (0:E2) ell ⊆ ξ.target →
    Metric.closedBall (0:E2) e₂ ⊆ R.target →
    ∃ (K₂ K₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
      (E₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
      (E₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2),
      referenceCapLaws D ξ R ell e₂ K₂ K₃ ∧ wholeHandleCapLaws K₂ K₃ E₂ E₃

/-- Original native adapter: SAME supplied ξ/R/Γ and full original e₃ disk.
N5 remains needed upstream to produce overlapLaws; it is not proved here. -/
def actualSignedReferenceCapsTarget : Prop :=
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
    ∃ negative ell Kb Eb,
      signedBeltDiskLaws ξ (normalBlock Γ 0) e₃ negative ell Kb Eb ∧
      Metric.closedBall (0:E2) e₂ ⊆ R.target ∧
      ∃ (K₂ K₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
        (E₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
        (E₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2),
        referenceCapLaws
          (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0,h03⟩,m)).val) hσ)
          ξ R ell e₂ K₂ K₃ ∧ wholeHandleCapLaws K₂ K₃ E₂ E₃


end Poincare4D.ActualSignedReferencePairNextSpec
