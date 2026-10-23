import StageMappingCylinderMain

/-! Freedman p.389: actual positive-time boundary copies and annular shadows.
This freezes only the topological geometric input on the original Stage.
It does not assert smooth general position, locally flat annuli or Kirby framing. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageBoundaryLayers
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageConnectingSpine
open ActualFiniteStageMappingCylinder ActualFiniteStageRays

def layer (T : LevelTree) (N : ℕ) (t : I) : C(PositiveBoundary T N,Stage T N) :=
  (actualRay T N).comp ⟨fun a => (a,t),continuous_id.prodMk continuous_const⟩

def shadow (T : LevelTree) (N : ℕ) (γ : C(loopCircle,PositiveBoundary T N))
    (r s : I) : C(loopCircle × I,Stage T N) :=
  (actualRay T N).comp ⟨fun p => (γ p.1,Icc.convexComb r s p.2),
    (γ.continuous.comp continuous_fst).prodMk
      ((Icc.continuous_convexComb r s).comp continuous_snd)⟩

/-- The full topological layer/shadow contract, with no successful geometric input.
The boundary circle itself is explicitly an input, not a claimed existence theorem. -/
def stageBoundaryLayersTarget : Prop :=
  ∀ (T : LevelTree) (N : ℕ),
    (∀ (t : I), t ≠ 0 → IsClosedEmbedding (layer T N t)) ∧
    (∀ (s t : I), s ≠ 0 → t ≠ 0 → s ≠ t →
      Disjoint (range (layer T N s)) (range (layer T N t))) ∧
    (∀ (a : PositiveBoundary T N) (t : I), t ≠ 0 →
      (actualRay T N (a,t) ∈ negativeFace T N ↔ a ∈ edge T N)) ∧
    (∀ (γ : C(loopCircle,PositiveBoundary T N)), Injective γ →
      ∀ (r s : I), 0 < r → r < s →
      IsClosedEmbedding (shadow T N γ r s) ∧
      (∀ z, shadow T N γ r s (z,0) = layer T N r (γ z)) ∧
      (∀ z, shadow T N γ r s (z,1) = layer T N s (γ z)) ∧
      (∀ p, shadow T N γ r s p ∉ connectingSpine T N) ∧
      (∀ p, shadow T N γ r s p ∈ negativeFace T N ↔ γ p.1 ∈ edge T N) ∧
      (∀ t : I, r ≤ t → t ≤ s →
        range (shadow T N γ r s) ∩ range (layer T N t) =
          range (fun z => layer T N t (γ z)))) ∧
    (∀ (γ δ : C(loopCircle,PositiveBoundary T N)),
      Disjoint (range γ) (range δ) → ∀ (r s u v : I),
      0 < r → r < s → 0 < u → u < v →
      Disjoint (range (shadow T N γ r s)) (range (shadow T N δ u v)))

end Poincare4D.ActualStageBoundaryLayers
#print axioms Poincare4D.ActualStageBoundaryLayers.stageBoundaryLayersTarget
