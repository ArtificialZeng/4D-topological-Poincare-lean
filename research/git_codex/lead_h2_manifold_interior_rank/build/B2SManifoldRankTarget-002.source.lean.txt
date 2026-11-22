import B2SAtlasBridge

noncomputable section
set_option autoImplicit false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

namespace Poincare4D.B2S

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]

/-- One repaired disk, its compact interior support, the common protected
annulus, and the original avoiding homotopy. All smoothness and rank fields
refer to the original atlas. -/
def ManifoldRankAnnulus (D : DiskInput L) (F : ℂ → L) : Prop :=
  ∃ (g : ℂ → L) (C W : Set ℂ) (s r : ℝ),
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧
    g '' closedBall (0 : ℂ) 1 ⊆ D.V \ D.A ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z)) ∧
    0 < s ∧ s < 1 ∧
    IsCompact C ∧ C ⊆ ball 0 s ∧
    (∀ z ∉ C, g =ᶠ[𝓝 z] F) ∧
    IsOpen W ∧ sphere (0 : ℂ) 1 ⊆ W ∧
    (∀ z ∈ W, g =ᶠ[𝓝 z] F) ∧ InjOn g W ∧
    (∀ z : Circle, g z.val = D.F z.val) ∧
    0 < r ∧ r < 1 ∧
    IsCompact (closedBall (0 : ℂ) 1 \ ball 0 r) ∧
    closedBall (0 : ℂ) 1 \ ball 0 r ⊆ W ∧
    InjOn g (closedBall (0 : ℂ) 1 \ ball 0 r) ∧
    ∃ H : ContinuousMap (unitInterval × ℂ) L,
      (∀ z, H (0, z) = F z ∧ H (1, z) = g z) ∧
      (∀ t z, z ∉ ball 0 s → H (t, z) = F z) ∧
      ∀ t z, z ∈ closedBall (0 : ℂ) 1 → H (t, z) ∈ D.V \ D.A

end Poincare4D.B2S
