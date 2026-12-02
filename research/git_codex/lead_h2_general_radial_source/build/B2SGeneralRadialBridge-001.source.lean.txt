import B2SGeneralRadialSource
import B2SAtlasDiskSelfFinite

open Set Function Metric
open scoped ContDiff Manifold

namespace Poincare4D.B2S

/-- The actual old-atlas finite-pair producer feeds the radial source construction. -/
theorem radial_disk_of_protected_annulus {L : Type} [TopologicalSpace L] [T2Space L]
    [ChartedSpace E4 L] [IsManifold 𝓘(ℝ,E4) ∞ L]
    (D : DiskInput L) (g : ℂ → L)
    (hg : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g)
    (hboundary : ∀ z : Circle, g z.val = D.F z.val)
    (himage : g '' closedBall 0 1 ⊆ D.V \ D.A)
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z))
    {r : ℝ} (hr1 : r < 1) (hannulus : InjOn g {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) :
    Nonempty (RadialDisk D) := by
  obtain ⟨G,_,hG,hGboundary,hGimage,hGimm,hGdoubles,_,_,_⟩ :=
    manifold_disk_self_finite_of_protected_annulus D g hg hboundary himage himm hr1 hannulus
  exact radial_disk_of_finite_pairs D G hG hGboundary hGimage hGimm hGdoubles

end Poincare4D.B2S
