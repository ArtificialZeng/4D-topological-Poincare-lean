import B2SInteriorManifoldRank
import B2SGeneralRadialBridge

noncomputable section
set_option autoImplicit false

open Set Function Metric
open scoped ContDiff Manifold

namespace Poincare4D.B2S

/-- The repaired map and its own protected annulus feed the integrated
arbitrary-target radial construction for the same original disk. -/
theorem radial_disk_of_manifold_rank_repair
    {L : Type} [TopologicalSpace L] [T2Space L]
    [ChartedSpace E4 L] [IsManifold 𝓘(ℝ,E4) ∞ L]
    (D : DiskInput L) (F : ℂ → L)
    (hF : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ F)
    (hboundary : ∀ z : Circle, F z.val = D.F z.val)
    (himage : F '' closedBall (0 : ℂ) 1 ⊆ D.V \ D.A)
    (N : Set ℂ) (hN : IsOpen N) (hSN : sphere (0 : ℂ) 1 ⊆ N)
    (hRank : ∀ z ∈ N, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) F z)) :
    Nonempty (RadialDisk D) := by
  obtain ⟨g, _, _, _, r, hg, hTrack, hImm, _, _, _, _, _, _, _, _, _, hBoundary,
    _, hr, _, _, hAnnulus, _⟩ :=
    exists_manifold_rank_disk_with_protected_annulus D F hF hboundary himage N hN hSN hRank
  have hShell : InjOn g {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    apply hAnnulus.mono
    intro z hz
    exact ⟨mem_closedBall_zero_iff.mpr hz.2, fun h => (not_lt_of_ge hz.1) (mem_ball_zero_iff.mp h)⟩
  exact radial_disk_of_protected_annulus D g hg hBoundary hTrack hImm hr hShell

end Poincare4D.B2S
