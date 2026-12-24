import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_32_ConvexNarrowProjection4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-- The convex strip is exact: its two angular-independent radial conditions
already imply the lower first-radius bound in the frozen shell. -/
theorem cdx24P2_quarterGuard_mem_narrowShell {u : Euc 2} (hu : u ∈ cdx24P2ConvexQuarterGuard) :
    cdx24P2QuarterModel u ∈ sub24ModelNarrowClosedShell := by
  have hu2 : ‖u‖ < 2 := by nlinarith [hu.1,norm_nonneg u]
  obtain ⟨hF,hS⟩ := cdx24P2_quarterModel_norms hu2
  have hsq : u 0 ^ 2 + u 1 ^ 2 ≤ (25 / 128 : ℝ) := by
    have h := hu.1
    rwa [euc2_norm_sq_expand] at h
  have h0 : -(5 / 16 : ℝ) ≤ u 0 := by
    by_contra! h
    have h1 : u 1 < -(5 / 16 : ℝ) := by linarith [hu.2.1]
    have h0sq : (5 / 16 : ℝ)^2 < u 0 ^ 2 := by
      nlinarith [mul_pos (show 0 < -u 0 - 5/16 by linarith)
        (show 0 < -u 0 + 5/16 by linarith)]
    have h1sq : (5 / 16 : ℝ)^2 < u 1 ^ 2 := by
      nlinarith [mul_pos (show 0 < -u 1 - 5/16 by linarith)
        (show 0 < -u 1 + 5/16 by linarith)]
    linarith
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [cliffRhoSq,hF,hS,cliffR0_sq]
    nlinarith
  · rw [hS,hF]
    linarith [hu.2.1]
  · rw [hF]
    linarith
  · rw [hF,hS]
    linarith [hu.2.2]

theorem cdx24P2_quarterGuard_iff_narrowShell {u : Euc 2} (hu : ‖u‖ < 2) :
    u ∈ cdx24P2ConvexQuarterGuard ↔ cdx24P2QuarterModel u ∈ sub24ModelNarrowClosedShell :=
  ⟨cdx24P2_quarterGuard_mem_narrowShell,cdx24P2_narrowShell_quarterModel_mem_convexGuard hu⟩

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}

/-- Literal core preimage of the narrow guard, in the exact quarter chart.
No spurious points on the negative radial side are included. -/
theorem cdx24P2_narrowShell_core_contact_iff_convexGuard
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (D : EmbeddedDisc2D)
    (hCover : ∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l →
      x.1 ∈ D.openImg)
    (hChart : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
      discCoreMap4D (Qv.Q.S.whitney l) (D.φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (cdx24P2QuarterModel u))
    (x : ClosedD2) :
    (Qv.Q.S.whitney l).core x ∈ sub24NarrowClosedShellUnion Qv ↔
      x.1 ∈ D.φ '' cdx24P2ConvexQuarterGuard := by
  refine ⟨cdx24P2_narrowShell_core_contact_in_convexGuard hLift l D hCover hChart x,?_⟩
  rintro ⟨u,hu,he⟩
  have hu2 : ‖u‖ < 2 := by nlinarith [hu.1,norm_nonneg u]
  have h := hChart u (mem_ball_zero_iff.mpr hu2)
  rw [he,discCoreMap4D_eq_core _ x] at h
  exact Set.mem_iUnion.mpr ⟨l,cdx24P2QuarterModel u,
    cdx24P2_quarterGuard_mem_narrowShell hu,h.symm⟩

end
#print axioms cdx24P2_quarterGuard_mem_narrowShell
#print axioms cdx24P2_quarterGuard_iff_narrowShell
#print axioms cdx24P2_narrowShell_core_contact_iff_convexGuard
end Poincare4DModern.Core
