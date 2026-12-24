import Submission.P4D.Port436
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Ambient transport between actual closed unit balls

The only geometric producer used here is Mathlib's gauge-rescaling homeomorphism
for bounded convex bodies. The original norms and topologies on both spaces are
retained. This supplies the ambient, rather than subtype-only, map needed to
transport Euclidean free balls to ordinary product-norm balls in handle models.
-/

open Set Metric

namespace Poincare4D.NormedBallAmbientTransport

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous linear equivalence gives an ambient homeomorphism carrying the
actual closed unit ball of the source exactly onto that of the target. The
resulting homeomorphism need not be linear. -/
theorem exists_homeomorph_closedUnitBall (e : E ≃L[ℝ] F) :
    ∃ H : E ≃ₜ F, H '' closedBall (0 : E) 1 = closedBall (0 : F) 1 := by
  let s : Set F := e '' closedBall (0 : E) 1
  have hc : Convex ℝ s := (convex_closedBall (0 : E) 1).linear_image e.toLinearMap
  have hk : IsCompact s := (isCompact_closedBall (0 : E) 1).image e.continuous
  have ho : IsOpen (e '' ball (0 : E) 1) :=
    e.toHomeomorph.isOpenMap _ isOpen_ball
  have hi : (interior s).Nonempty := by
    refine ⟨e 0, ?_⟩
    apply (ho.subset_interior_iff.mpr (image_mono ball_subset_closedBall))
    exact ⟨0, by simp, rfl⟩
  obtain ⟨h, _, hh, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hk.isBounded
  refine ⟨e.toHomeomorph.trans h, ?_⟩
  change (h ∘ e) '' closedBall (0 : E) 1 = closedBall (0 : F) 1
  calc
    (h ∘ e) '' closedBall (0 : E) 1 = h '' (e '' closedBall (0 : E) 1) :=
      (image_image h e _).symm
    _ = closedBall (0 : F) 1 := by
      simpa only [hk.isClosed.closure_eq] using hh

/-- The same ambient map also identifies the actual open unit balls and unit
spheres, by preservation of interior and frontier. -/
theorem exists_homeomorph_unitBalls_sphere (e : E ≃L[ℝ] F) :
    ∃ H : E ≃ₜ F,
      H '' ball (0 : E) 1 = ball (0 : F) 1 ∧
      H '' closedBall (0 : E) 1 = closedBall (0 : F) 1 ∧
      H '' sphere (0 : E) 1 = sphere (0 : F) 1 := by
  obtain ⟨H, hH⟩ := exists_homeomorph_closedUnitBall e
  refine ⟨H, ?_, hH, ?_⟩
  · simpa only [interior_closedBall _ one_ne_zero, hH] using
      H.image_interior (closedBall (0 : E) 1)
  · simpa only [frontier_closedBall _ one_ne_zero, hH] using
      H.image_frontier (closedBall (0 : E) 1)

end Poincare4D.NormedBallAmbientTransport
