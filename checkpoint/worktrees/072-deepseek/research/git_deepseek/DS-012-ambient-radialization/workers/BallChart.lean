/-
Chart-coordinate lemmas for a small ball inside an open embedding.

DS-012 ambient radialization, worker module `BallChart`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.Basic

open Set Metric

-- Some hypotheses in the target signatures are logically redundant (e.g. the ball
-- membership data in `image_ball_inj`); keep the statements verbatim.
set_option linter.unusedVariables false

abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] {u : E4 → M}

/-- The chart-cell `u '' ball 0 r` is open. -/
theorem isOpen_image_ball (hu : Topology.IsOpenEmbedding u) (r : ℝ) :
    IsOpen (u '' Metric.ball (0 : E4) r) :=
  hu.isOpenMap _ Metric.isOpen_ball

/-- Membership in the chart cell means having a coordinate in the ball. -/
theorem mem_image_ball_iff (hu : Topology.IsOpenEmbedding u) {r : ℝ} {y : M} :
    y ∈ u '' Metric.ball (0 : E4) r ↔ ∃ x : E4, ‖x‖ < r ∧ u x = y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, by simpa [Metric.mem_ball, dist_zero_right] using hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_image_of_mem u (by simpa [Metric.mem_ball, dist_zero_right] using hx)

/-- On the chart cell the inverse coordinate is the unique preimage (injectivity). -/
theorem image_ball_inj (hu : Topology.IsOpenEmbedding u) {r : ℝ} {x y : E4}
    (hx : x ∈ Metric.ball (0 : E4) r) (hy : y ∈ Metric.ball (0 : E4) r) (h : u x = u y) :
    x = y :=
  hu.isEmbedding.injective h

/-- The chart cell avoids the puncture when the ball does. -/
theorem image_ball_ne_puncture (hu : Topology.IsOpenEmbedding u) {r : ℝ}
    (h0 : (0 : E4) ∉ Metric.ball (0 : E4) r) : u 0 ∉ u '' Metric.ball (0 : E4) r := by
  rintro ⟨x, hx, hx0⟩
  obtain rfl : x = 0 := hu.isEmbedding.injective hx0
  exact h0 hx
