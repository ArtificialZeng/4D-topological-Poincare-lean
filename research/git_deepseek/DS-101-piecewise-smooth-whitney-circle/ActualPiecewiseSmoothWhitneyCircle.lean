import PiecewiseSmoothCircle
import ActualWhitneyCorners
import ActualWhitneyCircle

/-!
# Actual piecewise smooth regular Whitney-boundary circles

This is the mandatory original-data consumer for DS101.  It invokes DS100's
actual corner-regular arc theorem exactly once, keeps its SAME normal value
`a`, both finiteness statements, and for every pair of distinct actual
meetings keeps the SAME source curves `Γ, Δ`, every endpoint equation,
injectivity, source smoothness/regularity, closed-unit-interval crossing law,
ambient smoothness and everywhere nonzero ambient velocities, and BOTH endpoint
tangent-independence conclusions with the exact `equalTangentFiber ... h.symm`.

On those SAME two ambient pieces
`A t = normalSlice O T a (Γ t)` and `B t = f i (Δ t)` it applies the generic
DS101 circle glue, producing ONE embedded quotient circle whose real lift is
smooth and has nonzero actual velocity on each open half, with the exact
closed-half formulas and union range.  No circle pieces are reselected and
DS095's old original-data circle theorem is not called.

No new normal value, sphere arc, frame, immersion, tangent-independence, circle
regularity, or desired smoothness premise is added.  Corners remain data; no
globally smooth glued circle, disk, Whitney move, framing, cancellation, DET or
Poincare conclusion is asserted.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.OriginalSmoothSphereTubes
open Poincare4D.TransverseSphereIntersections

namespace Poincare4D.PiecewiseSmoothWhitneyCircle

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- Actual piecewise smooth regular Whitney-boundary circles on the exact DS100
chosen arcs.  The normal value, both finite meeting sets, and for each distinct
meeting pair the SAME `Γ, Δ`, all their endpoint/source/regularity data, and
both endpoint velocity-independence conclusions are preserved; one embedded
quotient circle is assembled on those same two ambient pieces with smooth
regular open halves and exact half formulas. -/
theorem exists_actual_piecewise_smooth_parallel_whitney_boundary_circles
    {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O)
    {iota : Type} [Fintype iota]
    (f : iota → CellBoundary 3 → X)
    (hf : ∀ i, ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (f i))
    [T2Space X]
    (hEmb : ∀ i, IsClosedEmbedding (f i))
    (hr : 0 < r) (Cf : ∀ i, ContinuousNormalFrame (f i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : NormalBall r, ‖a.val‖ < ε ∧
      (∀ i u v (h : normalSlice O T a u = f i v),
        MeetTransverseAt (normalSlice O T a) (f i) u v h) ∧
      (∀ i, {q : CellBoundary 3 × CellBoundary 3 |
        normalSlice O T a q.1 = f i q.2}.Finite) ∧
      (∀ i, (Set.range (normalSlice O T a) ∩ Set.range (f i)).Finite) ∧
      (∀ i (p q : CellBoundary 3 × CellBoundary 3),
        normalSlice O T a p.1 = f i p.2 →
        normalSlice O T a q.1 = f i q.2 →
        p ≠ q →
        ∃ Γ Δ : ℝ → CellBoundary 3,
          Γ 0 = p.1 ∧ Γ 1 = q.1 ∧ Δ 0 = p.2 ∧ Δ 1 = q.2 ∧
          Function.Injective Γ ∧ Function.Injective Δ ∧
          ContDiff ℝ ∞ (fun t => (Γ t : E3)) ∧
          ContDiff ℝ ∞ (fun t => (Δ t : E3)) ∧
          (∀ t : ℝ, deriv (fun s => (Γ s : E3)) t ≠ 0) ∧
          (∀ t : ℝ, deriv (fun s => (Δ s : E3)) t ≠ 0) ∧
          (∀ s t : unitInterval,
            normalSlice O T a (Γ (s : ℝ)) = f i (Δ (t : ℝ)) ↔
              ((s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1))) ∧
          ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
            (fun t => normalSlice O T a (Γ t)) ∧
          ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun t => f i (Δ t)) ∧
          (∀ t : ℝ, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
            (fun s => normalSlice O T a (Γ s)) t (1 : ℝ) ≠ 0) ∧
          (∀ t : ℝ, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
            (fun s => f i (Δ s)) t (1 : ℝ) ≠ 0) ∧
          (∀ t : ℝ, t = 0 ∨ t = 1 →
            ∃ h : normalSlice O T a (Γ t) = f i (Δ t),
              LinearIndependent ℝ ![
                mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
                  (fun s => normalSlice O T a (Γ s)) t (1 : ℝ),
                equalTangentFiber (𝓡∂ 4) h.symm
                  (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
                    (fun s => f i (Δ s)) t (1 : ℝ))]) ∧
          ∃ e : C(loopCircle, X), IsClosedEmbedding e ∧
            (∀ s : unitInterval,
              e (firstHalf s) = normalSlice O T a (Γ (s : ℝ))) ∧
            (∀ s : unitInterval,
              e (secondHalf s) = f i (Δ (s : ℝ))) ∧
            Set.range e =
              Set.range (fun s : unitInterval => normalSlice O T a (Γ (s : ℝ))) ∪
              Set.range (fun s : unitInterval => f i (Δ (s : ℝ))) ∧
            (∀ t ∈ Icc (0 : ℝ) (1/2),
              e (t : loopCircle) = normalSlice O T a (Γ (2*t))) ∧
            (∀ t ∈ Icc (1/2 : ℝ) 1,
              e (t : loopCircle) = f i (Δ (2-2*t))) ∧
            ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
              (fun t : ℝ => e (t : loopCircle)) (Ioo (0 : ℝ) (1/2)) ∧
            ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
              (fun t : ℝ => e (t : loopCircle)) (Ioo (1/2 : ℝ) 1) ∧
            (∀ t ∈ Ioo (0 : ℝ) (1/2),
              mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
                (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
            (∀ t ∈ Ioo (1/2 : ℝ) 1,
              mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
                (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0)) := by
  classical
  -- Invoke DS100 exactly once and keep its actual data.
  obtain ⟨a, ha, htrans, hfinParam, hfinPoint, harcs⟩ :=
    Poincare4D.ActualWhitneyCorners.exists_actual_corner_regular_parallel_whitney_boundary_arcs
      (r := r) (ε := ε) O T f hf hEmb hr Cf hε
  refine ⟨a, ha, htrans, hfinParam, hfinPoint, ?_⟩
  intro i p q hp hq hpq
  -- Preserve every DS100 conjunct for the SAME source curves.
  obtain ⟨Γ, Δ, hΓ0, hΓ1, hΔ0, hΔ1, hΓinj, hΔinj, hΓcoeff, hΔcoeff,
    hΓderiv, hΔderiv, hcross, hΓamb, hΔamb, hΓambreg, hΔambreg, hEnd⟩ :=
      harcs i p q hp hq hpq
  refine ⟨Γ, Δ, hΓ0, hΓ1, hΔ0, hΔ1, hΓinj, hΔinj, hΓcoeff, hΔcoeff,
    hΓderiv, hΔderiv, hcross, hΓamb, hΔamb, hΓambreg, hΔambreg, hEnd, ?_⟩
  -- Ambient images are injective because the source curves are and the two
  -- ambient embeddings are injective.
  have hAinj : Function.Injective (fun t : ℝ => normalSlice O T a (Γ t)) := by
    intro s t hst
    exact hΓinj ((normalSlice_closedEmbedding O T a).isEmbedding.injective hst)
  have hBinj : Function.Injective (fun t : ℝ => f i (Δ t)) := by
    intro s t hst
    exact hΔinj ((hEmb i).isEmbedding.injective hst)
  -- Actual common endpoints from the retained endpoint equations and the
  -- actual meeting equalities at `p` and `q`.
  have h0 : normalSlice O T a (Γ 0) = f i (Δ 0) := by
    calc normalSlice O T a (Γ 0) = normalSlice O T a p.1 := by rw [hΓ0]
      _ = f i p.2 := hp
      _ = f i (Δ 0) := by rw [hΔ0]
  have h1 : normalSlice O T a (Γ 1) = f i (Δ 1) := by
    calc normalSlice O T a (Γ 1) = normalSlice O T a q.1 := by rw [hΓ1]
      _ = f i q.2 := hq
      _ = f i (Δ 1) := by rw [hΔ1]
  -- One circle on these SAME two ambient pieces, with open-half regularity.
  obtain ⟨e, he, hfirst, hsecond, hrange, hleft, hright,
    hsmoothL, hsmoothR, hvelL, hvelR⟩ :=
    exists_piecewise_smooth_embedded_circle_of_two_curves
      (fun t : ℝ => normalSlice O T a (Γ t)) (fun t : ℝ => f i (Δ t))
      hΓamb hΔamb hAinj hBinj hΓambreg hΔambreg h0 h1 hcross
  exact ⟨e, he, hfirst, hsecond, hrange, hleft, hright,
    hsmoothL, hsmoothR, hvelL, hvelR⟩

end Poincare4D.PiecewiseSmoothWhitneyCircle
