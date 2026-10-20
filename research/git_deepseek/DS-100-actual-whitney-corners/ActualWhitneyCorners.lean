import TransverseCurveVelocities
import ActualAmbientRegularWhitneyBoundaryArcs
import CoordinateSphereDerivatives

/-!
# Actual corner velocity independence for the Whitney boundary arcs

This is the mandatory actual original-data consumer for DS100.  It invokes the
delivered DS099 theorem exactly once, keeps its actual normal value `a`, both
finiteness statements, and for every requested pair of distinct actual meetings
keeps the SAME two source curves `Γ, Δ`, all endpoints, injectivity, source
smoothness/regularity, endpoint-only crossing law, ambient smoothness and
everywhere nonzero ambient tangent velocities.

It then appends the genuine geometric conclusion missing from DS099: at each
end of the SAME actual arcs the two forward velocities are linearly independent
in the actual common tangent fiber, as a consequence of the already supplied
actual transversality `MeetTransverseAt` and the actual nonzero velocities.

No new `a`, `Γ` or `Δ` is chosen, no arc producer is reselected, and no
immersion, rank, framing, disk, Whitney move, orientation/sign, cancellation,
DET or Poincare hypothesis is added.  The equality proof in the endpoint
conclusion is produced from the actual meeting equalities, not assumed.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualWhitneyCorners
open DifferentialGeometry.Topology
open Poincare4D.ActualAmbientRegularWhitneyBoundaryArcs
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.OriginalSmoothSphereTubes
open Poincare4D.TransverseSphereIntersections

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- The actual DS099 arcs, unchanged, with actual corner velocity independence
at the two endpoints of the SAME arcs.  The chosen normal value, both finite
meeting sets, the source curves and all their regularity data are preserved
verbatim; only the endpoint independence conclusion is appended. -/
theorem exists_actual_corner_regular_parallel_whitney_boundary_arcs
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
      (∀ i, (range (normalSlice O T a) ∩ range (f i)).Finite) ∧
      (∀ i (p q : CellBoundary 3 × CellBoundary 3),
        normalSlice O T a p.1 = f i p.2 →
        normalSlice O T a q.1 = f i q.2 → p ≠ q →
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
                    (fun s => f i (Δ s)) t (1 : ℝ))])) := by
  -- Invoke the delivered DS099 theorem exactly once, keeping its actual data.
  obtain ⟨a, ha, htrans, hfinParam, hfinPoint, harcs⟩ :=
    Poincare4D.ActualAmbientRegularWhitneyBoundaryArcs.exists_actual_ambient_regular_parallel_whitney_boundary_arcs
      (r := r) (ε := ε) O T f hf hEmb hr Cf hε
  refine ⟨a, ha, htrans, hfinParam, hfinPoint, ?_⟩
  intro i p q hp hq hpq
  -- Preserve the exact DS099 source curves and every preceding conclusion.
  obtain ⟨Γ, Δ, hΓ0, hΓ1, hΔ0, hΔ1, hΓinj, hΔinj, hΓcoeff, hΔcoeff,
    hΓderiv, hΔderiv, hcross, hΓamb, hΔamb, hΓambreg, hΔambreg⟩ :=
      harcs i p q hp hq hpq
  -- The canonical `CellBoundary 3` factor turns the actual coefficient-map
  -- smoothness into source-manifold smoothness for the chain rule.
  have hΓsm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ Γ := by
    have hcoeff : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E3) ∞
        (fun t => (Γ t : E3)) := hΓcoeff.contMDiff
    have hfactor : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞
        (fun t => (⟨(Γ t : E3), (Γ t).property⟩ : CellBoundary 3)) :=
      cellBoundary3_factor_smooth (fun t => (Γ t : E3)) hcoeff
        (fun t => (Γ t).property)
    simpa using hfactor
  have hΔsm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ Δ := by
    have hcoeff : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E3) ∞
        (fun t => (Δ t : E3)) := hΔcoeff.contMDiff
    have hfactor : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞
        (fun t => (⟨(Δ t : E3), (Δ t).property⟩ : CellBoundary 3)) :=
      cellBoundary3_factor_smooth (fun t => (Δ t : E3)) hcoeff
        (fun t => (Δ t).property)
    simpa using hfactor
  refine ⟨Γ, Δ, hΓ0, hΓ1, hΔ0, hΔ1, hΓinj, hΔinj, hΓcoeff, hΔcoeff,
    hΓderiv, hΔderiv, hcross, hΓamb, hΔamb, hΓambreg, hΔambreg, ?_⟩
  -- Actual independence at the two ends of these SAME arcs.
  intro t ht
  rcases ht with h0 | h1
  · subst t
    have hmeet : normalSlice O T a (Γ 0) = f i (Δ 0) := by
      calc normalSlice O T a (Γ 0) = normalSlice O T a p.1 := by rw [hΓ0]
        _ = f i p.2 := hp
        _ = f i (Δ 0) := by rw [hΔ0]
    exact ⟨hmeet, transverse_curve_velocities_independent
      (normalSlice O T a) (f i) (normalSlice_smooth O T a) (hf i)
      Γ Δ hΓsm hΔsm 0 hmeet (htrans i (Γ 0) (Δ 0) hmeet)
      (hΓambreg 0) (hΔambreg 0)⟩
  · subst t
    have hmeet : normalSlice O T a (Γ 1) = f i (Δ 1) := by
      calc normalSlice O T a (Γ 1) = normalSlice O T a q.1 := by rw [hΓ1]
        _ = f i q.2 := hq
        _ = f i (Δ 1) := by rw [hΔ1]
    exact ⟨hmeet, transverse_curve_velocities_independent
      (normalSlice O T a) (f i) (normalSlice_smooth O T a) (hf i)
      Γ Δ hΓsm hΔsm 1 hmeet (htrans i (Γ 1) (Δ 1) hmeet)
      (hΓambreg 1) (hΔambreg 1)⟩

end Poincare4D.ActualWhitneyCorners
