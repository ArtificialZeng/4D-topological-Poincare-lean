import ActualRegularWhitneyBoundaryArcs
import RegularAmbientArcComposition
import ParallelSliceDifferentials

/-!
# Actual ambient-regular Whitney boundary arcs

This is the mandatory actual original-data consumer for DS099.  It invokes the
delivered DS098 theorem once, keeping its actual normal value, transversality,
both finiteness statements, both source curves, endpoints, injectivity, source
smoothness/regularity and endpoint-only crossing law verbatim.  It then appends
the two ambient conclusions using the bounded source-atlas composition helper:

* the actual parallel slice `normalSlice O T a` is smooth and its derivative is
  injective by the original normal differential producer;
* each original sphere map `f i` is smooth and its derivative is injective by
  the actual `ContinuousNormalFrame` carried in `Cf i`.

No arc is reselected and no reference library is rebuilt.  This is not a new
sphere-arc construction, circle smoothing, nullhomotopy, framed disk, Whitney
move, orientation/sign supplier, DET, cancellation or Poincare conclusion.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualAmbientRegularWhitneyBoundaryArcs
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.OriginalSmoothSphereTubes
open Poincare4D.TransverseSphereIntersections

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- The actual selected parallel slice and the original second spheres, with
DS098's source conclusions preserved and ambient `C^∞` smoothness plus
everywhere nonzero ambient tangent velocity appended for both parameter
pieces. -/
theorem exists_actual_ambient_regular_parallel_whitney_boundary_arcs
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
            (fun s => f i (Δ s)) t (1 : ℝ) ≠ 0)) := by
  -- The delivered DS098 theorem, invoked once on the unchanged telescope.
  obtain ⟨a, ha, htrans, hfinParam, hfinPoint, harcs⟩ :=
    Poincare4D.ActualRegularWhitneyBoundaryArcs.exists_actual_regular_parallel_whitney_boundary_arcs
      (r := r) (ε := ε) O T f hf hEmb hr Cf hε
  refine ⟨a, ha, htrans, hfinParam, hfinPoint, ?_⟩
  intro i p q hp hq hpq
  -- Preserve the actual DS098 source curves and all their conclusions.
  obtain ⟨Γ, Δ, hΓ0, hΓ1, hΔ0, hΔ1, hΓinj, hΔinj, hΓsmooth, hΔsmooth,
    hΓreg, hΔreg, hcross⟩ := harcs i p q hp hq hpq
  -- Ambient regularity of the actual parallel slice, from the original normal
  -- differential producer.
  obtain ⟨hΓamb, hΓambreg⟩ :=
    sphere_curve_comp_regular (normalSlice O T a) (normalSlice_smooth O T a)
      (normalSlice_derivative_injective O T a) Γ hΓsmooth hΓreg
  -- Ambient regularity of the original second sphere, from its actual
  -- `ContinuousNormalFrame` derivative injectivity.
  obtain ⟨hΔamb, hΔambreg⟩ :=
    sphere_curve_comp_regular (f i) (hf i)
      (fun u => (Cf i).injective_derivative u) Δ hΔsmooth hΔreg
  exact ⟨Γ, Δ, hΓ0, hΓ1, hΔ0, hΔ1, hΓinj, hΔinj, hΓsmooth, hΔsmooth,
    hΓreg, hΔreg, hcross, hΓamb, hΔamb, hΓambreg, hΔambreg⟩

end Poincare4D.ActualAmbientRegularWhitneyBoundaryArcs
