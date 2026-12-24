import Submission.P4D.Port436
import Submission.P4D.ActualPunctureSmoothing
import Submission.P4D.TopologicalUniverseReduction
import Submission.P4D.SmoothAtlasTransport

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Universe-polymorphic original puncture smoothing, using a Type0
homeomorphic representative and returning to the original topology. -/
noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D
open scoped ContinuousMap Manifold ContDiff
universe u
namespace Poincare4D.ActualPunctureSmoothing

theorem exists_actual_puncture_smoothing
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ atlas : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := atlas
      IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := by
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  obtain ⟨Y, tY, ⟨e⟩⟩ :=
    DS065TopologicalUniverseReduction.exists_type0_homeomorph M
  let : TopologicalSpace Y := tY
  let : T2Space Y := e.t2Space
  let : ChartedSpace Euclidean4 Y := e.chartedSpace
  have hY : Y ≃ₕ Sphere4 := e.symm.toHomotopyEquiv.trans h
  obtain ⟨aY, haY⟩ :=
    LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing hY (e p)
  let : ChartedSpace Euclidean4 ({e p}ᶜ : Set Y) := aY
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({e p}ᶜ : Set Y) := haY
  let ep : ({p}ᶜ : Set M) ≃ₜ ({e p}ᶜ : Set Y) := e.subtype (by
    intro x
    change x ≠ p ↔ e x ≠ e p
    constructor
    · intro hx heq
      exact hx (e.injective heq)
    · intro hx hxp
      exact hx (congrArg e hxp))
  exact DS066SmoothAtlasTransport.exists_compatible_smooth_atlas ep

#print axioms exists_actual_puncture_smoothing
end Poincare4D.ActualPunctureSmoothing
