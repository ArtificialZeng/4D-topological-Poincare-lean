import Submission.P4D.Port436
import Submission.P4D.UniverseActualPunctureSmoothing
import Submission.P4D.Poincare4D.Freedman.Proper.ActualBareProductConsumer
import Mathlib.Topology.Metrizable.Urysohn
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedSmoothPipelineV2_5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Reduction of the 4D topological Poincaré conjecture to the V2 Chapter 20 pipeline

Layer A supplies the smoothed puncture and its capped proper h-cobordism.
The V2 Chapter 20 bridge uses the two-scale disc embedding theorem, V2 pure same-level
Morse data with middle-level shell paths, V2 geometric handle slides, and the prepared-smooth-neck
Step 3 collar and neck construction (LEAD Decision 8).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Final

open Set Metric Topology
open Poincare4D Poincare4D.ActualProductConsumer
open Poincare4DModern.Core Poincare4DModern.Outer
open scoped ContinuousMap Manifold ContDiff

/-- The exact `problem.md` conclusion follows from the four V2 active pipeline inputs. -/
theorem poincare_4d_topological_of_active_BKKPR20_pipeline_v2
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_preparedSmoothNecks)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  -- Reduce to a type in universe zero for the Chapter 20 interfaces.
  have hS4_ne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    ⟨⟨EuclideanSpace.single (0 : Fin 5) (1 : ℝ), by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp⟩⟩
  let _ : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  obtain ⟨Y, tY, ⟨eMY⟩⟩ := DS065TopologicalUniverseReduction.exists_type0_homeomorph M
  let _ : TopologicalSpace Y := tY
  let _ : T2Space Y := eMY.t2Space
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y := eMY.chartedSpace
  have hY : Y ≃ₕ Sphere4 := eMY.symm.toHomotopyEquiv.trans h
  let _ : CompactSpace Y := compactSpace_of_homotopyEquiv_sphere4 hY
  let _ : SecondCountableTopology Y := secondCountableTopology_of_homotopyEquiv_sphere4 hY
  let q : Y := hY.invFun hS4_ne.some
  -- Take the capped cobordism and smoothing on the puncture.
  obtain ⟨U, _, ⟨eU⟩, _, _, _, hends, _⟩ := exists_actual_W_package hY q
  obtain ⟨cP, hcP⟩ := LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing hY q
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) ({q}ᶜ : Set Y) := cP
  let _ : IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ ({q}ᶜ : Set Y) := hcP
  -- Equip the puncture with a compatible metric.
  have hP_lc : LocallyCompactSpace ({q}ᶜ : Set Y) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) ({q}ᶜ : Set Y)
  have hP_met : TopologicalSpace.MetrizableSpace ({q}ᶜ : Set Y) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable ({q}ᶜ : Set Y)
  let mP : MetricSpace ({q}ᶜ : Set Y) :=
    TopologicalSpace.metrizableSpaceMetric ({q}ᶜ : Set Y)
  let _ : ContractibleSpace ({q}ᶜ : Set Y) :=
    contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 hY q
  -- Use the same bottom retraction in D and in the proper homotopy L₀.
  obtain ⟨⟨r₀, L₀, R₀, _, _, hL₀_proper, hR₀_proper⟩,
    ⟨r₁, _, R₁, _, _, _, hR₁_proper⟩⟩ := hends
  let D : CappedProperEndData (U : Set ({q}ᶜ : Set Y)) :=
    ⟨r₀, R₀, hR₀_proper, r₁, R₁, hR₁_proper⟩
  obtain ⟨eProd⟩ := @cappedCylinder_product_of_active_BKKPR20_preparedSmoothNecks_pipeline_v2_5d
    ({q}ᶜ : Set Y) mP inferInstance hP_lc cP hcP (U : Set ({q}ᶜ : Set Y)) inferInstance
    hDET hStep1B hStep2 hStep3 U.isOpen D eU L₀ hL₀_proper
  -- Identify the ends and recognize the one-point compactification.
  let _ : ConnectedSpace ({q}ᶜ : Set Y) := inferInstance
  let _ : ConnectedSpace U := eU.connectedSpace_iff.mpr inferInstance
  obtain ⟨em, _, ht⟩ := endRespectingProduct_of_unmarked U eProd
  let eP : ({q}ᶜ : Set Y) ≃ₜ Euclidean4 := (capToBaseOfProduct U em ht).symm.trans eU
  obtain ⟨eYS4⟩ := nonempty_homeomorph_sphere_of_euclidean_puncture q eP
  exact ⟨eMY.trans eYS4⟩

end Poincare4DModern.Final

#print axioms Poincare4DModern.Final.poincare_4d_topological_of_active_BKKPR20_pipeline_v2
