import CompactBlockStageCore
import ActualProductEndpointUniverse

/-! Exact raw consumer and the original universe-polymorphic endpoint. The
endpoint remains explicitly conditional on ActualCompactBlockCharts, with
every original smooth/boundary hypothesis retained in its binder. -/
noncomputable section
set_option autoImplicit false
open Set Topology

namespace Poincare4D.CompactBlockStage
universe u

/-- Exact frozen raw Prop, with no weakened statement or extra success input. -/
theorem exactRawConsumer : compactBlockStageTarget.{u} := compactBlockStageTarget_holds

/-- Real consumer of the newly constructed E, not a fresh assumed compatible
exhaustion. This is CL-Q-CORE's literal same-W endpoint. -/
theorem actualBlockProductCore {M : Type u} [TopologicalSpace M] [T2Space M]
    (p : M) (U : TopologicalSpace.Opens ({p}ᶜ : Set M))
    (H : ActualCompactBlockCharts p U) :
    ∃ D : CompactBlockCharts
        (ProperCobordism.CappedCylinder (U : Set ({p}ᶜ : Set M)))
        (({p}ᶜ : Set M) × unitInterval),
      ∃ E : ProperExhaustionProduct.CompatibleExhaustionHomeomorphs
          (ProperCobordism.CappedCylinder (U : Set ({p}ᶜ : Set M)))
          (({p}ᶜ : Set M) × unitInterval),
        Realizes D E ∧
        Nonempty (ProperCobordism.CappedCylinder (U : Set ({p}ᶜ : Set M)) ≃ₜ
          ({p}ᶜ : Set M) × unitInterval) := by
  obtain ⟨D⟩ := H
  obtain ⟨E, hE⟩ := exactRawConsumer p U D
  exact ⟨D, E, hE,
    ProperExhaustionProduct.sameWBareProductOfExhaustionTarget_holds p U E⟩

open DifferentialGeometry.Topology ProperCobordism Poincare4D.ActualProductConsumer
open scoped ContinuousMap Manifold ContDiff

/-- The original terminal can consume this Core. All actual-W chart,
smoothness, end, physical-boundary and finrank binders are copied unchanged;
only the residual conclusion is explicitly named ActualCompactBlockCharts. -/
theorem poincare_of_actual_compact_block_charts_core
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (charts : ∀ (U : TopologicalSpace.Opens ({p}ᶜ : Set M))
      (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M)),
      letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      letI : ChartedSpace Euclidean4 U := TopologicalSpace.Opens.instChartedSpace (s := U);
      letI : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
        (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.cappedChartedSpace (E := Euclidean4) U;
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) →
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ U →
      IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞ (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      SecondCountableTopology (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      SimplyConnectedSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      SimplyConnectedAtInfinity (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      CappedEndEquivalences U →
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (CappedCylinder (U : Set ({p}ᶜ : Set M))) =
        range (bottom (U : Set ({p}ᶜ : Set M))) ∪ range (top (U : Set ({p}ᶜ : Set M)))) →
      Disjoint (range (bottom (U : Set ({p}ᶜ : Set M)))) (range (top (U : Set ({p}ᶜ : Set M)))) →
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (CappedCylinder (U : Set ({p}ᶜ : Set M))) \
        (range (bottom (U : Set ({p}ᶜ : Set M))) ∪ range (top (U : Set ({p}ᶜ : Set M)))) = ∅) →
      (Module.finrank ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1)) = 5) →
      ActualCompactBlockCharts p U) :
    Nonempty (M ≃ₜ Sphere4) := by
  apply ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product h p
  intro U c hP hU hW hcount hsc hsci hends hboundary hdisjoint hside hdim
  exact sameWBareProductCore p U
    (charts U c hP hU hW hcount hsc hsci hends hboundary hdisjoint hside hdim)

end Poincare4D.CompactBlockStage

#print axioms Poincare4D.CompactBlockStage.exactRawConsumer
#print axioms Poincare4D.CompactBlockStage.actualBlockProductCore
#print axioms Poincare4D.CompactBlockStage.poincare_of_actual_compact_block_charts_core
