import I5CStatements

/-!
# §10 H1 Improvement 5 (`I5C`) — Unconditional Proof of L2 (`FiniteFrontierNullHomotopyLeaf`)

Proves `finiteFrontierNullHomotopyLeaf_holds R : FiniteFrontierNullHomotopyLeaf R` directly from
`(R.control m).2.2.1` (simple connectivity at infinity built into `OriginalRealization.control`)
and compactness of the finite union of null-homotopy images.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- **PROVED UNCONDITIONALLY (L2)**: finitely many frontier loops above `level (m + 1)`
contract simultaneously inside one open band `band R m b` (`b ≥ h`). -/
theorem finiteFrontierNullHomotopyLeaf_holds (R : OriginalRealization U) :
    FiniteFrontierNullHomotopyLeaf R := by
  intro m h X hX hdeep r base loop
  have hcontract : ∀ i : Fin r,
      ∃ F : ((loop i).map continuous_subtype_val).Homotopy (Path.refl (base i).val),
        ∀ z, F z ∉ R.exhaustion m := by
    intro i
    apply (R.control m).2.2.1 (base i).val ((loop i).map continuous_subtype_val)
    intro t hmem
    rw [R.exhaustion_eq] at hmem
    have hlt : R.inputs.level (m + 1) < R.function ((loop i t).val) :=
      hdeep (hX.frontier_subset (loop i t).property)
    exact not_lt.mpr hmem hlt
  choose F hF using hcontract
  have hcomp : IsCompact (⋃ i : Fin r, range (F i)) :=
    isCompact_iUnion fun i => isCompact_range (F i).continuous
  obtain ⟨k, hk⟩ := R.exhaustion.exists_superset_of_isCompact hcomp
  refine ⟨max h (k + 1), le_max_left _ _, fun i => ⟨F i, fun z => ?_⟩⟩
  have hlo : R.inputs.level m < R.function (F i z) := by
    have hnot := hF i z
    rw [R.exhaustion_eq] at hnot
    exact lt_of_not_ge hnot
  have hhi : R.function (F i z) ≤ R.inputs.level k := by
    have hmem := hk (mem_iUnion.mpr ⟨i, ⟨z, rfl⟩⟩)
    rwa [R.exhaustion_eq] at hmem
  have hlt : k < max h (k + 1) := (Nat.lt_succ_self k).trans_le (le_max_right _ _)
  exact ⟨hlo, hhi.trans_lt (level_strictMono R hlt)⟩

end Poincare4D.H1.Handle.I5C
