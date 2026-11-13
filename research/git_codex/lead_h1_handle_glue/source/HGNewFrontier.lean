import HGCocore

/-! The residual patch belongs to both frontiers; no hidden edge hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

def hg_modelChange (p : Placement) (k : ℕ) : Set (MS k) :=
  modelRegion p k ∩ {w | ‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2 ≤ 1000}

lemma hg_modelChange_compact (p : Placement) (k : ℕ) : IsCompact (hg_modelChange p k) :=
  (hg_isCompact_modelRegion p k).inter_right (isClosed_le (by fun_prop) continuous_const)

lemma hg_modelChange_subset_open (p : Placement) (k : ℕ) : hg_modelChange p k ⊆ modelOpen p k := by
  rintro w ⟨hw, hs⟩
  change ‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2 ≤ 1000 at hs
  refine ⟨hw.1, ?_, ?_⟩
  · nlinarith [norm_nonneg w.1, sq_nonneg ‖w.2‖]
  · nlinarith [norm_nonneg w.2, sq_nonneg ‖w.1‖]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

def hg_changeSet (M : HandleModel X N S O) : Set (W U) :=
  ⋃ i, M.chart i '' hg_modelChange (S i).placement (S i).k

lemma hg_changeSet_closed (M : HandleModel X N S O) : IsClosed (hg_changeSet M) :=
  isClosed_iUnion_of_finite (fun i => ((hg_modelChange_compact _ _).image_of_continuousOn
    ((M.smooth i).continuousOn.mono inter_subset_left)).isClosed)

lemma hg_changeSet_subset_open (M : HandleModel X N S O) :
    hg_changeSet M ⊆ ⋃ i, M.chart i '' modelOpen (S i).placement (S i).k := by
  intro y hy
  rcases mem_iUnion.mp hy with ⟨i, w, hw, rfl⟩
  exact mem_iUnion.mpr ⟨i, w, hg_modelChange_subset_open _ _ hw, rfl⟩

lemma hg_difference_in_changeSet (M : HandleModel X N S O) : M.tail \ X ⊆ hg_changeSet M := by
  rintro y ⟨hy, hx⟩
  rcases hy with h | h
  · exact False.elim (hx h.1)
  · rcases mem_iUnion.mp h with ⟨i, w, hw, rfl⟩
    have hm : mu0 w < 0 := lt_of_not_ge (fun hn => hx ((M.normal i w hw.1).mpr hn))
    have hs : ‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2 ≤ 1000 := by
      by_contra hn
      have hb := hg_beta_eq_zero (le_of_lt (lt_of_not_ge hn))
      have hp : 0 ≤ mu1 w := hw.2
      rw [mu1, hb, mul_zero, add_zero] at hp
      linarith
    exact mem_iUnion.mpr ⟨i, w, ⟨hw.1, hs⟩, rfl⟩

lemma hg_residual_subset_new_frontier (M : HandleModel X N S O) :
    (trace .attach X M.tail \ ⋃ i, M.chart i '' modelOpen (S i).placement (S i).k) ⊆
      frontier M.tail := by
  rintro y ⟨hy, ho⟩
  have hn : y ∉ hg_changeSet M := fun h => ho (hg_changeSet_subset_open M h)
  refine ⟨subset_closure hy.1, ?_⟩
  intro hi
  have hsub : interior M.tail ∩ (hg_changeSet M)ᶜ ⊆ X := by
    rintro z ⟨hz, hn⟩
    by_contra hX
    exact hn (hg_difference_in_changeSet M ⟨interior_subset hz, hX⟩)
  have hint := interior_maximal hsub (isOpen_interior.inter (hg_changeSet_closed M).isOpen_compl)
  exact hy.2 (hint ⟨hi, hn⟩)

lemma hg_edge_in_residual (M : HandleModel X N S O) (i : Fin j)
    (w : modelTrace (S i).placement (S i).k)
    (he : (w : MS (S i).k) ∉ modelOpen (S i).placement (S i).k) :
    M.chart i w ∈ trace .attach X M.tail \ ⋃ i', M.chart i' '' modelOpen (S i').placement (S i').k := by
  refine ⟨hg_chart_trace_subset M i ⟨w, w.property, rfl⟩, ?_⟩
  intro h
  rcases mem_iUnion.mp h with ⟨i', w', hw', heq⟩
  have hi : i' = i := by
    by_contra hne
    exact Set.disjoint_left.mp (M.disjoint hne)
      ⟨w', hg_modelOpen_subset_region _ _ hw', rfl⟩ ⟨w, w.property.1, heq.symm⟩
  subst i'
  have hh : w' = w := M.injOn i (hg_modelOpen_subset_region _ _ hw') w.property.1 heq
  exact he (hh ▸ hw')

lemma hg_new_frontier_trace_iff (M : HandleModel X N S O) (hc : IsClosed M.tail) (i : Fin j)
    (w : modelTrace (S i).placement (S i).k) :
    M.chart i w ∈ frontier M.tail ↔ mu1 (w : MS (S i).k) = 0 := by
  by_cases ho : (w : MS (S i).k) ∈ modelOpen (S i).placement (S i).k
  · exact hg_frontier_chart_iff M hc i ho
  · exact iff_of_true (hg_residual_subset_new_frontier M (hg_edge_in_residual M i w ho))
      (hg_thin_edge w.property ho).2

end Poincare4D.H1.Handle
