import HGOldFrontier

/-! Residual identity patch and identification of the core target. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

lemma hg_coreDom_iff_modelCore (p : Placement) (k : ℕ) (x : Disk k) :
    x ∈ coreDom p k ↔ (x, (0 : Disk (5-k))) ∈ modelCore p k := by
  cases p <;> simp [coreDom, modelCore, modelDomain, mem_closedBall, dist_zero_right, fc, and_comm]

lemma hg_modelCore_subset_region (p : Placement) (k : ℕ) :
    modelCore p k ⊆ modelRegion p k := by
  rintro ⟨x, z⟩ ⟨hd, hz, hn⟩
  change z = 0 at hz
  subst z
  exact ⟨hd, hn.trans (by norm_num), by simp⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

lemma hg_X_isClosed (N : NeatFrontier U X) : IsClosed X := by
  rw [N.eq]
  exact isClosed_le continuous_const N.smooth.continuous

lemma hg_additions_in_open (M : HandleModel X N S O) :
    M.tail \ X ⊆ ⋃ i, M.chart i '' modelOpen (S i).placement (S i).k := by
  rintro y ⟨hy, hx⟩
  rcases hy with h | h
  · exact False.elim (hx h.1)
  · rcases mem_iUnion.mp h with ⟨i, w, hw, rfl⟩
    have hm : mu0 w < 0 := lt_of_not_ge (fun hn => hx ((M.normal i w hw.1).mpr hn))
    have hs : ‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2 < 1000 := by
      by_contra hn
      have hb := hg_beta_eq_zero (le_of_not_gt hn)
      have hp := hw.2
      change 0 ≤ mu1 w at hp
      rw [mu1, hb, mul_zero, add_zero] at hp
      linarith
    have h1 : ‖w.1‖ < 40 := by nlinarith [norm_nonneg w.1, sq_nonneg ‖w.2‖]
    have h2 : ‖w.2‖ < 40 := by nlinarith [norm_nonneg w.2, sq_nonneg ‖w.1‖]
    exact mem_iUnion.mpr ⟨i, w, ⟨hw.1.1, h1, h2⟩, rfl⟩

lemma hg_residual_subset_frontier (M : HandleModel X N S O) :
    (trace .attach X M.tail \ ⋃ i, M.chart i '' modelOpen (S i).placement (S i).k) ⊆
      frontier X := by
  rintro y ⟨hy, ho⟩
  have hx : y ∈ X := by
    by_contra hn
    exact ho (hg_additions_in_open M ⟨hy.1, hn⟩)
  exact ⟨subset_closure hx, hy.2⟩

lemma hg_core_image (M : HandleModel X N S O) (i : Fin j) :
    M.chart i '' modelCore (S i).placement (S i).k = (S i).disk := by
  ext y
  constructor
  · rintro ⟨⟨x, z⟩, hw, rfl⟩
    have hz := hw.2.1
    change z = 0 at hz
    subst z
    have hx := (hg_coreDom_iff_modelCore _ _ x).mpr hw
    exact ⟨x, hx, (M.core i x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, 0), (hg_coreDom_iff_modelCore _ _ x).mp hx, M.core i x hx⟩

lemma hg_old_frontier_trace_iff (M : HandleModel X N S O) (i : Fin j)
    (w : modelTrace (S i).placement (S i).k) :
    M.chart i w ∈ frontier X ↔ mu0 (w : MS (S i).k) = 0 := by
  constructor
  · intro h
    have hx : M.chart i w ∈ X := (hg_X_isClosed N).closure_subset h.1
    have hn := (M.normal i w w.property.1).mp hx
    exact le_antisymm w.property.2.2 hn
  · intro hz
    exact ⟨subset_closure ((M.normal i w w.property.1).mpr (by linarith)),
      hg_old_zero_not_interior M i w.property.1 hz⟩

lemma hg_core_target_subset_trace (hm : modelRetractTarget) (M : HandleModel X N S O) :
    (frontier X ∪ ⋃ i, (S i).disk) ⊆ trace .attach X M.tail := by
  intro y hy
  rcases hy with hf | hd
  · have hx : y ∈ X := (hg_X_isClosed N).closure_subset hf.1
    exact ⟨hg_tail_nested M hx, hf.2⟩
  · rcases mem_iUnion.mp hd with ⟨i, hi⟩
    rw [← hg_core_image M i] at hi
    rcases hi with ⟨w, hw, rfl⟩
    have hsub := (hm (S i).placement (S i).k (S i).one_le (S i).le_two).1.1
    exact hg_chart_trace_subset M i ⟨w, hsub (Or.inr hw), rfl⟩

lemma hg_core_target_chart_iff (M : HandleModel X N S O) (i : Fin j)
    (w : modelTrace (S i).placement (S i).k) :
    M.chart i w ∈ frontier X ∪ ⋃ i', (S i').disk ↔
      (w : MS (S i).k) ∈
        (modelTrace (S i).placement (S i).k ∩ {w | mu0 w = 0}) ∪ modelCore (S i).placement (S i).k := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl ⟨w.property, (hg_old_frontier_trace_iff M i w).mp h⟩
    · rcases mem_iUnion.mp h with ⟨i', hi⟩
      rw [← hg_core_image M i'] at hi
      rcases hi with ⟨w', hw', heq⟩
      have hi : i' = i := by
        by_contra hne
        exact Set.disjoint_left.mp (M.disjoint hne)
          ⟨w', hg_modelCore_subset_region _ _ hw', rfl⟩ ⟨w, w.property.1, heq.symm⟩
      subst i'
      have he : w' = w := M.injOn i (hg_modelCore_subset_region _ _ hw') w.property.1 heq
      exact Or.inr (he ▸ hw')
  · intro h
    rcases h with h | h
    · exact Or.inl ((hg_old_frontier_trace_iff M i w).mpr h.2)
    · exact Or.inr (mem_iUnion.mpr ⟨i, by rw [← hg_core_image M i]; exact ⟨w, h, rfl⟩⟩)

end Poincare4D.H1.Handle
