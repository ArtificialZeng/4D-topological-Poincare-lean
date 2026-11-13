import HGNewFrontier

/-! Gluing the cocore model retraction onto the actual trace. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

variable (hm : modelRetractTarget) (M : HandleModel X N S O) (hc : IsClosed M.tail)
    (C : ∀ i, CocoreR2 M.tail (trace .attach X M.tail) O (S i).placement (S i).k)
    (hC : ∀ i, (C i).set = M.chart i '' modelCocore (S i).placement (S i).k)

include hm hc hC in
lemma hg_cocore_target_subset_trace :
    (frontier M.tail ∪ ⋃ i, (C i).set) ⊆ trace .attach X M.tail := by
  intro y hy
  rcases hy with hf | hd
  · exact ⟨hc.closure_subset hf.1, fun hi => hf.2 (interior_mono (hg_tail_nested M) hi)⟩
  · rcases mem_iUnion.mp hd with ⟨i, hi⟩
    rw [hC i] at hi
    rcases hi with ⟨w, hw, rfl⟩
    have hsub := (hm (S i).placement (S i).k (S i).one_le (S i).le_two).2.1
    exact hg_chart_trace_subset M i ⟨w, hsub (Or.inr hw), rfl⟩

include hm hc hC in
lemma hg_cocore_target_chart_iff (i : Fin j) (w : modelTrace (S i).placement (S i).k) :
    M.chart i w ∈ frontier M.tail ∪ ⋃ i', (C i').set ↔
      (w : MS (S i).k) ∈ (modelTrace (S i).placement (S i).k ∩ {w | mu1 w = 0}) ∪
        modelCocore (S i).placement (S i).k := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl ⟨w.property, (hg_new_frontier_trace_iff M hc i w).mp h⟩
    · rcases mem_iUnion.mp h with ⟨i', hi⟩
      rw [hC i'] at hi
      rcases hi with ⟨w', hw', heq⟩
      have hwR := ((hm (S i').placement (S i').k (S i').one_le (S i').le_two).2.1 (Or.inr hw')).1
      have hi : i' = i := by
        by_contra hne
        exact Set.disjoint_left.mp (M.disjoint hne) ⟨w', hwR, rfl⟩ ⟨w, w.property.1, heq.symm⟩
      subst i'
      have he : w' = w := M.injOn i hwR w.property.1 heq
      exact Or.inr (he ▸ hw')
  · intro h
    rcases h with h | h
    · exact Or.inl ((hg_new_frontier_trace_iff M hc i w).mpr h.2)
    · exact Or.inr (mem_iUnion.mpr ⟨i, by rw [hC i]; exact ⟨w, h, rfl⟩⟩)

def hg_cocore_chart_local (i : Fin j) :
    HGLocalRetraction (trace .attach X M.tail) (frontier M.tail ∪ ⋃ i, (C i).set)
      (hg_patches M (some i)) := by
  apply Classical.choice
  obtain ⟨_, H, hi, hs, he, hf, hface⟩ :=
    (hm (S i).placement (S i).k (S i).one_le (S i).le_two).2
  obtain ⟨K, hK⟩ := hg_transport_homotopy M i H hs
  let e := hg_traceHomeomorph M i
  let pull (x : hg_patches M (some i)) := e.symm ⟨x.val.val, x.property⟩
  have hchart (x : hg_patches M (some i)) : M.chart i (pull x) = x.val.val := by
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x.val.val, x.property⟩)
  let L : C(unitInterval × hg_patches M (some i), W U) :=
    ⟨fun tx => K (tx.1, ⟨tx.2.val.val, tx.2.property⟩),
      K.continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _))⟩
  have hL t (x : hg_patches M (some i)) : L (t, x) = M.chart i (H (t, pull x)) := by
    have h := hK t (pull x)
    change K (t, e (e.symm ⟨x.val.val, x.property⟩)) = _ at h
    rw [e.apply_symm_apply] at h
    exact h
  refine ⟨⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    rw [hL, hi]
    exact hchart x
  · intro t x
    rw [hL]
    exact hg_chart_trace_subset M i ⟨H (t, pull x), hs t (pull x), rfl⟩
  · intro x
    rw [hL]
    exact (hg_cocore_target_chart_iff hm M hc C hC i ⟨H (1, pull x), hs 1 (pull x)⟩).mpr (he (pull x))
  · intro t x hx
    have hp := (hg_cocore_target_chart_iff hm M hc C hC i (pull x)).mp (by rwa [hchart])
    rw [hL, hf t (pull x) hp]
    exact hchart x
  · intro t x hx
    rw [hL]
    apply hg_chart_side_preserved M i (pull x).property.1 (hs t (pull x)).1 (hface t (pull x)) (s := .bottom)
    exact (hchart x).symm ▸ hx
  · intro t x hx
    rw [hL]
    apply hg_chart_side_preserved M i (pull x).property.1 (hs t (pull x)).1 (hface t (pull x)) (s := .top)
    exact (hchart x).symm ▸ hx

def hg_cocore_residual_local :
    HGLocalRetraction (trace .attach X M.tail) (frontier M.tail ∪ ⋃ i, (C i).set)
      (hg_patches M none) where
  homotopy := ⟨fun tx => tx.2.val.val, continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_snd)⟩
  initial := fun _ => rfl
  stays := fun _ x => x.val.property
  ends := fun x => Or.inl (hg_residual_subset_new_frontier M x.property)
  fixes := fun _ _ _ => rfl
  bottom := fun _ _ h => h
  top := fun _ _ h => h

def hg_cocore_locals :
    ∀ a, HGLocalRetraction (trace .attach X M.tail) (frontier M.tail ∪ ⋃ i, (C i).set) (hg_patches M a)
  | none => hg_cocore_residual_local M C
  | some i => hg_cocore_chart_local hm M hc C hC i

lemma hg_cocore_patches_overlap_fixed {a b : Option (Fin j)} (hab : a ≠ b)
    (x : trace .attach X M.tail) (ha : x ∈ hg_patches M a) (hb : x ∈ hg_patches M b) :
    x.val ∈ frontier M.tail ∪ ⋃ i, (C i).set := by
  cases a with
  | none => exact Or.inl (hg_residual_subset_new_frontier M ha)
  | some i =>
    cases b with
    | none => exact Or.inl (hg_residual_subset_new_frontier M hb)
    | some i' =>
      have hii : i ≠ i' := fun h => hab (congrArg some h)
      rcases ha with ⟨w, hw, heq⟩
      rcases hb with ⟨w', hw', heq'⟩
      exact False.elim (Set.disjoint_left.mp (M.disjoint hii)
        ⟨w, hw.1, heq⟩ ⟨w', hw'.1, heq'⟩)

/- The second exact HandleResultR2 retraction field, for the constructed cocores. -/
include hm hc hC in
theorem hg_retract_cocore :
    StratRetract U (trace .attach X M.tail) (frontier M.tail ∪ ⋃ i, (C i).set) := by
  apply hg_stratRetract_of_closed_patches (hg_cocore_target_subset_trace hm M hc C hC)
    (hg_patches M) (hg_patches_closed M hc) (hg_patches_cover M) (hg_cocore_locals hm M hc C hC)
  intro a b t x ha hb
  by_cases hab : a = b
  · subst b
    rfl
  · have hx := hg_cocore_patches_overlap_fixed M C hab x ha hb
    exact ((hg_cocore_locals hm M hc C hC a).fixes t ⟨x, ha⟩ hx).trans
      (((hg_cocore_locals hm M hc C hC b).fixes t ⟨x, hb⟩ hx).symm)

end Poincare4D.H1.Handle
