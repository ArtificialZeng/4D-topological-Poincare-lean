import HGStrata

/-! Gluing the core model retraction onto the actual trace. -/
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

def hg_patches (M : HandleModel X N S O) : Option (Fin j) → Set (trace .attach X M.tail)
  | none => Subtype.val ⁻¹' (trace .attach X M.tail \
      ⋃ i, M.chart i '' modelOpen (S i).placement (S i).k)
  | some i => Subtype.val ⁻¹' (M.chart i '' modelTrace (S i).placement (S i).k)

lemma hg_patches_closed (M : HandleModel X N S O) (hc : IsClosed M.tail)
    (a : Option (Fin j)) : IsClosed (hg_patches M a) := by
  cases a with
  | none => exact (hg_residual_isClosed M hc).preimage continuous_subtype_val
  | some i => exact (hg_chart_trace_isClosed M i).preimage continuous_subtype_val

lemma hg_patches_cover (M : HandleModel X N S O) : ⋃ a, hg_patches M a = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have hx : x.val ∈ (trace .attach X M.tail \
      ⋃ i, M.chart i '' modelOpen (S i).placement (S i).k) ∪
      ⋃ i, M.chart i '' modelTrace (S i).placement (S i).k := hg_trace_cover M ▸ x.property
  rcases hx with h | h
  · exact ⟨none, h⟩
  · rcases mem_iUnion.mp h with ⟨i, hi⟩
    exact ⟨some i, hi⟩

def hg_core_chart_local (hm : modelRetractTarget) (M : HandleModel X N S O) (i : Fin j) :
    HGLocalRetraction (trace .attach X M.tail) (frontier X ∪ ⋃ i, (S i).disk)
      (hg_patches M (some i)) := by
  apply Classical.choice
  obtain ⟨_, H, hi, hs, he, hf, hface⟩ :=
    (hm (S i).placement (S i).k (S i).one_le (S i).le_two).1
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
    exact (hg_core_target_chart_iff M i ⟨H (1, pull x), hs 1 (pull x)⟩).mpr (he (pull x))
  · intro t x hx
    have hp := (hg_core_target_chart_iff M i (pull x)).mp (by rwa [hchart])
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

def hg_core_residual_local (M : HandleModel X N S O) :
    HGLocalRetraction (trace .attach X M.tail) (frontier X ∪ ⋃ i, (S i).disk)
      (hg_patches M none) where
  homotopy := ⟨fun tx => tx.2.val.val, continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_snd)⟩
  initial := fun _ => rfl
  stays := fun _ x => x.val.property
  ends := fun x => Or.inl (hg_residual_subset_frontier M x.property)
  fixes := fun _ _ _ => rfl
  bottom := fun _ _ h => h
  top := fun _ _ h => h

def hg_core_locals (hm : modelRetractTarget) (M : HandleModel X N S O) :
    ∀ a, HGLocalRetraction (trace .attach X M.tail) (frontier X ∪ ⋃ i, (S i).disk) (hg_patches M a)
  | none => hg_core_residual_local M
  | some i => hg_core_chart_local hm M i

lemma hg_patches_overlap_fixed (M : HandleModel X N S O)
    {a b : Option (Fin j)} (hab : a ≠ b) (x : trace .attach X M.tail)
    (ha : x ∈ hg_patches M a) (hb : x ∈ hg_patches M b) :
    x.val ∈ frontier X ∪ ⋃ i, (S i).disk := by
  cases a with
  | none => exact Or.inl (hg_residual_subset_frontier M ha)
  | some i =>
    cases b with
    | none => exact Or.inl (hg_residual_subset_frontier M hb)
    | some i' =>
      have hii : i ≠ i' := fun h => hab (congrArg some h)
      rcases ha with ⟨w, hw, heq⟩
      rcases hb with ⟨w', hw', heq'⟩
      exact False.elim (Set.disjoint_left.mp (M.disjoint hii)
        ⟨w, hw.1, heq⟩ ⟨w', hw'.1, heq'⟩)

/-- The first of the two exact HandleResultR2 retraction fields. -/
theorem hg_retract_core (hm : modelRetractTarget) (M : HandleModel X N S O)
    (hc : IsClosed M.tail) :
    StratRetract U (trace .attach X M.tail) (frontier X ∪ ⋃ i, (S i).disk) := by
  apply hg_stratRetract_of_closed_patches (hg_core_target_subset_trace hm M)
    (hg_patches M) (hg_patches_closed M hc) (hg_patches_cover M) (hg_core_locals hm M)
  intro a b t x ha hb
  by_cases hab : a = b
  · subst b
    rfl
  · have hx := hg_patches_overlap_fixed M hab x ha hb
    exact ((hg_core_locals hm M a).fixes t ⟨x, ha⟩ hx).trans
      (((hg_core_locals hm M b).fixes t ⟨x, hb⟩ hx).symm)

end Poincare4D.H1.Handle
