import HGFrontier

/-! The old frontier and the actual trace, including the closed chart edge. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

lemma hg_shrink_region_eventually {p : Placement} {k : ℕ} {w : MS k}
    (hw : w ∈ modelRegion p k) :
    ∀ᶠ r : ℝ in 𝓝 1, (min r 1 • w.1, w.2) ∈ modelRegion p k := by
  have hp : {r : ℝ | 0 < r} ∈ 𝓝 1 := isOpen_Ioi.mem_nhds (by norm_num)
  filter_upwards [hp] with r hr
  have hpos : 0 < min r 1 := lt_min hr (by norm_num)
  have hn : ‖min r 1 • w.1‖ ≤ ‖w.1‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)
  refine ⟨?_, hn.trans hw.2.1, hw.2.2⟩
  cases p with
  | interior => trivial
  | half s => exact hw.1
  | mixed s =>
    change 0 ≤ fc (min r 1 • w.1)
    rw [hg_fc_smul]
    exact mul_nonneg hpos.le hw.1

lemma hg_mu0_shrink_lt {k : ℕ} {w : MS k} (hw : mu0 w = 0) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) : mu0 (r • w.1, w.2) < 0 := by
  have hn : 0 < ‖w.1‖ := by
    have h := norm_nonneg w.1
    dsimp [mu0] at hw
    nlinarith [sq_nonneg ‖w.2‖]
  have hs : ‖r • w.1‖ = r * ‖w.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
  have hlt : ‖r • w.1‖ < ‖w.1‖ := by rw [hs]; nlinarith
  dsimp [mu0] at hw ⊢
  nlinarith [norm_nonneg (r • w.1)]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

lemma hg_old_zero_not_interior (M : HandleModel X N S O) (i : Fin j)
    {w : MS (S i).k} (hw : w ∈ modelRegion (S i).placement (S i).k)
    (hz : mu0 w = 0) : M.chart i w ∉ interior X := by
  have hg : Tendsto (fun r : ℝ => (min r 1 • w.1, w.2)) (𝓝 1) (𝓝 w) := by
    simpa using (show Continuous (fun r : ℝ => (min r 1 • w.1, w.2)) by fun_prop).tendsto 1
  have ht : Tendsto (fun r : ℝ => (min r 1 • w.1, w.2)) (𝓝 1)
      (𝓝[modelRegion (S i).placement (S i).k] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg, hg_shrink_region_eventually hw⟩
  have hf : Tendsto (M.chart i) (𝓝[modelRegion (S i).placement (S i).k] w)
      (𝓝 (M.chart i w)) := (M.smooth i).continuousOn w hw
  intro hint
  have he := (hf.comp ht).eventually (isOpen_interior.mem_nhds hint)
  have hp : {r : ℝ | 0 < r} ∈ 𝓝 1 := isOpen_Ioi.mem_nhds (by norm_num)
  obtain ⟨l, u, hlu, hsub⟩ := ((he.and (hg_shrink_region_eventually hw)).and hp).exists_Ioo_subset
  let r : ℝ := (l + 1) / 2
  have hr : r < 1 := by dsimp [r]; linarith [hlu.1]
  have hrI : r ∈ Ioo l u := by constructor <;> dsimp [r] <;> linarith [hlu.1, hlu.2]
  have hdata := hsub hrI
  change ((M.chart i (min r 1 • w.1, w.2) ∈ interior X ∧
    (min r 1 • w.1, w.2) ∈ modelRegion (S i).placement (S i).k) ∧ 0 < r) at hdata
  rw [min_eq_left hr.le] at hdata
  have hm := (M.normal i _ hdata.1.2).mp (interior_subset hdata.1.1)
  have hlt := hg_mu0_shrink_lt hz hdata.2 hr
  linarith

lemma hg_old_positive_interior (M : HandleModel X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k)
    (hp : 0 < mu0 w) : M.chart i w ∈ interior X := by
  have h0 : Continuous (@mu0 (S i).k) := by unfold mu0; fun_prop
  let V : Set (modelOpen (S i).placement (S i).k) := {x | 0 < mu0 x.val}
  have hV : IsOpen V := isOpen_lt continuous_const (h0.comp continuous_subtype_val)
  have ho := hg_open_chart_isOpenMap M i V hV
  have hin : (fun x : modelOpen (S i).placement (S i).k => M.chart i x) '' V ⊆ X := by
    rintro y ⟨x, hx, rfl⟩
    exact (M.normal i x (hg_modelOpen_subset_region _ _ x.property)).mpr hx.le
  exact interior_maximal hin ho ⟨⟨w, hw⟩, hp, rfl⟩

lemma hg_old_interior_chart_iff (M : HandleModel X N S O) (i : Fin j)
    {w : MS (S i).k} (hw : w ∈ modelOpen (S i).placement (S i).k) :
    M.chart i w ∈ interior X ↔ 0 < mu0 w := by
  constructor
  · intro hi
    have hm := (M.normal i w (hg_modelOpen_subset_region _ _ hw)).mp (interior_subset hi)
    by_contra hn
    have hz : mu0 w = 0 := le_antisymm (le_of_not_gt hn) hm
    exact hg_old_zero_not_interior M i (hg_modelOpen_subset_region _ _ hw) hz hi
  · exact hg_old_positive_interior M i w hw

lemma hg_trace_chart_iff (M : HandleModel X N S O) (i : Fin j)
    {w : MS (S i).k} (hw : w ∈ modelOpen (S i).placement (S i).k) :
    M.chart i w ∈ trace .attach X M.tail ↔ w ∈ modelTrace (S i).placement (S i).k := by
  change (M.chart i w ∈ M.tail ∧ M.chart i w ∉ interior X) ↔ _
  rw [hg_tail_chart_iff M i w (hg_modelOpen_subset_region _ _ hw), hg_old_interior_chart_iff M i hw]
  constructor
  · intro h
    exact ⟨hg_modelOpen_subset_region _ _ hw, h.1, le_of_not_gt h.2⟩
  · intro h
    exact ⟨h.2.1, not_lt_of_ge h.2.2⟩

lemma hg_chart_trace_subset (M : HandleModel X N S O) (i : Fin j) :
    M.chart i '' modelTrace (S i).placement (S i).k ⊆ trace .attach X M.tail := by
  rintro y ⟨w, hw, rfl⟩
  refine ⟨(hg_tail_chart_iff M i w hw.1).mpr hw.2.1, ?_⟩
  intro hi
  have hm := (M.normal i w hw.1).mp (interior_subset hi)
  exact hg_old_zero_not_interior M i hw.1 (le_antisymm hw.2.2 hm) hi

/-- The actual trace is covered by the closed residual and the chart traces. -/
lemma hg_trace_cover (M : HandleModel X N S O) :
    trace .attach X M.tail =
      (trace .attach X M.tail \ ⋃ i, M.chart i '' modelOpen (S i).placement (S i).k) ∪
        ⋃ i, M.chart i '' modelTrace (S i).placement (S i).k := by
  ext y
  constructor
  · intro hy
    by_cases ho : y ∈ ⋃ i, M.chart i '' modelOpen (S i).placement (S i).k
    · rcases mem_iUnion.mp ho with ⟨i, w, hw, rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨i, w, (hg_trace_chart_iff M i hw).mp hy, rfl⟩)
    · exact Or.inl ⟨hy, ho⟩
  · intro h
    rcases h with h | h
    · exact h.1
    · rcases mem_iUnion.mp h with ⟨i, hi⟩
      exact hg_chart_trace_subset M i hi

lemma hg_residual_isClosed (M : HandleModel X N S O) (hc : IsClosed M.tail) :
    IsClosed (trace .attach X M.tail \ ⋃ i, M.chart i '' modelOpen (S i).placement (S i).k) :=
  (hc.inter isOpen_interior.isClosed_compl).inter
    (isOpen_iUnion (fun i => M.isOpen_image i)).isClosed_compl

end Poincare4D.H1.Handle
