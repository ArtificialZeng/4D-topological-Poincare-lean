import HGGeometry

/-! New-frontier identification using radial motion in z. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

lemma hg_beta_antitone : Antitone beta := by
  intro a b hab
  exact Real.smoothTransition.monotone (by linarith)

lemma hg_fc_smul {k : ℕ} (r : ℝ) (z : Disk k) : fc (r • z) = r * fc z := by
  unfold fc
  split_ifs <;> simp

lemma hg_mu1_zero_z_ne {k : ℕ} {w : MS k} (hw : mu1 w = 0) : w.2 ≠ 0 := by
  intro hz
  by_cases hx : ‖w.1‖ ≤ 1
  · have hp := hg_mu1_core_positive w.1 hx
    have he : w = (w.1, (0 : Disk (5-k))) := by ext <;> simp [hz]
    rw [← he, hw] at hp
    linarith
  · have hn : 1 < ‖w.1‖ := lt_of_not_ge hx
    have hle := hg_mu0_le_mu1 w
    simp only [mu0, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, hw] at hle
    nlinarith

lemma hg_mu1_radial_z_lt {k : ℕ} (w : MS k) (hz : w.2 ≠ 0) {r : ℝ}
    (hr : 1 < r) : mu1 (w.1, r • w.2) < mu1 w := by
  have hpos : 0 < r := by linarith
  have hnorm : 0 < ‖w.2‖ := norm_pos_iff.mpr hz
  have hn : ‖r • w.2‖ = r * ‖w.2‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  have hlt : ‖w.2‖ < ‖r • w.2‖ := by rw [hn]; nlinarith
  have hsq : ‖w.2‖ ^ 2 < ‖r • w.2‖ ^ 2 := by nlinarith [norm_nonneg (r • w.2)]
  have hb := hg_beta_antitone (show ‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2 ≤
      ‖w.1‖ ^ 2 + 2 * ‖r • w.2‖ ^ 2 by linarith)
  dsimp [mu1, mu0]
  linarith

lemma hg_radial_modelOpen_eventually {p : Placement} {k : ℕ} {w : MS k}
    (hw : w ∈ modelOpen p k) :
    ∀ᶠ r : ℝ in 𝓝 1, (w.1, r • w.2) ∈ modelOpen p k := by
  have hn : {r : ℝ | ‖r • w.2‖ < 40} ∈ 𝓝 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hw.2.2)
  have hp : {r : ℝ | 0 < r} ∈ 𝓝 1 := isOpen_Ioi.mem_nhds (by norm_num)
  filter_upwards [hn, hp] with r hr hpos
  refine ⟨?_, hw.2.1, hr⟩
  cases p with
  | interior => trivial
  | half s =>
    change 0 ≤ fc (r • w.2)
    rw [hg_fc_smul]
    exact mul_nonneg hpos.le hw.1
  | mixed s => exact hw.1

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

lemma hg_chart_radial_tendsto (M : HandleModel X N S O) (i : Fin j)
    {w : MS (S i).k} (hw : w ∈ modelOpen (S i).placement (S i).k) :
    Tendsto (fun r : ℝ => M.chart i (w.1, r • w.2)) (𝓝 1) (𝓝 (M.chart i w)) := by
  have hg : Tendsto (fun r : ℝ => (w.1, r • w.2)) (𝓝 1) (𝓝 w) := by
    simpa using (show Continuous (fun r : ℝ => (w.1, r • w.2)) by fun_prop).tendsto 1
  have hR : ∀ᶠ r : ℝ in 𝓝 1, (w.1, r • w.2) ∈ modelRegion (S i).placement (S i).k :=
    (hg_radial_modelOpen_eventually hw).mono (fun _ hr => hg_modelOpen_subset_region _ _ hr)
  have ht : Tendsto (fun r : ℝ => (w.1, r • w.2)) (𝓝 1)
      (𝓝[modelRegion (S i).placement (S i).k] w) := tendsto_nhdsWithin_iff.mpr ⟨hg, hR⟩
  have hf : Tendsto (M.chart i) (𝓝[modelRegion (S i).placement (S i).k] w)
      (𝓝 (M.chart i w)) := (M.smooth i).continuousOn w (hg_modelOpen_subset_region _ _ hw)
  exact hf.comp ht

lemma hg_mu1_zero_not_interior (M : HandleModel X N S O) (i : Fin j)
    {w : MS (S i).k} (hw : w ∈ modelOpen (S i).placement (S i).k)
    (hz : mu1 w = 0) : M.chart i w ∉ interior M.tail := by
  intro hint
  have he := (hg_chart_radial_tendsto M i hw).eventually (isOpen_interior.mem_nhds hint)
  obtain ⟨l, u, hlu, hsub⟩ := (he.and (hg_radial_modelOpen_eventually hw)).exists_Ioo_subset
  let r : ℝ := (1 + u) / 2
  have hr : 1 < r := by dsimp [r]; linarith [hlu.2]
  have hrI : r ∈ Ioo l u := by constructor <;> dsimp [r] <;> linarith [hlu.1, hlu.2]
  have hdata := hsub hrI
  have hm := (hg_tail_chart_iff M i (w.1, r • w.2)
    (hg_modelOpen_subset_region _ _ hdata.2)).mp (interior_subset hdata.1)
  have hlt := hg_mu1_radial_z_lt w (hg_mu1_zero_z_ne hz) hr
  linarith

lemma hg_frontier_chart_iff (M : HandleModel X N S O) (hc : IsClosed M.tail) (i : Fin j)
    {w : MS (S i).k} (hw : w ∈ modelOpen (S i).placement (S i).k) :
    M.chart i w ∈ frontier M.tail ↔ mu1 w = 0 := by
  change M.chart i w ∈ closure M.tail \ interior M.tail ↔ _
  rw [hc.closure_eq]
  constructor
  · intro h
    have hm := (hg_tail_chart_iff M i w (hg_modelOpen_subset_region _ _ hw)).mp h.1
    exact le_antisymm (le_of_not_gt (fun hp => h.2 (hg_positive_interior M i w hw hp))) hm
  · intro hz
    exact ⟨(hg_tail_chart_iff M i w (hg_modelOpen_subset_region _ _ hw)).mpr (by linarith),
      hg_mu1_zero_not_interior M i hw hz⟩

end Poincare4D.H1.Handle
