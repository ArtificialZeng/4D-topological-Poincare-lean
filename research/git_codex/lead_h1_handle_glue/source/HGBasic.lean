import H1HandleTargetR21
import H1HandleReduceR21
import RevHHR2Checks

/-! Partial HA2b foundations for the exact R2 model. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

lemma hg_beta_nonneg (s : ℝ) : 0 ≤ beta s := Real.smoothTransition.nonneg _

lemma hg_beta_eq_zero {s : ℝ} (hs : 1000 ≤ s) : beta s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

lemma hg_mu0_le_mu1 {k : ℕ} (w : MS k) : mu0 w ≤ mu1 w := by
  unfold mu1
  have := hg_beta_nonneg (‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2)
  linarith

lemma hg_continuous_fc (k : ℕ) : Continuous (@fc k) := by
  unfold fc
  split_ifs with h
  · exact PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) ⟨0, h⟩
  · exact continuous_const

lemma hg_isClosed_modelDomain (p : Placement) (k : ℕ) : IsClosed (modelDomain p k) := by
  cases p with
  | interior => exact isClosed_univ
  | half s => exact isClosed_le continuous_const ((hg_continuous_fc _).comp continuous_snd)
  | mixed s => exact isClosed_le continuous_const ((hg_continuous_fc _).comp continuous_fst)

lemma hg_isCompact_modelRegion (p : Placement) (k : ℕ) : IsCompact (modelRegion p k) := by
  have hb : IsCompact (closedBall (0 : Disk k) 40 ×ˢ closedBall (0 : Disk (5-k)) 40) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hr : modelRegion p k = modelDomain p k ∩
      (closedBall (0 : Disk k) 40 ×ˢ closedBall (0 : Disk (5-k)) 40) := by
    ext w
    simp [modelRegion, mem_closedBall, dist_zero_right]
  rw [hr, inter_comm]
  exact hb.inter_right (hg_isClosed_modelDomain p k)

lemma hg_thin_edge {p : Placement} {k : ℕ} {w : MS k}
    (hw : w ∈ modelTrace p k) (he : w ∉ modelOpen p k) :
    mu0 w = 0 ∧ mu1 w = 0 := by
  have hr := hw.1
  have hdom := hr.1
  have hbox := hr.2
  have hn : ¬ (‖w.1‖ < 40 ∧ ‖w.2‖ < 40) := by
    intro h
    exact he ⟨hdom, h⟩
  have hs : 1000 ≤ ‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2 := by
    rcases not_and_or.mp hn with h | h
    · have : 40 ≤ ‖w.1‖ := le_of_not_gt h
      nlinarith [sq_nonneg ‖w.2‖]
    · have : 40 ≤ ‖w.2‖ := le_of_not_gt h
      nlinarith [sq_nonneg ‖w.1‖]
  have hm : mu1 w = mu0 w := by simp [mu1, hg_beta_eq_zero hs]
  constructor <;> linarith [hw.2.1, hw.2.2]

lemma hg_modelRetract_fixes_thin_edge {p : Placement} {k : ℕ}
    {A : Set (MS k)} (hA : {w ∈ modelTrace p k | mu0 w = 0} ⊆ A)
    (H : C(unitInterval × modelTrace p k, MS k))
    (hfix : ∀ t (x : modelTrace p k), (x : MS k) ∈ A → H (t, x) = x)
    (t : unitInterval) (w : modelTrace p k) (he : (w : MS k) ∉ modelOpen p k) :
    H (t, w) = w :=
  hfix t w (hA ⟨w.property, (hg_thin_edge w.property he).1⟩)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

lemma hg_tail_outside (M : HandleModel X N S O) : M.tail \ O = X \ O := by
  ext y
  constructor
  · rintro ⟨hy, hO⟩
    rcases hy with hy | hy
    · exact ⟨hy.1, hO⟩
    · rcases mem_iUnion.mp hy with ⟨i, w, hw, rfl⟩
      exact False.elim (hO (M.in_support i ⟨w, hw.1, rfl⟩))
  · rintro ⟨hX, hO⟩
    refine ⟨Or.inl ⟨hX, ?_⟩, hO⟩
    intro h
    rcases mem_iUnion.mp h with ⟨i, w, hw, rfl⟩
    exact hO (M.in_support i ⟨w, hw, rfl⟩)

lemma hg_tail_nested (M : HandleModel X N S O) : X ⊆ M.tail := by
  intro y hy
  by_cases hc : y ∈ ⋃ i, M.chart i '' modelRegion (S i).placement (S i).k
  · rcases mem_iUnion.mp hc with ⟨i, w, hw, rfl⟩
    refine Or.inr (mem_iUnion.mpr ⟨i, w, ⟨hw, ?_⟩, rfl⟩)
    exact ((M.normal i w hw).mp hy).trans (hg_mu0_le_mu1 w)
  · exact Or.inl ⟨hy, hc⟩

lemma hg_chart_closedEmbedding (M : HandleModel X N S O) (i : Fin j) :
    IsClosedEmbedding (fun w : modelRegion (S i).placement (S i).k => M.chart i w) := by
  letI : CompactSpace (modelRegion (S i).placement (S i).k) :=
    isCompact_iff_compactSpace.mp (hg_isCompact_modelRegion _ _)
  apply Continuous.isClosedEmbedding
  · exact (M.smooth i).continuousOn.domRestrict
  · intro x y h
    exact Subtype.ext (M.injOn i x.property y.property h)

lemma hg_chart_trace_isClosed (M : HandleModel X N S O) (i : Fin j) :
    IsClosed (M.chart i '' modelTrace (S i).placement (S i).k) := by
  have h0 : Continuous (@mu0 (S i).k) := by unfold mu0; fun_prop
  have h1 : Continuous (@mu1 (S i).k) := by
    unfold mu1 beta
    exact h0.add (continuous_const.mul (Real.smoothTransition.continuous.comp (by fun_prop)))
  have ht : IsCompact (modelTrace (S i).placement (S i).k) :=
    (hg_isCompact_modelRegion _ _).inter_right
      ((isClosed_le continuous_const h1).inter (isClosed_le h0 continuous_const))
  exact (ht.image_of_continuousOn ((M.smooth i).continuousOn.mono inter_subset_left)).isClosed

end Poincare4D.H1.Handle
