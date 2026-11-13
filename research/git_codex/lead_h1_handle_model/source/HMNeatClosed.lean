import HMRetract2

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.HM
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

theorem mu0_contDiff {k : ℕ} : ContDiff ℝ ∞ (mu0 (k := k)) := by
  exact (((contDiff_norm_sq ℝ).comp contDiff_fst).sub
    ((contDiff_norm_sq ℝ).comp contDiff_snd)).sub contDiff_const

theorem mu1_contDiff {k : ℕ} : ContDiff ℝ ∞ (mu1 (k := k)) := by
  have hx : ContDiff ℝ ∞ (fun w : MS k => ‖w.1‖^2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst
  have hz : ContDiff ℝ ∞ (fun w : MS k => ‖w.2‖^2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  exact mu0_contDiff.add (contDiff_const.mul (beta_contDiff.comp (hx.add (contDiff_const.mul hz))))

theorem fc_continuous {k : ℕ} : Continuous (fc (k := k)) := by
  unfold fc
  split_ifs <;> fun_prop

theorem modelDomain_isClosed (p : Placement) (k : ℕ) : IsClosed (modelDomain p k) := by
  cases p with
  | interior => exact isClosed_univ
  | half s => exact isClosed_le continuous_const (fc_continuous.comp continuous_snd)
  | mixed s => exact isClosed_le continuous_const (fc_continuous.comp continuous_fst)

theorem modelRegion_isCompact (p : Placement) (k : ℕ) : IsCompact (modelRegion p k) := by
  have hc : IsCompact {w : MS k | ‖w.1‖ ≤ 40 ∧ ‖w.2‖ ≤ 40} := by
    convert (isCompact_closedBall (0 : Disk k) 40).prod
      (isCompact_closedBall (0 : Disk (5-k)) 40) using 1
    ext w
    simp [Metric.mem_closedBall, dist_zero_right]
  exact hc.inter_left (modelDomain_isClosed p k)

theorem modelNew_isCompact (p : Placement) (k : ℕ) :
    IsCompact (modelRegion p k ∩ {w | 0 ≤ mu1 w}) :=
  (modelRegion_isCompact p k).inter_right (isClosed_le continuous_const mu1_contDiff.continuous)

theorem mu0_le_mu1 {k : ℕ} (w : MS k) : mu0 w ≤ mu1 w := by
  unfold mu1
  have := beta_nonneg (‖w.1‖^2+2*‖w.2‖^2)
  linarith

theorem beta_eq_zero {s : ℝ} (hs : 1000 ≤ s) : beta s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

theorem mu1_eq_mu0_off_support {k : ℕ} (w : MS k)
    (h : 1000 ≤ ‖w.1‖^2+2*‖w.2‖^2) : mu1 w = mu0 w := by
  simp [mu1, beta_eq_zero h]

theorem mu1_eventuallyEq_mu0_at_edge {k : ℕ} (w : MS k)
    (h : 40 ≤ ‖w.1‖ ∨ 40 ≤ ‖w.2‖) :
    mu1 =ᶠ[𝓝 w] (mu0 (k := k)) := by
  have hs : 1000 < ‖w.1‖^2+2*‖w.2‖^2 := by
    rcases h with h | h <;> nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]
  have hc : Continuous (fun v : MS k => ‖v.1‖^2+2*‖v.2‖^2) := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs)] with v hv
  exact mu1_eq_mu0_off_support v hv.le

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

theorem model_tail_contains (M : HandleModel X N S O) : X ⊆ M.tail := by
  intro w hw
  by_cases hc : w ∈ ⋃ i, M.chart i '' modelRegion (S i).placement (S i).k
  · obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hc
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨i,u,⟨hu,?_⟩,rfl⟩
    exact ((M.normal i u hu).mp hw).trans (mu0_le_mu1 u)
  · exact Or.inl ⟨hw,hc⟩

theorem model_tail_eq_union (M : HandleModel X N S O) :
    M.tail = X ∪ ⋃ i, M.chart i '' (modelRegion (S i).placement (S i).k ∩ {w | 0 ≤ mu1 w}) := by
  apply Subset.antisymm
  · rintro w (hw | hw)
    · exact Or.inl hw.1
    · exact Or.inr hw
  · rintro w (hw | hw)
    · exact model_tail_contains M hw
    · exact Or.inr hw

theorem model_tail_isClosed (M : HandleModel X N S O) : IsClosed M.tail := by
  rw [model_tail_eq_union M]
  have hX : IsClosed X := by
    rw [N.eq]
    exact isClosed_le continuous_const N.smooth.continuous
  apply hX.union
  apply isClosed_iUnion_of_finite
  intro i
  apply IsCompact.isClosed
  exact (modelNew_isCompact (S i).placement (S i).k).image_of_continuousOn
    ((M.smooth i).continuousOn.mono inter_subset_left)

theorem model_tail_outside (M : HandleModel X N S O) : M.tail \ O = X \ O := by
  apply Subset.antisymm
  · rintro w ⟨hw,ho⟩
    rw [model_tail_eq_union M] at hw
    rcases hw with hw | hw
    · exact ⟨hw,ho⟩
    · obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hw
      exact (ho (M.in_support i ⟨u,hu.1,rfl⟩)).elim
  · rintro w ⟨hw,ho⟩
    exact ⟨model_tail_contains M hw,ho⟩

end Poincare4D.H1.Handle.HM
