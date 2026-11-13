import HMNeatR21Patch

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.HM
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

theorem nonneg_convex_blend (a b q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1)
    (hs : 0 ≤ a ↔ 0 ≤ b) : 0 ≤ (1-q)*a+q*b ↔ 0 ≤ b := by
  constructor
  · intro h
    by_contra hn
    have hb : b < 0 := lt_of_not_ge hn
    have ha : a < 0 := lt_of_not_ge (fun ha => hn (hs.mp ha))
    by_cases hq0 : q = 0
    · simp only [hq0,sub_zero,one_mul,zero_mul,add_zero] at h
      linarith
    · have hp := mul_neg_of_pos_of_neg (lt_of_le_of_ne hq.1 (Ne.symm hq0)) hb
      have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq.2) ha.le
      linarith
  · intro hb
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) (hs.mpr hb)) (mul_nonneg hq.1 hb)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

theorem oldDefining_nonneg_iff (N : NeatFrontier U X) (y : W U) :
    0 ≤ oldDefining N y ↔ y ∈ X := by
  change 0 ≤ N.ρ y-N.c ↔ y ∈ X
  rw [sub_nonneg]
  exact (Set.ext_iff.mp N.eq y).symm

theorem model_tail_outside_chartOpen (M : HandleModelR21 X N S O) (y : W U)
    (hy : y ∉ ⋃ i, chartPatchOpen M i) : y ∈ M.tail ↔ y ∈ X := by
  constructor
  · intro h
    rw [HandleModelR21.tail,model_tail_eq_union M.toHandleModel] at h
    rcases h with h | h
    · exact h
    · obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp h
      have ho : w ∉ modelOpen (S i).placement (S i).k := by
        intro ho
        exact hy (mem_iUnion.mpr ⟨i,w,ho,rfl⟩)
      have he : 40 ≤ ‖w.1‖ ∨ 40 ≤ ‖w.2‖ := by
        by_contra hn
        push_neg at hn
        exact ho ⟨hw.1.1,hn.1,hn.2⟩
      have hs : 1000 ≤ ‖w.1‖^2+2*‖w.2‖^2 := by
        rcases he with he | he <;> nlinarith [sq_nonneg ‖w.1‖,sq_nonneg ‖w.2‖]
      apply (M.normal i w hw.1).mpr
      rw [← mu1_eq_mu0_off_support w hs]
      exact hw.2
  · intro hx
    exact model_tail_contains M.toHandleModel hx

theorem patchedDefining_chart_nonneg (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k) :
    0 ≤ patchedDefining M (M.chart i w) ↔ M.chart i w ∈ M.tail := by
  rw [patchedDefining_chart M i w hw]
  change 0 ≤ (1-patchCutoff (patchRadius w))*oldDefining N (M.chart i w)+
    patchCutoff (patchRadius w)*mu1 w ↔ M.chart i w ∈ M.toHandleModel.tail
  rw [model_tail_chart_iff M.toHandleModel i w (modelOpen_subset_region _ _ hw)]
  by_cases hs : patchRadius w ≤ 1000
  · simp [patchCutoff_one hs]
  · have he : mu1 w = mu0 w := mu1_eq_mu0_off_support w (le_of_lt (lt_of_not_ge hs))
    have hsign : 0 ≤ oldDefining N (M.chart i w) ↔ 0 ≤ mu1 w := by
      rw [oldDefining_nonneg_iff,he]
      exact M.normal i w (modelOpen_subset_region _ _ hw)
    exact nonneg_convex_blend _ _ _ (patchCutoff_bounds _) hsign

/-- The globally smooth cutoff sum defines exactly the frozen model tail. -/
theorem patchedDefining_nonneg_iff (M : HandleModelR21 X N S O) (y : W U) :
    0 ≤ patchedDefining M y ↔ y ∈ M.tail := by
  classical
  by_cases hy : y ∈ ⋃ i, chartPatchOpen M i
  · obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hy
    exact patchedDefining_chart_nonneg M i w hw
  · have hz : ∀ i, chartPatch M i y = 0 := by
      intro i
      have hi : y ∉ chartPatchOpen M i := fun hi => hy (mem_iUnion.mpr ⟨i,hi⟩)
      simp [chartPatch,hi]
    rw [model_tail_outside_chartOpen M y hy]
    simpa [patchedDefining,hz] using oldDefining_nonneg_iff N y

theorem patchedDefining_tail_eq (M : HandleModelR21 X N S O) :
    M.tail = {y | 0 ≤ patchedDefining M y} := by
  ext y
  exact (patchedDefining_nonneg_iff M y).symm

end Poincare4D.H1.Handle.HM
