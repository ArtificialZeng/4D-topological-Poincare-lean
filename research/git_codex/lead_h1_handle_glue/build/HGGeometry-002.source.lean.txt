import HGTransport

/-! Membership and open-chart geometry for the original R2 model tail. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

lemma hg_modelOpen_subset_region (p : Placement) (k : ℕ) :
    modelOpen p k ⊆ modelRegion p k := fun _ h => ⟨h.1, h.2.1.le, h.2.2.le⟩

lemma hg_beta_eq_one {s : ℝ} (hs : s ≤ 1) : beta s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 999)).mpr
  linarith

lemma hg_mu1_core_positive {k : ℕ} (x : Disk k) (hx : ‖x‖ ≤ 1) :
    0 < mu1 (x, (0 : Disk (5-k))) := by
  have hs : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  simp only [mu1, mu0, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    sub_zero, hg_beta_eq_one hs]
  nlinarith [sq_nonneg ‖x‖]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

lemma hg_tail_chart_iff (M : HandleModel X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelRegion (S i).placement (S i).k) :
    M.chart i w ∈ M.tail ↔ 0 ≤ mu1 w := by
  constructor
  · intro h
    rcases h with h | h
    · exact False.elim (h.2 (mem_iUnion.mpr ⟨i, w, hw, rfl⟩))
    · rcases mem_iUnion.mp h with ⟨i', w', hw', heq⟩
      have hi : i' = i := by
        by_contra hne
        exact Set.disjoint_left.mp (M.disjoint hne)
          ⟨w', hw'.1, rfl⟩ ⟨w, hw, heq.symm⟩
      subst i'
      have he : w' = w := M.injOn i hw'.1 hw heq
      simpa [he] using hw'.2
  · intro h
    exact Or.inr (mem_iUnion.mpr ⟨i, w, ⟨hw, h⟩, rfl⟩)

lemma hg_open_chart_isOpenMap (M : HandleModel X N S O) (i : Fin j) :
    IsOpenMap (fun w : modelOpen (S i).placement (S i).k => M.chart i w) := by
  have hf : IsEmbedding (fun w : modelOpen (S i).placement (S i).k => M.chart i w) :=
    (hg_chart_closedEmbedding M i).isEmbedding.comp
      (IsEmbedding.inclusion (hg_modelOpen_subset_region _ _))
  apply hf.isInducing.isOpenMap
  have he : range (fun w : modelOpen (S i).placement (S i).k => M.chart i w) =
      M.chart i '' modelOpen (S i).placement (S i).k := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  rw [he]
  exact M.isOpen_image i

lemma hg_positive_interior (M : HandleModel X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k)
    (hp : 0 < mu1 w) : M.chart i w ∈ interior M.tail := by
  have h1 : Continuous (@mu1 (S i).k) := by
    have h0 : Continuous (@mu0 (S i).k) := by unfold mu0; fun_prop
    unfold mu1 beta
    exact h0.add
      (continuous_const.mul (Real.smoothTransition.continuous.comp (by fun_prop)))
  let V : Set (modelOpen (S i).placement (S i).k) := {x | 0 < mu1 x.val}
  have hV : IsOpen V := isOpen_lt continuous_const (h1.comp continuous_subtype_val)
  have ho := hg_open_chart_isOpenMap M i V hV
  have hin : (fun x : modelOpen (S i).placement (S i).k => M.chart i x) '' V ⊆ M.tail := by
    rintro y ⟨x, hx, rfl⟩
    exact (hg_tail_chart_iff M i x (hg_modelOpen_subset_region _ _ x.property)).mpr hx.le
  exact interior_maximal hin ho ⟨⟨w, hw⟩, hp, rfl⟩

lemma hg_core_done (M : HandleModel X N S O) (i : Fin j) :
    (S i).disk ⊆ interior M.tail := by
  rintro y ⟨x, hx, rfl⟩
  have hn : ‖x‖ ≤ 1 := by
    have hx' : x ∈ closedBall (0 : Disk (S i).k) 1 := by
      cases h : (S i).placement with
      | interior => simpa [coreDom, h] using hx
      | half s => simpa [coreDom, h] using hx
      | mixed s =>
        have hh : x ∈ closedBall (0 : Disk (S i).k) 1 ∧ 0 ≤ fc x := by
          simpa [coreDom, h] using hx
        exact hh.1
    simpa [mem_closedBall, dist_zero_right] using hx'
  have hd : (x, (0 : Disk (5 - (S i).k))) ∈ modelDomain (S i).placement (S i).k := by
    cases h : (S i).placement with
    | interior => trivial
    | half s => simp [modelDomain, h, fc]
    | mixed s =>
        have hh : x ∈ closedBall (0 : Disk (S i).k) 1 ∧ 0 ≤ fc x := by
          simpa [coreDom, h] using hx
        exact hh.2
  rw [← M.core i x hx]
  apply hg_positive_interior M i (x, 0) ⟨hd, ?_, ?_⟩ (hg_mu1_core_positive x hn)
  · exact lt_of_le_of_lt hn (by norm_num)
  · simp

end Poincare4D.H1.Handle
