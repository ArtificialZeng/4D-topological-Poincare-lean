import I4CArchGeneral

/-!
# Concrete polynomial arch tail (`I4CArchPoly`)

Defines the polynomial arch `archPoly`, `archOpen`, `archTail`, and the separating function
`archUFun` with `archTail_frontier_side_split`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def archST (n : ℕ) (t : unitInterval) : ℝ :=
  if n % 2 = 1 then 1 - (t : ℝ) else (t : ℝ)

lemma continuous_archST (n : ℕ) : Continuous (archST n) := by
  by_cases ho : n % 2 = 1
  · have h : archST n = fun t : unitInterval => 1 - (t : ℝ) := funext fun t => by simp [archST, ho]
    rw [h]; exact continuous_const.sub continuous_subtype_val
  · have h : archST n = fun t : unitInterval => (t : ℝ) := funext fun t => by simp [archST, ho]
    rw [h]; exact continuous_subtype_val

def archPoly (n : ℕ) (q : Euclidean4 × unitInterval) : ℝ :=
  (q.1 0 ^ 2 + 4 * archST n q.2 ^ 2 - 1) ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 - 1 / 16

lemma continuous_archPoly (n : ℕ) : Continuous (archPoly n) := by
  unfold archPoly
  have hc (i : Fin 4) : Continuous (fun q : Euclidean4 × unitInterval => q.1 i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_fst
  exact ((((((hc 0).pow 2).add (continuous_const.mul ((continuous_archST n).comp continuous_snd |>.pow 2))).sub
    continuous_const).pow 2).add ((hc 1).pow 2) |>.add ((hc 2).pow 2) |>.add ((hc 3).pow 2)).sub continuous_const

def archOpen (n : ℕ) : Set (Euclidean4 × unitInterval) := {q | archPoly n q < 0}

lemma archPoly_le_zero_norm_lt_two {n : ℕ} {q : Euclidean4 × unitInterval}
    (h : archPoly n q ≤ 0) : ‖q.1‖ < 2 := by
  unfold archPoly at h
  have hsq : q.1 0 ^ 2 + 4 * archST n q.2 ^ 2 - 1 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2), sq_nonneg (q.1 3)]
  have hrest : q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 ≤ 1 / 16 := by
    nlinarith [sq_nonneg (q.1 0 ^ 2 + 4 * archST n q.2 ^ 2 - 1)]
  have hnsq : ‖q.1‖ ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  have hlt : ‖q.1‖ ^ 2 < 4 := by nlinarith [sq_nonneg (archST n q.2)]
  nlinarith [norm_nonneg q.1]

def archTail (n : ℕ) {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) : Set (W U) :=
  X_init \ Φ.toFun '' archOpen n

lemma isClosed_archTail (n : ℕ) {X_init : Set (W U)} (hX : IsClosed X_init)
    (Φ : ProductChartInTail U X_init) : IsClosed (archTail n Φ) := by
  have hopen : IsOpen (Φ.toFun '' archOpen n) :=
    Φ.isOpen_image_of_isOpen (isOpen_lt (continuous_archPoly n) continuous_const) fun q hq =>
      ⟨by rw [mem_ball_zero_iff]; linarith [archPoly_le_zero_norm_lt_two (le_of_lt hq)], trivial⟩
  exact hX.sdiff hopen

def archURaw (p : Euclidean4) : ℝ :=
  max 0 (min 1 (max (‖p‖ - 2) (1 / 2 - p 0)))

def archUFun {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) (w : W U) : ℝ :=
  if w ∈ Φ.toFun '' (closedBall (0 : Euclidean4) 4 ×ˢ univ) then archURaw (Φ.inv w).1 else 1

lemma continuous_archUFun {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) :
    Continuous (archUFun Φ) := by
  let K4 : Set (W U) := Φ.toFun '' (closedBall (0 : Euclidean4) 4 ×ˢ univ)
  let O3 : Set (W U) := Φ.toFun '' (ball (0 : Euclidean4) 3 ×ˢ univ)
  have hK4_cl : IsClosed K4 :=
    (Φ.isCompact_image_of_isClosed (isClosed_closedBall.prod isClosed_univ)
      (prod_mono (closedBall_subset_closedBall (by norm_num)) Subset.rfl)).isClosed
  have hO3_open : IsOpen O3 :=
    Φ.isOpen_image_of_isOpen (isOpen_ball.prod isOpen_univ)
      (prod_mono (ball_subset_ball (by norm_num)) Subset.rfl)
  have hcov : K4 ∪ O3ᶜ = univ := by
    ext w; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases h : w ∈ O3
    · left; exact image_mono (prod_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
        Subset.rfl) h
    · right; exact h
  rw [← continuousOn_univ, ← hcov]
  apply ContinuousOn.union_of_isClosed _ _ hK4_cl hO3_open.isClosed_compl
  · have hraw : Continuous archURaw :=
      continuous_const.max (continuous_const.min ((continuous_norm.sub continuous_const).max
        (continuous_const.sub (EuclideanSpace.proj (0 : Fin 4)).continuous)))
    have hinv : ContinuousOn (fun w => archURaw (Φ.inv w).1) K4 :=
      hraw.comp_continuousOn (continuous_fst.comp_continuousOn
        (Φ.continuous_inv.mono (image_mono (prod_mono (closedBall_subset_closedBall (by norm_num)) Subset.rfl))))
    exact hinv.congr fun w hw => by change archUFun Φ w = _; unfold archUFun; rw [ite_eq_left hw]
  · exact continuousOn_const.congr fun w hw => by
      change archUFun Φ w = 1; unfold archUFun
      by_cases h4 : w ∈ K4
      · rw [ite_eq_left h4]
        obtain ⟨q, hq4, rfl⟩ := h4
        have hq5 : q ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
          ⟨closedBall_subset_closedBall (by norm_num) hq4.1, trivial⟩
        rw [Φ.left_inv q hq5]
        have hge3 : 3 ≤ ‖q.1‖ := by
          by_contra hlt; push_neg at hlt
          exact hw ⟨q, ⟨mem_ball_zero_iff.mpr hlt, trivial⟩, rfl⟩
        have h1 : 1 ≤ max (‖q.1‖ - 2) (1 / 2 - q.1 0) := le_trans (by linarith) (le_max_left _ _)
        unfold archURaw; rw [min_eq_left h1, max_eq_right zero_le_one]
      · rw [ite_eq_right h4]

def archTOfST (n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : unitInterval :=
  if n % 2 = 1 then ⟨1 - s, by linarith, by linarith⟩ else ⟨s, hs0, hs1⟩

lemma archST_tOfST (n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    archST n (archTOfST n s hs0 hs1) = s := by
  by_cases ho : n % 2 = 1 <;> simp [archST, archTOfST, ho]

lemma archTail_frontier_side_split {n : ℕ} {X_init : Set (W U)} (hX : IsClosed X_init)
    (Φ : ProductChartInTail U X_init) :
    frontier (archTail n Φ) ∩ sideSet U (minusSide n) ⊆
      {w | archUFun Φ w = 0} ∪ {w | archUFun Φ w = 1} := by
  rintro w ⟨hwfr, hwside⟩
  by_cases h3 : w ∈ Φ.toFun '' (ball (0 : Euclidean4) 3 ×ˢ univ)
  · obtain ⟨q, hq3, rfl⟩ := h3
    have hq4 : q ∈ closedBall (0 : Euclidean4) 4 ×ˢ univ :=
      ⟨ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hq3.1, trivial⟩
    have hq5 : q ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
      ⟨closedBall_subset_closedBall (by norm_num) hq4.1, trivial⟩
    have hq_poly_le : archPoly n q ≤ 0 := by
      by_contra hpos; push_neg at hpos; apply hwfr.2
      have hVopen : IsOpen (Φ.toFun '' ({q' | 0 < archPoly n q'} ∩ (ball (0 : Euclidean4) 3 ×ˢ univ))) :=
        Φ.isOpen_image_of_isOpen
          ((isOpen_lt continuous_const (continuous_archPoly n)).inter (isOpen_ball.prod isOpen_univ))
          (inter_subset_right.trans (prod_mono (ball_subset_ball (by norm_num)) Subset.rfl))
      refine mem_interior.mpr ⟨_, ?_, hVopen, ⟨q, ⟨hpos, hq3⟩, rfl⟩⟩
      rintro _ ⟨q', ⟨hpos', hq3'⟩, rfl⟩
      have hq5' : q' ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
        ⟨ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hq3'.1, trivial⟩
      refine ⟨Φ.subset_tail ⟨q', hq5', rfl⟩, fun ⟨q'', hq'', heq⟩ => ?_⟩
      have hq5'' : q'' ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
        ⟨by rw [mem_closedBall_zero_iff]; linarith [archPoly_le_zero_norm_lt_two (le_of_lt hq'')], trivial⟩
      have := Φ.injOn hq5'' hq5' heq; rw [this] at hq''
      exact not_lt_of_gt hpos' (show archPoly n q' < 0 from hq'')
    have hnorm2 : ‖q.1‖ < 2 := archPoly_le_zero_norm_lt_two hq_poly_le
    have hst0 : archST n q.2 = 0 := by
      by_cases ho : n % 2 = 1
      · have ht1 : (q.2 : ℝ) = 1 := by
          by_contra hne
          have hlt1 : (q.2 : ℝ) < 1 := lt_of_le_of_ne q.2.2.2 hne
          rcases eq_or_lt_of_le q.2.2.1 with h0 | hpos
          · have hb : Φ.toFun q ∈ sideSet U .bottom := by
              rw [← Prod.eta q, show q.2 = 0 from Subtype.ext h0.symm]; exact Φ.bottom_maps q.1 hq5.1
            exact (sideSet_disjoint_ne (by decide : Side.bottom ≠ .top)).le_bot ⟨hb, by simpa [minusSide, ho] using hwside⟩
          · exact (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hwside, Φ.interiorStratum_maps q.1 hq5.1 q.2 hpos hlt1⟩
        simp [archST, ho, ht1]
      · have ht0 : (q.2 : ℝ) = 0 := by
          by_contra hne
          have hpos : (0 : ℝ) < (q.2 : ℝ) := lt_of_le_of_ne q.2.2.1 (Ne.symm hne)
          rcases eq_or_lt_of_le q.2.2.2 with h1 | hlt1
          · have ht : Φ.toFun q ∈ sideSet U .top := by
              rw [← Prod.eta q, show q.2 = 1 from Subtype.ext h1]; exact Φ.top_maps q.1 hq5.1
            exact (sideSet_disjoint_ne (by decide : Side.top ≠ .bottom)).le_bot ⟨ht, by simpa [minusSide, ho] using hwside⟩
          · exact (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hwside, Φ.interiorStratum_maps q.1 hq5.1 q.2 hpos hlt1⟩
        simp [archST, ho, ht0]
    have hsq : 3 / 4 ≤ q.1 0 ^ 2 := by
      unfold archPoly at hq_poly_le; rw [hst0] at hq_poly_le
      nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2), sq_nonneg (q.1 3)]
    have hval : archUFun Φ (Φ.toFun q) = archURaw q.1 := by
      unfold archUFun; rw [ite_eq_left ⟨q, hq4, rfl⟩, Φ.left_inv q hq5]
    rcases le_or_gt 0 (q.1 0) with hp | hn
    · left; change archUFun Φ (Φ.toFun q) = 0; rw [hval]
      have hgt : 1 / 2 < q.1 0 := by nlinarith
      have hle0 : max (‖q.1‖ - 2) (1 / 2 - q.1 0) ≤ 0 := max_le (by linarith) (by linarith)
      unfold archURaw; rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
    · right; change archUFun Φ (Φ.toFun q) = 1; rw [hval]
      have hlt : q.1 0 < -(1 / 2) := by nlinarith
      have hge1 : 1 ≤ max (‖q.1‖ - 2) (1 / 2 - q.1 0) := le_trans (by linarith) (le_max_right _ _)
      unfold archURaw; rw [min_eq_left hge1, max_eq_right zero_le_one]
  · right; change archUFun Φ w = 1; unfold archUFun
    split_ifs with h4
    · obtain ⟨q, hq4, rfl⟩ := h4
      have hq5 : q ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
        ⟨closedBall_subset_closedBall (by norm_num) hq4.1, trivial⟩
      rw [Φ.left_inv q hq5]
      have hge3 : 3 ≤ ‖q.1‖ := by
        by_contra hlt; push_neg at hlt; exact h3 ⟨q, ⟨mem_ball_zero_iff.mpr hlt, trivial⟩, rfl⟩
      have h1 : 1 ≤ max (‖q.1‖ - 2) (1 / 2 - q.1 0) := le_trans (by linarith) (le_max_left _ _)
      unfold archURaw; rw [min_eq_left h1, max_eq_right zero_le_one]
    · rfl

end Poincare4D.H1.Handle.I4C
