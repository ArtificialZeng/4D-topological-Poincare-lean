import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerCobordism5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Bounded-spread data for the pure 2/3 Morse cobordism in dimension five

The input records use a uniform endpoint bound for positive-collinear curves and grade
the critical points by the natural-number floor of the smooth control radius.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-- A curve `γ : ℝ → M` is positive-collinear with `X : SmoothVectorField 5 M` on `[a, b]` if it is
continuous on `[a, b]` and at every interior time `t ∈ (a, b)` its velocity is a strictly positive
scalar multiple of `X (γ t)` in every chart of the maximal atlas. -/
def IsPosCollinearCurveBS {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (X : SmoothVectorField 5 M) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ContinuousOn γ (Set.Icc a b) ∧
  ∀ t ∈ Set.Ioo a b, ∃ c : ℝ, 0 < c ∧
    ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, γ t ∈ e.source →
      HasDerivAt (fun τ => e (γ τ)) (c • chartVec e X.toFun (e (γ t))) t

private lemma bsCurve_of_collinear {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X Y : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPosCollinearCurveBS Y γ a b)
    (hcol : ∀ t ∈ Set.Ioo a b, ∃ lam : ℝ, 0 < lam ∧ Y.toFun (γ t) = lam • X.toFun (γ t)) :
    IsPosCollinearCurveBS X γ a b := by
  refine ⟨hγ.1, fun t ht => ?_⟩
  obtain ⟨c, hc, hd⟩ := hγ.2 t ht
  obtain ⟨lam, hlam, hY⟩ := hcol t ht
  refine ⟨c * lam, mul_pos hc hlam, fun e he hsrc => ?_⟩
  have hcv : chartVec e Y.toFun (e (γ t)) = lam • chartVec e X.toFun (e (γ t)) := by
    unfold chartVec
    rw [e.left_inv hsrc, hY, map_smul, map_smul]
  rw [mul_smul, ← hcv]
  exact hd e he hsrc

private lemma bsCurve_neg_reverse {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPosCollinearCurveBS X.neg γ a b) :
    IsPosCollinearCurveBS X (fun t => γ (a + b - t)) a b := by
  refine ⟨hγ.1.comp (continuous_const.sub continuous_id).continuousOn (fun t ht => ?_), fun t ht => ?_⟩
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · have ht' : a + b - t ∈ Set.Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨c, hc, hd⟩ := hγ.2 (a + b - t) ht'
    refine ⟨c, hc, fun e he hsrc => ?_⟩
    have hd_sub : HasDerivAt (fun τ : ℝ => a + b - τ) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub (a + b)
    have hcomp := (hd e he hsrc).scomp t hd_sub
    have hcv_neg : chartVec e X.neg.toFun (e (γ (a + b - t))) =
        -chartVec e X.toFun (e (γ (a + b - t))) := by
      unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
      rw [e.left_inv hsrc, map_smul, map_smul, neg_one_smul]
    rw [hcv_neg, smul_neg, neg_one_smul, neg_neg] at hcomp
    exact hcomp

private lemma bsCurve_hasDerivAt_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPosCollinearCurveBS X γ a b)
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    ∃ c : ℝ, 0 < c ∧ HasDerivAt (fun τ => f (γ τ)) (c * X.lieDeriv f (γ t)) t := by
  obtain ⟨c, hc, hd⟩ := hγ.2 t ht
  let e := chartAt Euc5 (γ t)
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := IsManifold.chart_mem_maximalAtlas (γ t)
  have hsrc : γ t ∈ e.source := mem_chart_source Euc5 (γ t)
  have htgt : e (γ t) ∈ e.target := e.map_source hsrc
  have hfe_fd : HasFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e (γ t))) (e (γ t)) :=
    ((contDiffOn_comp_chart_symm le_rfl he hf).contDiffAt
      (e.open_target.mem_nhds htgt)).differentiableAt (by simp) |>.hasFDerivAt
  have hcomp := hfe_fd.comp_hasDerivAt t (hd e he hsrc)
  have hlie := X.lieDeriv_chart hf he htgt
  rw [e.left_inv hsrc] at hlie
  rw [map_smul, smul_eq_mul, ← hlie] at hcomp
  refine ⟨c, hc, hcomp.congr_of_eventuallyEq ?_⟩
  have hcontAt : ContinuousAt γ t :=
    (hγ.1.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
  filter_upwards [hcontAt.eventually (e.open_source.mem_nhds hsrc)] with τ hτ
  simp only [Function.comp_apply, e.left_inv hτ]

section SpreadBounds

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

private lemma bsCurve_mono {X : SmoothVectorField 5 M} {γ : ℝ → M} {a b c d : ℝ}
    (hγ : IsPosCollinearCurveBS X γ a b) (hac : a ≤ c) (hdb : d ≤ b) :
    IsPosCollinearCurveBS X γ c d :=
  ⟨hγ.1.mono (Set.Icc_subset_Icc hac hdb),
    fun t ht => hγ.2 t ⟨hac.trans_lt ht.1, ht.2.trans_le hdb⟩⟩

private lemma bsCurve_of_integralCurve {X : SmoothVectorField 5 M} {γ : ℝ → M}
    (hγ : X.IsIntegralCurve γ Set.univ) (a b : ℝ) : IsPosCollinearCurveBS X γ a b :=
  ⟨hγ.1.mono (Set.subset_univ _), fun t _ =>
    ⟨1, zero_lt_one, fun e he hs => by simpa only [one_smul] using hγ.2 t (Set.mem_univ _) e he hs⟩⟩

/-- Uniform positive-collinear spread bounds both forward and backward integral curves. -/
theorem spreadTrapping_window {r : M → ℝ} {X : SmoothVectorField 5 M} {L R : ℝ}
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurveBS X γ a b →
      |r (γ b) - r (γ a)| ≤ L)
    (γ : ℝ → M) (hγ : X.IsIntegralCurve γ Set.univ ∨ X.neg.IsIntegralCurve γ Set.univ)
    (h0 : r (γ 0) ≤ R) : ∀ τ, 0 ≤ τ → r (γ τ) ≤ R + L := by
  intro τ hτ
  have hd : |r (γ τ) - r (γ 0)| ≤ L := by
    rcases hγ with hγ | hγ
    · exact hspread 0 τ hτ γ (bsCurve_of_integralCurve hγ 0 τ)
    · have hb := hspread 0 τ hτ _ (bsCurve_neg_reverse (bsCurve_of_integralCurve hγ 0 τ))
      simpa only [zero_add, sub_self, sub_zero, abs_sub_comm] using hb
  linarith [(abs_le.mp hd).2]

private lemma bsCurve_monotoneOn {X : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPosCollinearCurveBS X γ a b) {F : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hpos : ∀ x, 0 ≤ X.lieDeriv F x) : MonotoneOn (F ∘ γ) (Set.Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (hF.continuous.comp_continuousOn hγ.1) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨_, _, hd⟩ := bsCurve_hasDerivAt_comp hγ hF ht
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨c, hc, hd⟩ := bsCurve_hasDerivAt_comp hγ hF ht
    change 0 ≤ deriv (fun τ => F (γ τ)) t
    rw [hd.deriv]
    exact mul_nonneg hc.le (hpos _)

/-- Smooth barriers on disjoint neighborhoods give a height cost for leaving one edit and
entering another. The two costs rule out a trajectory visiting distinct edits at the same level.
The first and last visits to a single closed edit suffice even if the trajectory reenters it. -/
theorem spread_of_height_barriers_5d
    {ι : Type*} {F r : M → ℝ} {X Y : SmoothVectorField 5 M} {v R d : ℝ}
    {K : ι → Set M} {g : ι → M → ℝ} {ε : ι → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hg : ∀ i, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (g i))
    (hε : ∀ i, 0 < ε i)
    (hK : ∀ i, IsClosed (K i))
    (hg_disj : ∀ i j, i ≠ j → ∀ x, g i x = 0 ∨ g j x = 0)
    (hg_K : ∀ i, ∀ x ∈ K i, g i x = ε i ∧ |F x - v| < ε i)
    (hg_deriv : ∀ i x, |Y.lieDeriv (g i) x| ≤ Y.lieDeriv F x)
    (hr_K : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, |r y - r x| ≤ d)
    (hd : 0 ≤ d)
    (hYX : ∀ x, (∀ i, x ∉ K i) → Y.toFun x = X.toFun x)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurveBS X γ a b →
      |r (γ b) - r (γ a)| ≤ R)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M} (hγ : IsPosCollinearCurveBS Y γ a b) :
    |r (γ b) - r (γ a)| ≤ 2 * R + d := by
  have hplus (i : ι) : MonotoneOn ((F + g i) ∘ γ) (Set.Icc a b) := by
    refine bsCurve_monotoneOn hγ (hF.add (hg i)) fun x => ?_
    unfold SmoothVectorField.lieDeriv mfderivReal
    rw [mfderiv_add ((hF x).mdifferentiableAt (by simp)) (((hg i) x).mdifferentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply]
    change 0 ≤ Y.lieDeriv F x + Y.lieDeriv (g i) x
    linarith [neg_le_abs (Y.lieDeriv (g i) x), hg_deriv i x]
  have hminus (i : ι) : MonotoneOn ((F - g i) ∘ γ) (Set.Icc a b) := by
    refine bsCurve_monotoneOn hγ (hF.sub (hg i)) fun x => ?_
    unfold SmoothVectorField.lieDeriv mfderivReal
    rw [mfderiv_sub ((hF x).mdifferentiableAt (by simp)) (((hg i) x).mdifferentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply]
    change 0 ≤ Y.lieDeriv F x - Y.lieDeriv (g i) x
    exact sub_nonneg.mpr ((le_abs_self _).trans (hg_deriv i x))
  have hsingle {i j : ι} {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t)
      (hi : γ s ∈ K i) (hj : γ t ∈ K j) : i = j := by
    by_contra hij
    have hsi := hg_K i _ hi
    have htj := hg_K j _ hj
    have hsj : g j (γ s) = 0 := (hg_disj i j hij (γ s)).resolve_left (hsi.1 ▸ (hε i).ne')
    have hti : g i (γ t) = 0 := (hg_disj i j hij (γ t)).resolve_right (htj.1 ▸ (hε j).ne')
    let f : ℝ → ℝ := fun u => g i (γ u) - g j (γ u)
    have hsub : Set.Icc s t ⊆ Set.Icc a b := Set.Icc_subset_Icc hs.1 ht.2
    have hcont : ContinuousOn f (Set.Icc s t) :=
      (((hg i).continuous.comp_continuousOn hγ.1).sub
        ((hg j).continuous.comp_continuousOn hγ.1)).mono hsub
    have hzero : (0 : ℝ) ∈ Set.Icc (f t) (f s) := by
      dsimp [f]
      rw [hsi.1, htj.1, hsj, hti]
      exact ⟨by linarith [hε j], by linarith [hε i]⟩
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' hst hcont hzero
    have huij : g i (γ u) = 0 ∧ g j (γ u) = 0 := by
      change g i (γ u) - g j (γ u) = 0 at hfu
      rcases hg_disj i j hij (γ u) with hi₀ | hj₀
      · exact ⟨hi₀, by linarith⟩
      · exact ⟨by linarith, hj₀⟩
    have h1 := hplus i hs (hsub hu) hu.1
    have h2 := hminus j (hsub hu) ht hu.2
    change F (γ s) + g i (γ s) ≤ F (γ u) + g i (γ u) at h1
    change F (γ u) - g j (γ u) ≤ F (γ t) - g j (γ t) at h2
    rw [hsi.1, huij.1] at h1
    rw [htj.1, huij.2] at h2
    linarith [(abs_lt.mp hsi.2).1, (abs_lt.mp htj.2).2]
  have houtside {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) (hst : s ≤ t)
      (hout : ∀ u ∈ Set.Ioo s t, ∀ i, γ u ∉ K i) : |r (γ t) - r (γ s)| ≤ R :=
    hspread s t hst γ (bsCurve_of_collinear (bsCurve_mono hγ hs ht)
      (fun u hu => ⟨1, zero_lt_one, by rw [one_smul, hYX _ (hout u hu)]⟩))
  by_cases hit : ∃ i u, u ∈ Set.Icc a b ∧ γ u ∈ K i
  · obtain ⟨i, u, hu, hi⟩ := hit
    have hone (j : ι) (t : ℝ) (ht : t ∈ Set.Icc a b) (hj : γ t ∈ K j) : j = i := by
      rcases le_total t u with h | h
      · exact hsingle ht hu h hj hi
      · exact (hsingle hu ht h hi hj).symm
    let T := Set.Icc a b ∩ γ ⁻¹' K i
    have hT : IsCompact T := isCompact_Icc.of_isClosed_subset
      (hγ.1.preimage_isClosed_of_isClosed isClosed_Icc (hK i)) Set.inter_subset_left
    obtain ⟨s, hs, hsmin⟩ := hT.exists_isMinOn ⟨u, hu, hi⟩ continuousOn_id
    obtain ⟨t, ht, htmax⟩ := hT.exists_isMaxOn ⟨u, hu, hi⟩ continuousOn_id
    have hfirst := houtside le_rfl hs.1.2 hs.1.1 (fun w hw j hj => by
      have hw' : w ∈ Set.Icc a b := ⟨hw.1.le, hw.2.le.trans hs.1.2⟩
      have hji := hone j w hw' hj
      subst j
      exact hw.2.not_ge (hsmin ⟨hw', hj⟩))
    have hlast := houtside ht.1.1 le_rfl ht.1.2 (fun w hw j hj => by
      have hw' : w ∈ Set.Icc a b := ⟨ht.1.1.trans hw.1.le, hw.2.le⟩
      have hji := hone j w hw' hj
      subst j
      exact hw.1.not_ge (htmax ⟨hw', hj⟩))
    have hmid := hr_K i (γ s) hs.2 (γ t) ht.2
    linarith [abs_sub_le (r (γ b)) (r (γ t)) (r (γ a)),
      abs_sub_le (r (γ t)) (r (γ s)) (r (γ a))]
  · have h := houtside le_rfl le_rfl hab (fun u hu i hi => ⟨i, u, Set.Ioo_subset_Icc_self hu, hi⟩ |> hit)
    linarith [abs_nonneg (r (γ b) - r (γ a))]

end SpreadBounds

section NormalizedFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

private lemma flow_fixes_of_zero
    {Y : SmoothVectorField 5 M} {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {x : M} (hY : Y.toFun x = 0) (t : ℝ) : Φ t x = x := by
  let a : ℝ := min 0 t - 1
  let b : ℝ := max 0 t + 1
  have h0 : (0 : ℝ) ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith [min_le_left 0 t],
    by dsimp [b]; linarith [le_max_left 0 t]⟩
  have ht : t ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith [min_le_right 0 t],
    by dsimp [b]; linarith [le_max_right 0 t]⟩
  have hc : Y.IsIntegralCurve (fun _ => x) (Set.Ioo a b) :=
    ⟨continuousOn_const, fun u _ e _ he => by
      unfold chartVec
      rw [e.left_inv he, hY, map_zero]
      exact hasDerivAt_const u (e x)⟩
  have hx : Y.IsIntegralCurve (fun u => Φ u x) (Set.Ioo a b) :=
    ⟨(hcurve x).1.mono (Set.subset_univ _), fun u _ => (hcurve x).2 u (Set.mem_univ u)⟩
  exact Y.integralCurve_unique_of_Ioo h0 hx hc (hΦ0 x) t ht

/-- Compactly supported normalization of a bounded-spread field. An admissible time segment
which avoids the obstacle set has unit height speed and retains the original radius bound. -/
theorem exists_compact_normalized_flow_of_boundedSpread_5d
    {F r : M → ℝ} {a b B L : ℝ} {Obs : Set M}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (X : SmoothVectorField 5 M) (hL : 0 ≤ L)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurveBS X γ a b →
      |r (γ b) - r (γ a)| ≤ L)
    (hK : IsCompact {x : M | r x ≤ B ∧ F x ∈ Set.Icc a b ∧ x ∉ Obs})
    (hpos : ∀ x : M, r x ≤ B → F x ∈ Set.Icc a b → x ∉ Obs → 0 < X.lieDeriv F x) :
    ∃ (Y : SmoothVectorField 5 M) (W : Set M) (Φ : ℝ → M → M),
      IsOpen W ∧
      (∀ x, r x ≤ B → F x ∈ Set.Icc a b → x ∉ Obs → x ∈ W) ∧
      (∀ x ∈ W, Y.toFun x = (X.lieDeriv F x)⁻¹ • X.toFun x) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ) ∧
      (∀ s t x, |r (Φ t x) - r (Φ s x)| ≤ L) ∧
      (∀ x t, r x + L ≤ B → F x ∈ Set.Icc a b → F x + t ∈ Set.Icc a b →
        (∀ u ∈ Set.uIcc 0 t, Φ u x ∉ Obs) →
        ∀ u ∈ Set.uIcc 0 t, F (Φ u x) = F x + u ∧ Φ u x ∈ W) := by
  classical
  let Upos : Set M := {x | 0 < X.lieDeriv F x}
  have hUpos : IsOpen Upos := isOpen_lt continuous_const (X.contMDiff_lieDeriv hF).continuous
  obtain ⟨η, W, K, hW, hKW, hWK, hKc, hKU, hη, hη_range, hη_one, hη_zero⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hK hUpos (fun x hx => hpos x hx.1 hx.2.1 hx.2.2)
  let c : M → ℝ := fun x => if x ∈ Upos then η x / X.lieDeriv F x else 0
  have hc : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ c := by
    intro x
    by_cases hx : x ∈ K
    · have hxU : x ∈ Upos := hKU hx
      have hi : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞
          (fun z => (X.lieDeriv F z)⁻¹) x :=
        ((contDiffAt_inv (𝕜 := ℝ) (show 0 < X.lieDeriv F x from hxU).ne').contMDiffAt).comp
          x ((X.contMDiff_lieDeriv hF) x)
      refine ((hη x).mul hi).congr_of_eventuallyEq ?_
      filter_upwards [hUpos.mem_nhds hxU] with z hz
      simp [c, hz, div_eq_mul_inv]
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hx] with z hz
      simp [c, hη_zero z hz]
  let Y : SmoothVectorField 5 M := X.smul c hc
  have hcol : ∀ x ∈ W, Y.toFun x = (X.lieDeriv F x)⁻¹ • X.toFun x := by
    intro x hx
    change c x • X.toFun x = _
    simp [c, hKU (hWK hx), hη_one x hx]
  obtain ⟨Φ, hΦ0, hΦadd, _, hΦsm, hΦcurve, hΦderiv⟩ :=
    Y.exists_global_smooth_flow_compact_support hKc (fun x hx => by
      change c x • X.toFun x = 0
      simp [c, hη_zero x hx])
  have hΦcont : ∀ x, Continuous (fun t => Φ t x) := fun x =>
    hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
  have hc_nonneg : ∀ x, 0 ≤ c x := by
    intro x
    dsimp only [c]
    split_ifs with hx
    · exact div_nonneg (hη_range x).1 (show 0 < X.lieDeriv F x from hx).le
    · exact le_rfl
  have hΦspread : ∀ s t x, |r (Φ t x) - r (Φ s x)| ≤ L := by
    suffices hfwd : ∀ s t, s ≤ t → ∀ x, |r (Φ t x) - r (Φ s x)| ≤ L by
      intro s t x
      rcases le_total s t with h | h
      · exact hfwd s t h x
      · rw [abs_sub_comm]
        exact hfwd t s h x
    intro s t hst x
    by_cases hzero : ∃ u : ℝ, c (Φ u x) = 0
    · obtain ⟨u, hu⟩ := hzero
      have hY0 : Y.toFun (Φ u x) = 0 := by
        change c (Φ u x) • X.toFun (Φ u x) = 0
        rw [hu, zero_smul]
      have hfix : ∀ v : ℝ, Φ v x = Φ u x := fun v => by
        have he := flow_fixes_of_zero hΦ0 hΦcurve hY0 (v - u)
        rwa [hΦadd, sub_add_cancel] at he
      rw [hfix t, hfix s, sub_self, abs_zero]
      exact hL
    · refine hspread s t hst (fun u => Φ u x) (bsCurve_of_collinear (Y := Y) ?_ ?_)
      · exact ⟨(hΦcont x).continuousOn, fun u _ => ⟨1, zero_lt_one, fun e he hs => by
          simpa only [one_smul] using (hΦcurve x).2 u (Set.mem_univ u) e he hs⟩⟩
      · intro u _
        exact ⟨c (Φ u x), lt_of_le_of_ne (hc_nonneg _) (Ne.symm fun he => hzero ⟨u, he⟩), rfl⟩
  have hspeed : ∀ x, Y.lieDeriv F x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    change (mfderivReal 5 F x) (c x • X.toFun x) ∈ Set.Icc (0 : ℝ) 1
    rw [map_smul, smul_eq_mul]
    change c x * X.lieDeriv F x ∈ Set.Icc (0 : ℝ) 1
    by_cases hx : x ∈ Upos
    · simpa only [c, ite_eq_left hx, div_mul_cancel₀ _ (show 0 < X.lieDeriv F x from hx).ne'] using hη_range x
    · simp [c, hx]
  have hunit : ∀ x ∈ W, Y.lieDeriv F x = 1 := by
    intro x hx
    change mfderivReal 5 F x (Y.toFun x) = 1
    rw [hcol x hx, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (show 0 < X.lieDeriv F x from hKU (hWK hx)).ne'
  refine ⟨Y, W, Φ, hW, fun x hx hfx ho => hKW ⟨hx, hfx, ho⟩, hcol, hΦ0, hΦadd,
    hΦsm, hΦcurve, hΦspread, ?_⟩
  intro x t hr hFx hFt hav
  have hmono : Monotone (fun u => F (Φ u x)) :=
    monotone_of_deriv_nonneg (fun u => (hΦderiv F hF u x).differentiableAt) fun u => by
      rw [(hΦderiv F hF u x).deriv]
      exact (hspeed (Φ u x)).1
  have hmono' : Monotone (fun u => u - F (Φ u x)) := by
    have hd (u : ℝ) : HasDerivAt (fun v => v - F (Φ v x)) (1 - Y.lieDeriv F (Φ u x)) u :=
      (hasDerivAt_id u).sub (hΦderiv F hF u x)
    exact monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt) fun u => by
      rw [(hd u).deriv]
      exact sub_nonneg.mpr (hspeed (Φ u x)).2
  have hmem : ∀ u ∈ Set.uIcc 0 t, Φ u x ∈ W := by
    intro u hu
    refine hKW ⟨?_, ?_, hav u hu⟩
    · have h := (abs_le.mp (hΦspread 0 u x)).2
      rw [hΦ0] at h
      linarith
    · rcases le_total 0 t with ht | ht
      · rw [Set.uIcc_of_le ht] at hu
        have hmin := hmono hu.1
        have hmax := hmono' hu.1
        dsimp only at hmin hmax
        rw [hΦ0] at hmin hmax
        exact ⟨by linarith [hFx.1], by linarith [hFt.2, hu.2]⟩
      · rw [Set.uIcc_of_ge ht] at hu
        have hmax := hmono hu.2
        have hmin := hmono' hu.2
        dsimp only at hmax hmin
        rw [hΦ0] at hmax hmin
        exact ⟨by linarith [hFt.1, hu.1], by linarith [hFx.2]⟩
  have hzero : ∀ u ∈ Set.uIcc 0 t, HasDerivAt (fun v => F (Φ v x) - v) 0 u := by
    intro u hu
    have he := (hΦderiv F hF u x).sub (hasDerivAt_id u)
    rwa [hunit _ (hmem u hu), sub_self] at he
  let k : ℝ → ℝ := fun u => F (Φ u x) - u
  have hconv : Convex ℝ (Set.uIcc 0 t) := convex_Icc _ _
  have hkcont : Continuous k := (hF.continuous.comp (hΦcont x)).sub continuous_id
  have hkdiff : DifferentiableOn ℝ k (interior (Set.uIcc 0 t)) := fun u hu =>
    (hzero u (interior_subset hu)).differentiableAt.differentiableWithinAt
  have hkd : ∀ u ∈ interior (Set.uIcc 0 t), deriv k u = 0 :=
    fun u hu => (hzero u (interior_subset hu)).deriv
  have hkm := monotoneOn_of_deriv_nonneg hconv hkcont.continuousOn hkdiff fun u hu => (hkd u hu).ge
  have hka := antitoneOn_of_deriv_nonpos hconv hkcont.continuousOn hkdiff fun u hu => (hkd u hu).le
  intro u hu
  refine ⟨?_, hmem u hu⟩
  have he : k u = k 0 := by
    rcases le_total 0 u with h | h
    · exact le_antisymm (hka Set.left_mem_uIcc hu h) (hkm Set.left_mem_uIcc hu h)
    · exact le_antisymm (hkm hu Set.left_mem_uIcc h) (hka hu Set.left_mem_uIcc h)
  dsimp only [k] at he
  rw [hΦ0] at he
  linarith

end NormalizedFlow

section RegularStrip

/-- Normalized flow and its product chart on a regular strip with bounded radial spread. -/
structure BoundedSpreadRegularStrip5D
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (F r_sm : X → ℝ) (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (L a b : ℝ)
    (hreg_a : ∀ x : X, F x = a → ¬ IsCriticalPt 5 F x)
    (hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x) where
  Φ : ℝ → X → X
  Φ_zero : ∀ x, a ≤ F x → F x ≤ b → Φ 0 x = x
  Φ_F : ∀ x t, a ≤ F x → F x ≤ b → a ≤ F x + t → F x + t ≤ b → F (Φ t x) = F x + t
  Φ_add : ∀ x s t, a ≤ F x → F x ≤ b → a ≤ F x + t → F x + t ≤ b →
    a ≤ F x + (s + t) → F x + (s + t) ≤ b → Φ s (Φ t x) = Φ (s + t) x
  Φ_inv : ∀ x t, a ≤ F x → F x ≤ b → a ≤ F x + t → F x + t ≤ b → Φ (-t) (Φ t x) = x
  Φ_spread : ∀ x t, a ≤ F x → F x ≤ b → a ≤ F x + t → F x + t ≤ b →
    |r_sm (Φ t x) - r_sm x| ≤ L
  stripHomeo : {x : X // F x ∈ Set.Icc a b} ≃ₜ {x : X // F x = a} × unitInterval
  stripHomeo_bot : ∀ x : {x : X // F x = a}, ∀ hmem : F x.1 ∈ Set.Icc a b,
    stripHomeo ⟨x.1, hmem⟩ = (x, 0)
  stripHomeo_top_iff : ∀ w : {x : X // F x ∈ Set.Icc a b},
    (stripHomeo w).2 = 1 ↔ F w.1 = b
  stripHomeo_snd : ∀ w : {x : X // F x ∈ Set.Icc a b},
    ((stripHomeo w).2 : ℝ) = (F w.1 - a) / (b - a)
  stripHomeo_symm_val : ∀ (x : {x : X // F x = a}) (t : unitInterval),
    (stripHomeo.symm (x, t)).1 = Φ ((t : ℝ) * (b - a)) x.1
  stripHomeo_symm_F : ∀ (x : {x : X // F x = a}) (t : unitInterval),
    F (stripHomeo.symm (x, t)).1 = a + (t : ℝ) * (b - a)
  levelHomeo : {x : X // F x = a} ≃ₜ {x : X // F x = b}
  levelHomeo_val : ∀ x : {x : X // F x = a}, (levelHomeo x).1 = Φ (b - a) x.1
  levelHomeo_symm_val : ∀ y : {x : X // F x = b}, (levelHomeo.symm y).1 = Φ (a - b) y.1
  levelHomeo_contMDiff :
    let _ := regularLevelChartedSpace hF_sm hreg_a
    let _ := regularLevelChartedSpace hF_sm hreg_b
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ levelHomeo
  levelHomeo_symm_contMDiff :
    let _ := regularLevelChartedSpace hF_sm hreg_a
    let _ := regularLevelChartedSpace hF_sm hreg_b
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ levelHomeo.symm

set_option maxHeartbeats 1000000 in
/-- A compact exhaustion and uniform trajectory spread suffice for smooth transport between
the regular levels of a critical-point-free strip. -/
theorem exists_boundedSpread_regularStrip_5d
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {a b L : ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : Continuous r_sm) (hab : a < b) (hL : 0 ≤ L)
    (X_vf : SmoothVectorField 5 X)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → X, IsPosCollinearCurveBS X_vf γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ L)
    (hK : ∀ B : ℝ, IsCompact {x : X | r_sm x ≤ B ∧ F x ∈ Set.Icc a b})
    (hX_pos : ∀ x : X, a ≤ F x → F x ≤ b → 0 < X_vf.lieDeriv F x) :
    Nonempty (BoundedSpreadRegularStrip5D F r_sm hF_sm L a b
      (fun x hx => not_isCriticalPt_of_lieDeriv_pos (hX_pos x hx.ge (hx.symm ▸ hab.le)))
      (fun x hx => not_isCriticalPt_of_lieDeriv_pos (hX_pos x (hx.symm ▸ hab.le) hx.le))) := by
  classical
  have hreg_a : ∀ x : X, F x = a → ¬ IsCriticalPt 5 F x := fun x hx =>
    not_isCriticalPt_of_lieDeriv_pos (hX_pos x hx.ge (hx.symm ▸ hab.le))
  have hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x := fun x hx =>
    not_isCriticalPt_of_lieDeriv_pos (hX_pos x (hx.symm ▸ hab.le) hx.le)
  have hex (N : ℕ) := exists_compact_normalized_flow_of_boundedSpread_5d (r := r_sm)
    (B := (N : ℝ)) (a := a) (b := b) (Obs := ∅) hF_sm X_vf hL hspread
    (by simpa only [Set.mem_empty_iff_false, not_false_eq_true, and_true] using hK N)
    (fun x _ hx _ => hX_pos x hx.1 hx.2)
  choose Y_N W_N Φ_N hW_open hKW hcol hΦN0 hΦN_add hΦN_sm hcurve hspread_N hseg using hex
  have hgood : ∀ (N : ℕ) (z : X) (t : ℝ),
      r_sm z + L ≤ (N : ℝ) → a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
      ∀ u ∈ Set.uIcc 0 t, F (Φ_N N u z) = F z + u ∧ Φ_N N u z ∈ W_N N :=
    fun N z t hr h1 h2 h3 h4 => hseg N z t hr ⟨h1, h2⟩ ⟨h3, h4⟩ (by simp)
  have hagree_le : ∀ {i j : ℕ}, i ≤ j → ∀ (z : X) (t : ℝ),
      r_sm z + L ≤ (i : ℝ) → a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
      Φ_N i t z = Φ_N j t z := by
    intro i j hij z t hz hza hzb hta htb
    let γ : ℝ → X := fun u => Φ_N i u z
    have hγ : Continuous γ := (hΦN_sm i).continuous.comp (continuous_id.prodMk continuous_const)
    let V : Set ℝ := γ ⁻¹' (W_N i ∩ W_N j)
    have hV : IsOpen V := ((hW_open i).inter (hW_open j)).preimage hγ
    have hsub : Set.uIcc 0 t ⊆ V := by
      intro u hu
      obtain ⟨hf, hw⟩ := hgood i z t hz hza hzb hta htb u hu
      have hr := (abs_le.mp (hspread_N i 0 u z)).2
      rw [hΦN0] at hr
      have hj : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      have hFu : F (Φ_N i u z) ∈ Set.Icc a b := by
        rw [hf]
        rcases le_total 0 t with ht | ht
        · rw [Set.uIcc_of_le ht] at hu
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · rw [Set.uIcc_of_ge ht] at hu
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨hw, hKW j _ (by linarith) hFu (by simp)⟩
    let lo : ℝ := min 0 t
    let hi : ℝ := max 0 t
    obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.isOpen_iff.mp hV lo (hsub ⟨le_rfl, min_le_max⟩)
    obtain ⟨r₂, hr₂, hr₂V⟩ := Metric.isOpen_iff.mp hV hi (hsub ⟨min_le_max, le_rfl⟩)
    have hI : Set.Ioo (lo - r₁) (hi + r₂) ⊆ V := by
      intro u hu
      rcases lt_or_ge u lo with h | h
      · apply hr₁V
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h.le)]
        linarith [hu.1]
      · rcases le_or_gt u hi with h' | h'
        · exact hsub ⟨h, h'⟩
        · apply hr₂V
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h')]
          linarith [hu.2]
    have hc₁ : (Y_N j).IsIntegralCurve γ (Set.Ioo (lo - r₁) (hi + r₂)) := by
      refine ⟨hγ.continuousOn, fun u hu e he hs => ?_⟩
      have hv : γ u ∈ W_N i ∩ W_N j := hI hu
      have hvec : (Y_N j).toFun (γ u) = (Y_N i).toFun (γ u) := by
        rw [hcol j _ hv.2, hcol i _ hv.1]
      have hc : chartVec e (Y_N j).toFun (e (γ u)) = chartVec e (Y_N i).toFun (e (γ u)) := by
        unfold chartVec
        rw [e.left_inv hs, hvec]
      rw [hc]
      exact (hcurve i z).2 u (Set.mem_univ u) e he hs
    have hc₂ : (Y_N j).IsIntegralCurve (fun u => Φ_N j u z) (Set.Ioo (lo - r₁) (hi + r₂)) :=
      ⟨(hcurve j z).1.mono (Set.subset_univ _), fun u _ => (hcurve j z).2 u (Set.mem_univ u)⟩
    have htime : Set.uIcc 0 t ⊆ Set.Ioo (lo - r₁) (hi + r₂) :=
      fun _ hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (Y_N j).integralCurve_unique_of_Ioo (htime Set.left_mem_uIcc) hc₁ hc₂
      (by dsimp [γ]; rw [hΦN0, hΦN0]) t (htime Set.right_mem_uIcc)
  have hagree (i j : ℕ) (z : X) (t : ℝ)
      (hi : r_sm z + L ≤ (i : ℝ)) (hj : r_sm z + L ≤ (j : ℝ))
      (hza : a ≤ F z) (hzb : F z ≤ b) (hta : a ≤ F z + t) (htb : F z + t ≤ b) :
      Φ_N i t z = Φ_N j t z :=
    (hagree_le (le_max_left i j) z t hi hza hzb hta htb).trans
      (hagree_le (le_max_right i j) z t hj hza hzb hta htb).symm
  let N_of : X → ℕ := fun z => (exists_nat_gt (r_sm z + L)).choose
  have hN_of_lt (z : X) : r_sm z + L < (N_of z : ℝ) := (exists_nat_gt (r_sm z + L)).choose_spec
  let Φ : ℝ → X → X := fun t z => Φ_N (N_of z) t z
  have hΦ_eq_N (N : ℕ) (z : X) (t : ℝ) (hN : r_sm z + L < (N : ℝ))
      (hza : a ≤ F z) (hzb : F z ≤ b) (hta : a ≤ F z + t) (htb : F z + t ≤ b) :
      Φ t z = Φ_N N t z :=
    hagree (N_of z) N z t (hN_of_lt z).le hN.le hza hzb hta htb
  have hΦ_zero : ∀ z, a ≤ F z → F z ≤ b → Φ 0 z = z := fun z _ _ => hΦN0 (N_of z) z
  have hΦ_F (z : X) (t : ℝ) (hza : a ≤ F z) (hzb : F z ≤ b)
      (hta : a ≤ F z + t) (htb : F z + t ≤ b) : F (Φ t z) = F z + t :=
    (hgood (N_of z) z t (hN_of_lt z).le hza hzb hta htb t Set.right_mem_uIcc).1
  have hΦ_spread : ∀ z t, a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
      |r_sm (Φ t z) - r_sm z| ≤ L := by
    intro z t _ _ _ _
    have h := hspread_N (N_of z) 0 t z
    rw [hΦN0] at h
    exact h
  have hΦ_add (z : X) (s t : ℝ) (hza : a ≤ F z) (hzb : F z ≤ b)
      (hta : a ≤ F z + t) (htb : F z + t ≤ b)
      (hsta : a ≤ F z + (s + t)) (hstb : F z + (s + t) ≤ b) :
      Φ s (Φ t z) = Φ (s + t) z := by
    let N := max (N_of z) (N_of (Φ t z))
    have hN₁ : (N_of z : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left (N_of z) (N_of (Φ t z))
    have hN₂ : (N_of (Φ t z) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right (N_of z) (N_of (Φ t z))
    have hz := (hN_of_lt z).trans_le hN₁
    have hzt := (hN_of_lt (Φ t z)).trans_le hN₂
    have hFzt := hΦ_F z t hza hzb hta htb
    rw [hΦ_eq_N N (Φ t z) s hzt (by linarith) (by linarith) (by linarith) (by linarith),
      hΦ_eq_N N z t hz hza hzb hta htb, hΦ_eq_N N z (s + t) hz hza hzb hsta hstb, hΦN_add]
  have hΦ_inv : ∀ z t, a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b → Φ (-t) (Φ t z) = z :=
    fun z t hza hzb hta htb => by
      rw [hΦ_add z (-t) t hza hzb hta htb (by linarith) (by linarith), neg_add_cancel, hΦ_zero z hza hzb]
  have hba : 0 < b - a := sub_pos.mpr hab
  let toFunS : {x : X // F x ∈ Set.Icc a b} → {x : X // F x = a} × unitInterval := fun w =>
    (⟨Φ (a - F w.1) w.1, by
        rw [hΦ_F w.1 (a - F w.1) w.2.1 w.2.2 (by linarith) (by linarith)]; ring⟩,
     ⟨(F w.1 - a) / (b - a),
        div_nonneg (sub_nonneg.mpr w.2.1) hba.le,
        (div_le_one hba).mpr (sub_le_sub_right w.2.2 a)⟩)
  let invFunS : {x : X // F x = a} × unitInterval → {x : X // F x ∈ Set.Icc a b} := fun p =>
    ⟨Φ ((p.2 : ℝ) * (b - a)) p.1.1, by
      have h1 : F (Φ ((p.2 : ℝ) * (b - a)) p.1.1) = a + (p.2 : ℝ) * (b - a) := by
        rw [hΦ_F p.1.1 _ (by rw [p.1.2]) (by rw [p.1.2]; exact hab.le)
          (by rw [p.1.2]; nlinarith [p.2.2.1, hba]) (by rw [p.1.2]; nlinarith [p.2.2.2, hba]), p.1.2]
      rw [Set.mem_Icc, h1]
      exact ⟨by nlinarith [p.2.2.1, hba], by nlinarith [p.2.2.2, hba]⟩⟩
  have htoFunS_cont : Continuous toFunS := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_induced_rng.mpr ?_
      rw [continuous_iff_continuousAt]
      intro w
      let N : ℕ := N_of w.1
      let O : Set {x : X // F x ∈ Set.Icc a b} := {w' | r_sm w'.1 + L < (N : ℝ)}
      have hO_open : IsOpen O := isOpen_lt ((hr_sm.comp continuous_subtype_val).add continuous_const) continuous_const
      have hev : (fun w' : {x : X // F x ∈ Set.Icc a b} => (toFunS w').1.1) =ᶠ[𝓝 w]
          fun w' => Φ_N N (a - F w'.1) w'.1 := by
        filter_upwards [hO_open.mem_nhds (hN_of_lt w.1)] with w' hw'
        exact hΦ_eq_N N w'.1 (a - F w'.1) hw' w'.2.1 w'.2.2 (by linarith) (by linarith)
      change ContinuousAt (fun w' : {x : X // F x ∈ Set.Icc a b} => (toFunS w').1.1) w
      rw [continuousAt_congr hev]
      exact ((hΦN_sm N).continuous.comp
        ((continuous_const.sub (hF_sm.continuous.comp continuous_subtype_val)).prodMk
          continuous_subtype_val)).continuousAt
    · exact continuous_induced_rng.mpr
        (((hF_sm.continuous.comp continuous_subtype_val).sub continuous_const).div_const (b - a))
  have hinvFunS_cont : Continuous invFunS := by
    refine continuous_induced_rng.mpr ?_
    rw [continuous_iff_continuousAt]
    intro p
    let N : ℕ := N_of p.1.1
    let O : Set ({x : X // F x = a} × unitInterval) := {p' | r_sm p'.1.1 + L < (N : ℝ)}
    have hO_open : IsOpen O :=
      isOpen_lt ((hr_sm.comp (continuous_subtype_val.comp continuous_fst)).add continuous_const) continuous_const
    have hev : (fun p' : {x : X // F x = a} × unitInterval => (invFunS p').1) =ᶠ[𝓝 p]
        fun p' => Φ_N N ((p'.2 : ℝ) * (b - a)) p'.1.1 := by
      filter_upwards [hO_open.mem_nhds (hN_of_lt p.1.1)] with p' hp'
      exact hΦ_eq_N N p'.1.1 _ hp' (by rw [p'.1.2]) (by rw [p'.1.2]; exact hab.le)
        (by rw [p'.1.2]; nlinarith [p'.2.2.1, hba]) (by rw [p'.1.2]; nlinarith [p'.2.2.2, hba])
    change ContinuousAt (fun p' : {x : X // F x = a} × unitInterval => (invFunS p').1) p
    rw [continuousAt_congr hev]
    exact ((hΦN_sm N).continuous.comp
      (((continuous_subtype_val.comp continuous_snd).mul continuous_const).prodMk
        (continuous_subtype_val.comp continuous_fst))).continuousAt
  let stripHomeo : {x : X // F x ∈ Set.Icc a b} ≃ₜ {x : X // F x = a} × unitInterval :=
    { toFun := toFunS
      invFun := invFunS
      left_inv := fun w => by
        apply Subtype.ext
        have ht : ((toFunS w).2 : ℝ) * (b - a) = -(a - F w.1) := by
          change ((F w.1 - a) / (b - a)) * (b - a) = -(a - F w.1)
          rw [div_mul_cancel₀ _ hba.ne']; ring
        change Φ (((toFunS w).2 : ℝ) * (b - a)) (Φ (a - F w.1) w.1) = w.1
        rw [ht, hΦ_inv w.1 (a - F w.1) w.2.1 w.2.2 (by linarith) (by linarith)]
      right_inv := fun p => by
        have hF1 : F (invFunS p).1 = a + (p.2 : ℝ) * (b - a) := by
          change F (Φ ((p.2 : ℝ) * (b - a)) p.1.1) = _
          rw [hΦ_F p.1.1 _ (by rw [p.1.2]) (by rw [p.1.2]; exact hab.le)
            (by rw [p.1.2]; nlinarith [p.2.2.1, hba]) (by rw [p.1.2]; nlinarith [p.2.2.2, hba]), p.1.2]
        apply Prod.ext
        · apply Subtype.ext
          change Φ (a - F (invFunS p).1) (Φ ((p.2 : ℝ) * (b - a)) p.1.1) = p.1.1
          rw [hF1, show a - (a + (p.2 : ℝ) * (b - a)) = -((p.2 : ℝ) * (b - a)) by ring]
          exact hΦ_inv p.1.1 _ (by rw [p.1.2]) (by rw [p.1.2]; exact hab.le)
            (by rw [p.1.2]; nlinarith [p.2.2.1, hba]) (by rw [p.1.2]; nlinarith [p.2.2.2, hba])
        · apply Subtype.ext
          change (F (invFunS p).1 - a) / (b - a) = (p.2 : ℝ)
          rw [hF1, add_sub_cancel_left, mul_div_cancel_right₀ _ hba.ne']
      continuous_toFun := htoFunS_cont
      continuous_invFun := hinvFunS_cont }
  -- Step 7: Smooth 4-manifold level-to-level diffeomorphism `M_a ≃ M_b`!
  let levelTo : {x : X // F x = a} → {x : X // F x = b} := fun x =>
    ⟨Φ (b - a) x.1, by rw [hΦ_F x.1 (b - a) (by rw [x.2]) (by rw [x.2]; exact hab.le)
      (by rw [x.2]; linarith) (by rw [x.2]; linarith), x.2]; ring⟩
  let levelInv : {x : X // F x = b} → {x : X // F x = a} := fun y =>
    ⟨Φ (a - b) y.1, by rw [hΦ_F y.1 (a - b) (by rw [y.2]; exact hab.le) (by rw [y.2])
      (by rw [y.2]; linarith) (by rw [y.2]; linarith), y.2]; ring⟩
  have hlevelTo_sm :
      let _ := regularLevelChartedSpace hF_sm hreg_a
      let _ := regularLevelChartedSpace hF_sm hreg_b
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ levelTo := by
    intro _ _
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_b).1
    have hval_a : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (Subtype.val : {x : X // F x = a} → X) :=
      (regular_level_is_smooth_4manifold hF_sm hreg_a).2
    intro x₀
    refine contMDiffAt_regularLevel_subtype_mk hF_sm hreg_b ?_
    let N : ℕ := N_of x₀.1
    let O : Set {x : X // F x = a} := {x | r_sm x.1 + L < (N : ℝ)}
    have hO_open : IsOpen O := isOpen_lt ((hr_sm.comp continuous_subtype_val).add continuous_const) continuous_const
    have hev : (fun x : {x : X // F x = a} => (levelTo x).1) =ᶠ[𝓝 x₀]
        fun x => Φ_N N (b - a) x.1 := by
      filter_upwards [hO_open.mem_nhds (hN_of_lt x₀.1)] with x hx
      exact hΦ_eq_N N x.1 (b - a) hx (by rw [x.2]) (by rw [x.2]; exact hab.le)
        (by rw [x.2]; linarith) (by rw [x.2]; linarith)
    have hloc : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (fun x : {x : X // F x = a} => Φ_N N (b - a) x.1) :=
      (hΦN_sm N).comp (contMDiff_const.prodMk hval_a)
    exact (hloc x₀).congr_of_eventuallyEq hev
  have hlevelInv_sm :
      let _ := regularLevelChartedSpace hF_sm hreg_a
      let _ := regularLevelChartedSpace hF_sm hreg_b
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ levelInv := by
    intro _ _
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_b).1
    have hval_b : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (Subtype.val : {x : X // F x = b} → X) :=
      (regular_level_is_smooth_4manifold hF_sm hreg_b).2
    intro y₀
    refine contMDiffAt_regularLevel_subtype_mk hF_sm hreg_a ?_
    let N : ℕ := N_of y₀.1
    let O : Set {x : X // F x = b} := {y | r_sm y.1 + L < (N : ℝ)}
    have hO_open : IsOpen O := isOpen_lt ((hr_sm.comp continuous_subtype_val).add continuous_const) continuous_const
    have hev : (fun y : {x : X // F x = b} => (levelInv y).1) =ᶠ[𝓝 y₀]
        fun y => Φ_N N (a - b) y.1 := by
      filter_upwards [hO_open.mem_nhds (hN_of_lt y₀.1)] with y hy
      exact hΦ_eq_N N y.1 (a - b) hy (by rw [y.2]; exact hab.le) (by rw [y.2])
        (by rw [y.2]; linarith) (by rw [y.2]; linarith)
    have hloc : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (fun y : {x : X // F x = b} => Φ_N N (a - b) y.1) :=
      (hΦN_sm N).comp (contMDiff_const.prodMk hval_b)
    exact (hloc y₀).congr_of_eventuallyEq hev
  let levelHomeo : {x : X // F x = a} ≃ₜ {x : X // F x = b} :=
    { toFun := levelTo
      invFun := levelInv
      left_inv := fun x => Subtype.ext (by
        change Φ (a - b) (Φ (b - a) x.1) = x.1
        rw [show a - b = -(b - a) by ring]
        exact hΦ_inv x.1 (b - a) (by rw [x.2]) (by rw [x.2]; exact hab.le)
          (by rw [x.2]; linarith) (by rw [x.2]; linarith))
      right_inv := fun y => Subtype.ext (by
        change Φ (b - a) (Φ (a - b) y.1) = y.1
        rw [show b - a = -(a - b) by ring]
        exact hΦ_inv y.1 (a - b) (by rw [y.2]; exact hab.le) (by rw [y.2])
          (by rw [y.2]; linarith) (by rw [y.2]; linarith))
      continuous_toFun := by
        let _ := regularLevelChartedSpace hF_sm hreg_a
        let _ := regularLevelChartedSpace hF_sm hreg_b
        exact hlevelTo_sm.continuous
      continuous_invFun := by
        let _ := regularLevelChartedSpace hF_sm hreg_a
        let _ := regularLevelChartedSpace hF_sm hreg_b
        exact hlevelInv_sm.continuous }
  -- Step 8: `C^∞` interior diffeomorphism on `F⁻¹(Set.Ioo a b)`!
  exact ⟨{
    Φ := Φ
    Φ_zero := hΦ_zero
    Φ_F := hΦ_F
    Φ_add := hΦ_add
    Φ_inv := hΦ_inv
    Φ_spread := hΦ_spread
    stripHomeo := stripHomeo
    stripHomeo_bot := fun x _ => by
      apply Prod.ext
      · apply Subtype.ext
        change Φ (a - F x.1) x.1 = x.1
        rw [x.2, sub_self, hΦ_zero x.1 (by rw [x.2]) (by rw [x.2]; exact hab.le)]
      · apply Subtype.ext
        change (F x.1 - a) / (b - a) = 0
        rw [x.2, sub_self, zero_div]
    stripHomeo_top_iff := fun w => by
      rw [Subtype.ext_iff]
      change (F w.1 - a) / (b - a) = 1 ↔ F w.1 = b
      rw [div_eq_one_iff_eq hba.ne']
      constructor <;> intro h <;> linarith
    stripHomeo_snd := fun _ => rfl
    stripHomeo_symm_val := fun _ _ => rfl
    stripHomeo_symm_F := fun x t => by
      change F (Φ ((t : ℝ) * (b - a)) x.1) = a + (t : ℝ) * (b - a)
      rw [hΦ_F x.1 _ (by rw [x.2]) (by rw [x.2]; exact hab.le)
        (by rw [x.2]; nlinarith [t.2.1, hba]) (by rw [x.2]; nlinarith [t.2.2, hba]), x.2]
    levelHomeo := levelHomeo
    levelHomeo_val := fun _ => rfl
    levelHomeo_symm_val := fun _ => rfl
    levelHomeo_contMDiff := hlevelTo_sm
    levelHomeo_symm_contMDiff := hlevelInv_sm }⟩

end RegularStrip

section BoundedSpreadPure23

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

structure BoundedSpreadPure23Data5D
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4) (δ : ControlRadius) where
  Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ
  r_sm : CappedCylinder U → ℝ
  F_self : CappedCylinder U → ℝ
  X_self : SmoothVectorField 5 (CappedInterior U)
  critIdx : CappedInterior U → Fin 6
  R_spread : ℝ
  R_spread_pos : 0 < R_spread
  r_sm_continuous : Continuous r_sm
  r_sm_smooth_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ)
  r_sm_close : ∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8
  r_sm_proper : Tendsto r_sm (cocompact (CappedCylinder U)) atTop
  F_self_continuous : Continuous F_self
  F_self_bot : ∀ x : P, F_self (cappedBottom U x) = -(1 / 2 : ℝ)
  F_self_top : ∀ u : U, F_self (cappedTop U u) = (11 / 2 : ℝ)
  F_self_int_bounds : ∀ w : CappedInterior U, -(1 / 2 : ℝ) < F_self w.1 ∧ F_self w.1 < (11 / 2 : ℝ)
  F_self_smooth_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F_self ∘ Subtype.val : CappedInterior U → ℝ)
  F_self_isMorse : IsMorse 5 (F_self ∘ Subtype.val : CappedInterior U → ℝ)
  crit_in_sublevel_finite : ∀ R : ℝ,
    {w : CappedInterior U | IsCriticalPt 5 (F_self ∘ Subtype.val) w ∧ r_sm w.1 ≤ R}.Finite
  critIdx_unique : ∀ p : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) p →
    ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
      p ∈ φ'.source → φ' p = 0 →
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
      (∀ y ∈ φ'.target, F_self (φ'.symm y).1 = F_self p.1 + morseQuad k' 5 y) →
      k' = (critIdx p).1
  self_indexed : ∀ w : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) w →
    F_self w.1 ∈ Set.Ioo (((critIdx w).1 : ℝ) - 1 / 4) (((critIdx w).1 : ℝ) + 1 / 4)
  X_self_nn : ∀ w : CappedInterior U, 0 ≤ X_self.lieDeriv (F_self ∘ Subtype.val) w
  X_self_pos : ∀ w : CappedInterior U, 0 < X_self.lieDeriv (F_self ∘ Subtype.val) w ↔
    ¬ IsCriticalPt 5 (F_self ∘ Subtype.val) w
  X_self_spread : ∀ (a b : ℝ), a ≤ b → ∀ (γ : ℝ → CappedInterior U),
    IsPosCollinearCurveBS X_self γ a b →
    |r_sm (γ b).1 - r_sm (γ a).1| ≤ R_spread
  hPure23 : ∀ w : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) w →
    (critIdx w).1 = 2 ∨ (critIdx w).1 = 3
  hSameLevel : ∀ w : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) w →
    F_self w.1 = ((critIdx w).1 : ℝ)

/-- Natural boundary collar data on `BoundedSpreadPure23Data5D` (exact mirror of
`CappedBoundaryCollarData5D`, preserved by all compactly supported interior edits). -/
structure BoundedSpreadPure23Collar5D
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ) where
  V₀ : Set (CappedCylinder U)
  V₁ : Set (CappedCylinder U)
  β : ℝ → ℝ
  hV₀_open : IsOpen V₀
  hV₁_open : IsOpen V₁
  hV₀₁_disj : Disjoint V₀ V₁
  hM₀_V₀ : Set.range (cappedBottom U) ⊆ V₀
  hM₁_V₁ : Set.range (cappedTop U) ⊆ V₁
  hV₁_sub : V₁ ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U}
  hβ_sm : ContDiff ℝ ∞ β
  hβ_bound : ∀ s : ℝ, |β s| ≤ 1
  hF_collar : ∀ w ∈ V₀ ∪ V₁,
    S.F_self w = 6 * ((w.1.2 : ℝ) + (1 / 4 : ℝ) * (w.1.2 : ℝ) * (1 - (w.1.2 : ℝ)) * β (S.r_sm w)) - 1 / 2
  hr_bot_indep : ∀ w ∈ V₀, S.r_sm w = S.r_sm (cappedBottom U w.1.1)
  hr_top_indep : ∀ w ∈ V₁, ∀ hw : w.1.1 ∈ U, S.r_sm w = S.r_sm (cappedTop U ⟨w.1.1, hw⟩)
  hr_bot_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (S.r_sm ∘ cappedBottom U)
  hr_top_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞
    (fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => S.r_sm (cappedTop U u))

namespace BoundedSpreadPure23Data5D

variable {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

omit [SecondCountableTopology P] in
lemma r_sm_gt_neg_eighth (S : BoundedSpreadPure23Data5D hU D eU δ) (w : CappedCylinder U) :
    -(1 / 8 : ℝ) < S.r_sm w := by
  have h1 := (abs_lt.mp (S.r_sm_close w)).1
  have h2 : (0 : ℝ) ≤ (S.Wctrl.r w).1 := (S.Wctrl.r w).2
  linarith

omit [SecondCountableTopology P] in
lemma sublevel_compact (S : BoundedSpreadPure23Data5D hU D eU δ) (R : ℝ) :
    IsCompact (S.r_sm ⁻¹' Set.Iic R) := by
  have hmem : S.r_sm ⁻¹' Set.Ioi R ∈ cocompact (CappedCylinder U) :=
    S.r_sm_proper.eventually (Filter.eventually_gt_atTop R)
  rw [Filter.mem_cocompact] at hmem
  rcases hmem with ⟨K, hK_cpt, hK_sub⟩
  refine hK_cpt.of_isClosed_subset (isClosed_Iic.preimage S.r_sm_continuous) ?_
  intro w hw
  by_contra hnotK
  have hgt : R < S.r_sm w := hK_sub hnotK
  exact not_lt.mpr hw hgt

omit [SecondCountableTopology P] in
lemma slab_compact (S : BoundedSpreadPure23Data5D hU D eU δ) (A B : ℝ) :
    IsCompact (S.r_sm ⁻¹' Set.Icc A B) :=
  (S.sublevel_compact B).of_isClosed_subset (isClosed_Icc.preimage S.r_sm_continuous)
    (fun _ hw => hw.2)

omit [SecondCountableTopology P] in
lemma regular_five_levels (S : BoundedSpreadPure23Data5D hU D eU δ) (j : Fin 5)
    (w : CappedInterior U) (hw : S.F_self w.1 = (j.1 : ℝ) + 1 / 2) :
    ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
  intro hcw
  have hIoo := S.self_indexed w hcw
  rw [hw] at hIoo
  have hle_or_ge : (S.critIdx w).1 ≤ j.1 ∨ j.1 + 1 ≤ (S.critIdx w).1 := by omega
  rcases hle_or_ge with hle | hge
  · have : ((S.critIdx w).1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hle
    linarith [hIoo.2]
  · have : (j.1 : ℝ) + 1 ≤ ((S.critIdx w).1 : ℝ) := by exact_mod_cast hge
    linarith [hIoo.1]

omit [SecondCountableTopology P] in
lemma X_self_spread_neg (S : BoundedSpreadPure23Data5D hU D eU δ)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → CappedInterior U}
    (hγ : IsPosCollinearCurveBS S.X_self.neg γ a b) :
    |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ S.R_spread := by
  have hrev := bsCurve_neg_reverse hγ
  have hsp := S.X_self_spread a b hab (fun t => γ (a + b - t)) hrev
  have h1 : a + b - b = a := by ring
  have h2 : a + b - a = b := by ring
  rw [h1, h2, abs_sub_comm] at hsp
  exact hsp

/-- Critical points graded by the natural-number floor of the control radius. -/
def slabCritSet (S : BoundedSpreadPure23Data5D hU D eU δ) (k : Fin 6) (n : ℕ) :
    Set (CappedInterior U) :=
  {w | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ S.critIdx w = k ∧
    ⌊max 0 (S.r_sm w.1)⌋₊ = n}

omit [SecondCountableTopology P] in
lemma slabCritSet_finite (S : BoundedSpreadPure23Data5D hU D eU δ) (k : Fin 6) (n : ℕ) :
    (S.slabCritSet k n).Finite := by
  refine (S.crit_in_sublevel_finite (n + 1)).subset fun w hw => ⟨hw.1, ?_⟩
  have hn := Nat.lt_floor_add_one (max 0 (S.r_sm w.1))
  have hgrade : ⌊max 0 (S.r_sm w.1)⌋₊ = n := hw.2.2
  rw [hgrade] at hn
  exact (le_max_right 0 _).trans hn.le

/-- Number of critical points of index `k` in grade `n`. -/
def slabCount (S : BoundedSpreadPure23Data5D hU D eU δ) (k : Fin 6) (n : ℕ) : ℕ :=
  (S.slabCritSet_finite k n).toFinset.card

omit [SecondCountableTopology P] in
lemma regular_level_five_halves (S : BoundedSpreadPure23Data5D hU D eU δ)
    (w : CappedInterior U) (hw : (S.F_self ∘ Subtype.val) w = 5 / 2) :
    ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
  apply S.regular_five_levels 2 w
  change S.F_self w.1 = 5 / 2 at hw
  rw [hw]
  norm_num

omit [SecondCountableTopology P] in
/-- The two radius measurements differ by less than a quarter in any displacement. -/
lemma control_diff_le (S : BoundedSpreadPure23Data5D hU D eU δ)
    (x y : CappedCylinder U) {L : ℝ} (h : |S.r_sm y - S.r_sm x| ≤ L) :
    |(S.Wctrl.r y).1 - (S.Wctrl.r x).1| ≤ L + 1 / 4 := by
  rw [abs_le] at h ⊢
  have hx := abs_lt.mp (S.r_sm_close x)
  have hy := abs_lt.mp (S.r_sm_close y)
  constructor <;> linarith

omit [SecondCountableTopology P] in
lemma mem_cappedInterior_of_F_Ioo (S : BoundedSpreadPure23Data5D hU D eU δ)
    {w : CappedCylinder U} (hlo : -(1 / 2 : ℝ) < S.F_self w) (hhi : S.F_self w < 11 / 2) :
    w ∈ CappedInterior U := by
  rw [cappedInterior_eq_compl_ends]
  rintro (⟨x, rfl⟩ | ⟨u, rfl⟩)
  · linarith [S.F_self_bot x]
  · linarith [S.F_self_top u]

omit [SecondCountableTopology P] in
lemma compact_int_band_sublevel (S : BoundedSpreadPure23Data5D hU D eU δ)
    (R a b : ℝ) (ha : -(1 / 2 : ℝ) < a) (hb : b < 11 / 2) :
    IsCompact {w : CappedInterior U | S.r_sm w.1 ≤ R ∧ a ≤ S.F_self w.1 ∧ S.F_self w.1 ≤ b} := by
  let K_cyl : Set (CappedCylinder U) :=
    S.r_sm ⁻¹' Set.Iic R ∩ {z | a ≤ S.F_self z ∧ S.F_self z ≤ b}
  have hKcyl_cpt : IsCompact K_cyl :=
    (S.sublevel_compact R).inter_right
      ((isClosed_le continuous_const S.F_self_continuous).inter
        (isClosed_le S.F_self_continuous continuous_const))
  have hsub : K_cyl ⊆ Set.range (Subtype.val : CappedInterior U → CappedCylinder U) := fun z hz =>
    ⟨⟨z, S.mem_cappedInterior_of_F_Ioo (lt_of_lt_of_le ha hz.2.1) (lt_of_le_of_lt hz.2.2 hb)⟩, rfl⟩
  have hEq : (Subtype.val : CappedInterior U → CappedCylinder U) ''
      {w : CappedInterior U | S.r_sm w.1 ≤ R ∧ a ≤ S.F_self w.1 ∧ S.F_self w.1 ≤ b} = K_cyl := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨hw.1, hw.2.1, hw.2.2⟩
    · intro hz
      obtain ⟨w, rfl⟩ := hsub hz
      exact ⟨w, ⟨hz.1, hz.2.1, hz.2.2⟩, rfl⟩
  exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (by rwa [hEq])

/-- The bounded-spread input supplies both middle product strips used by the handle assembly. -/
theorem exists_middle_regularStrip (S : BoundedSpreadPure23Data5D hU D eU δ)
    {a b : ℝ} (ha : 2 < a) (hab : a < b) (hb : b < 3) :
    ∃ (hreg_a : ∀ x : CappedInterior U, S.F_self x.1 = a →
          ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x)
      (hreg_b : ∀ x : CappedInterior U, S.F_self x.1 = b →
          ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x),
      Nonempty (BoundedSpreadRegularStrip5D (S.F_self ∘ Subtype.val) (S.r_sm ∘ Subtype.val)
        S.F_self_smooth_int S.R_spread a b hreg_a hreg_b) := by
  have hpos : ∀ x : CappedInterior U, a ≤ S.F_self x.1 → S.F_self x.1 ≤ b →
      0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) x := by
    intro x hx₁ hx₂
    refine (S.X_self_pos x).mpr fun hcrit => ?_
    have hval := S.hSameLevel x hcrit
    rcases S.hPure23 x hcrit with h | h <;> rw [h] at hval <;> norm_num at hval <;> linarith
  exact ⟨_, _, exists_boundedSpread_regularStrip_5d S.F_self_smooth_int
    (S.r_sm_continuous.comp continuous_subtype_val) hab S.R_spread_pos.le S.X_self S.X_self_spread
    (fun B => S.compact_int_band_sublevel B a b (by linarith) (by linarith)) hpos⟩

/-- Radius control along the entire middle-strip product fibre in the original control map. -/
theorem middle_strip_ctrl (S : BoundedSpreadPure23Data5D hU D eU δ) {a b : ℝ}
    (hab : a < b)
    {hreg_a : ∀ x : CappedInterior U, S.F_self x.1 = a →
      ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x}
    {hreg_b : ∀ x : CappedInterior U, S.F_self x.1 = b →
      ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x}
    (T : BoundedSpreadRegularStrip5D (S.F_self ∘ Subtype.val) (S.r_sm ∘ Subtype.val)
      S.F_self_smooth_int S.R_spread a b hreg_a hreg_b)
    (x : {w : CappedInterior U // S.F_self w.1 = a}) (t : unitInterval) :
    |(S.Wctrl.r (T.stripHomeo.symm (x, t)).1.1).1 - (S.Wctrl.r x.1.1).1| ≤
      ((Nat.ceil S.R_spread + 4 : ℕ) : ℝ) := by
  have hspread : |S.r_sm (T.stripHomeo.symm (x, t)).1.1 - S.r_sm x.1.1| ≤ S.R_spread := by
    rw [T.stripHomeo_symm_val]
    exact T.Φ_spread x.1 ((t : ℝ) * (b - a))
      (by change a ≤ S.F_self x.1; rw [x.2])
      (by change S.F_self x.1 ≤ b; rw [x.2]; exact hab.le)
      (by change a ≤ S.F_self x.1 + _; rw [x.2]; nlinarith [t.2.1])
      (by change S.F_self x.1 + _ ≤ b; rw [x.2]; nlinarith [t.2.2])
  refine (S.control_diff_le x.1.1 _ hspread).trans ?_
  push_cast
  linarith [Nat.le_ceil S.R_spread]

end BoundedSpreadPure23Data5D

structure BoundedSpreadCobordismPackage5D
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ) where
  R :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
    Regular23HandleCobordism5D (CappedCylinder U) P
      {w : CappedInterior U // S.F_self w.1 = 5 / 2}
      (⟨U, hU⟩ : TopologicalSpace.Opens P)
      (Σ n : ℕ, Fin (S.slabCount 2 n)) (Σ m : ℕ, Fin (S.slabCount 3 m))
  ctrl :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
    Regular23SlabControl5D S.Wctrl R
  beltAnn :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
    let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)).1
    (Σ n : ℕ, Fin (S.slabCount 2 n)) → AnnularCInfFramedSphere {w : CappedInterior U // S.F_self w.1 = 5 / 2} ∅
  attAnn :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
    let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)).1
    (Σ m : ℕ, Fin (S.slabCount 3 m)) → AnnularCInfFramedSphere {w : CappedInterior U // S.F_self w.1 = 5 / 2} ∅
  hloTube_eq :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
    let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)).1
    ∀ (i : Σ n : ℕ, Fin (S.slabCount 2 n)) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (beltAnn i).framing (θ, ⟨(1 / 2 : ℝ) • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2; linarith⟩)
  hhiTube_eq :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
    let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)).1
    ∀ (j : Σ m : ℕ, Fin (S.slabCount 3 m)) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, w) = (attAnn j).framing (θ, ⟨(1 / 2 : ℝ) • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2; linarith⟩)
  hS_inj :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
    let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)).1
    ∀ i, Function.Injective (beltAnn i).framing
  hT_inj :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
    let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)).1
    ∀ j, Function.Injective (attAnn j).framing
  hS_open :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
    let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)).1
    ∀ i, IsOpen ((scaledAnnularFraming (beltAnn i) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)) ''
      (Set.univ ×ˢ {u : ClosedD2 | ‖u.1‖ < 1}))
  hS_bij :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
    let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)).1
    ∀ i (θ : SphereS2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((beltAnn i).core θ) ∘ annularLocalFramedMap4D (beltAnn i) θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))))
  hT_bij :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
    let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)).1
    ∀ j (θ : SphereS2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((attAnn j).core θ) ∘ annularLocalFramedMap4D (attAnn j) θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))))
  hmid_emb :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
    ∀ m : {w : CappedInterior U // S.F_self w.1 = 5 / 2},
      (R.C.collarHomeo.symm (m, 1)).1 = m.1.1
  bot_eq :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    ∀ x : P, (R.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 = cappedBottom U x

/-- The original regular cobordism package supplies the bottom marking through its slab control. -/
theorem bot_eq_of_pure23_regularCobordismPackage_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (pkg : Pure23RegularCobordismPackage5D S) (x : P) :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
      regularLevelChartedSpace S.F_self_smooth_int (regular_level_five_halves_5d S)
    (pkg.R.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 = cappedBottom U x :=
  by
    intro _
    exact pkg.ctrl.bot_eq x

private lemma upper_barrier_Icc_bs {g : ℝ → ℝ} {T L η : ℝ} (_hT : 0 ≤ T) (hη : 0 < η)
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_neg : ∀ t ∈ Set.Ioo 0 T, |g t - L| ≤ η → ∃ d : ℝ, d < 0 ∧ HasDerivAt g d t)
    (h0 : g 0 < L) :
    ∀ t ∈ Set.Icc 0 T, g t < L := by
  intro t ht
  by_contra hge
  push Not at hge
  let A : Set ℝ := Set.Icc 0 T ∩ g ⁻¹' Set.Ici L
  have hA_cl : IsClosed A := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hA_cpt : IsCompact A := isCompact_Icc.of_isClosed_subset hA_cl Set.inter_subset_left
  obtain ⟨t₀, ht₀A, ht₀_min⟩ := hA_cpt.exists_isMinOn ⟨t, ht, hge⟩ continuousOn_id
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀A.1.1 fun hEq => by
    have : L ≤ g 0 := hEq ▸ ht₀A.2
    linarith
  have hgt₀_eq : g t₀ = L := by
    refine le_antisymm ?_ ht₀A.2
    by_contra hgt
    push Not at hgt
    have hcontWithin := (hg_cont t₀ ht₀A.1).eventually (Ioi_mem_nhds hgt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcontWithin
    rcases hcontWithin with ⟨r, hr_pos, hr⟩
    let s := max 0 (t₀ - r / 2)
    have hs_lt : s < t₀ := max_lt ht₀_pos (by linarith)
    have hs_Icc : s ∈ Set.Icc 0 T := ⟨le_max_left _ _, le_trans hs_lt.le ht₀A.1.2⟩
    have hs_dist : dist s t₀ < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      have : t₀ - r / 2 ≤ s := le_max_right _ _
      linarith
    have hgs : L < g s := hr hs_dist hs_Icc
    exact not_lt.mpr (ht₀_min ⟨hs_Icc, hgs.le⟩) hs_lt
  -- Near `t₀` on the left, `|g s - L| ≤ η`, so `g` has strictly negative derivative on `(t₁, t₀)`.
  have hnear := (hg_cont t₀ ht₀A.1).eventually
    (Metric.ball_mem_nhds (g t₀) hη)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
  rcases hnear with ⟨r, hr_pos, hr⟩
  let t₁ : ℝ := max (t₀ / 2) (t₀ - r / 2)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos ht₀_pos) (le_max_left _ _)
  have ht₁_lt : t₁ < t₀ := max_lt (half_lt_self ht₀_pos) (by linarith)
  have ht₁_Icc : t₁ ∈ Set.Icc 0 T := ⟨ht₁_pos.le, le_trans ht₁_lt.le ht₀A.1.2⟩
  have hgt₁_lt : g t₁ < L := by
    by_contra hge1; push Not at hge1
    exact not_lt.mpr (ht₀_min ⟨ht₁_Icc, hge1⟩) ht₁_lt
  have hsub_Icc : Set.Icc t₁ t₀ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht₁_pos.le ht₀A.1.2
  have hmvt := exists_hasDerivAt_eq_slope g (fun x => deriv g x) ht₁_lt (hg_cont.mono hsub_Icc) ?_
  · rcases hmvt with ⟨c, hc, hslope⟩
    have hc_Ioo : c ∈ Set.Ioo 0 T := ⟨lt_trans ht₁_pos hc.1, lt_of_lt_of_le hc.2 ht₀A.1.2⟩
    have hc_dist : dist c t₀ < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      have : t₀ - r / 2 ≤ t₁ := le_max_right _ _
      linarith [hc.1]
    have hgc_ball : |g c - L| ≤ η := by
      have hb := hr hc_dist (hsub_Icc ⟨hc.1.le, hc.2.le⟩)
      rw [Real.dist_eq, hgt₀_eq] at hb
      exact hb.le
    obtain ⟨d, hd_neg, hgd⟩ := hg_neg c hc_Ioo hgc_ball
    rw [hgd.deriv] at hslope
    have hpos_slope : 0 < (g t₀ - g t₁) / (t₀ - t₁) :=
      div_pos (by linarith [hgt₀_eq, hgt₁_lt]) (sub_pos.mpr ht₁_lt)
    linarith
  · intro c hc
    have hc_Ioo : c ∈ Set.Ioo 0 T := ⟨lt_trans ht₁_pos hc.1, lt_of_lt_of_le hc.2 ht₀A.1.2⟩
    have hc_dist : dist c t₀ < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      have : t₀ - r / 2 ≤ t₁ := le_max_right _ _
      linarith [hc.1]
    have hgc_ball : |g c - L| ≤ η := by
      have hb := hr hc_dist (hsub_Icc ⟨hc.1.le, hc.2.le⟩)
      rw [Real.dist_eq, hgt₀_eq] at hb
      exact hb.le
    obtain ⟨d, _, hgd⟩ := hg_neg c hc_Ioo hgc_ball
    rwa [hgd.deriv]

omit [SecondCountableTopology P] in
/-- Any positive-collinear curve of a wall-trapped vector field `X` with `HasAlternatingWallSigns`
has uniform `r_sm`-spread `≤ 3`! -/
theorem wallTrapped_posCollinear_spread_le_three_bs
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → CappedInterior U}
    (hγ : IsPosCollinearCurveBS S.X_self γ a b) :
    |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ 3 := by
  let g : ℝ → ℝ := fun t => S.r_sm (γ (a + t)).1
  have hg_cont : ContinuousOn g (Set.Icc 0 (b - a)) := by
    refine (S.r_sm_smooth_int.continuous.comp_continuousOn hγ.1).comp
      (continuous_const.add continuous_id).continuousOn ?_
    intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg_deriv : ∀ t ∈ Set.Ioo 0 (b - a), ∃ c : ℝ, 0 < c ∧
      HasDerivAt g (c * S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t))) t := by
    intro t ht
    have hat : a + t ∈ Set.Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨c, hc, hd⟩ := bsCurve_hasDerivAt_comp hγ S.r_sm_smooth_int hat
    refine ⟨c, hc, ?_⟩
    have hshift : HasDerivAt (fun τ : ℝ => a + τ) (1 : ℝ) t := (hasDerivAt_id t).const_add a
    have hcomp := hd.comp t hshift
    rw [mul_one] at hcomp
    exact hcomp
  have hright_barrier : ∀ k : ℕ, g 0 < S.slabCut (2 * k + 1) →
      g (b - a) < S.slabCut (2 * k + 1) := by
    intro k h0
    refine upper_barrier_Icc_bs (sub_nonneg.mpr hab) (S.δ_wall_bounds (2 * k + 1)).1 hg_cont ?_ h0
      (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
    intro t ht hwal
    obtain ⟨c, hc, hd⟩ := hg_deriv t ht
    have hneg : S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t)) < 0 :=
      S.X_self_walls.2 k (γ (a + t)) hwal
    exact ⟨c * S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t)), mul_neg_of_pos_of_neg hc hneg, hd⟩
  have hleft_barrier : ∀ k : ℕ, S.slabCut (2 * k) < g 0 →
      S.slabCut (2 * k) < g (b - a) := by
    intro k h0
    have hneg_lt := upper_barrier_Icc_bs (g := fun t => -g t) (L := -S.slabCut (2 * k))
      (sub_nonneg.mpr hab) (S.δ_wall_bounds (2 * k)).1 hg_cont.neg ?_ (neg_lt_neg h0)
      (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
    · linarith
    · intro t ht hwal
      obtain ⟨c, hc, hd⟩ := hg_deriv t ht
      have hwal' : |S.r_sm (γ (a + t)).1 - S.slabCut (2 * k)| ≤ S.δ_wall (2 * k) := by
        simpa [g, abs_sub_comm, sub_neg_eq_add, neg_add_eq_sub] using hwal
      have hpos : 0 < S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t)) :=
        S.X_self_walls.1 k (γ (a + t)) hwal'
      exact ⟨-(c * S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t))),
        neg_neg_of_pos (mul_pos hc hpos), hd.neg⟩
  -- The relevant barriers have the same parity in each direction.
  have hexOdd : ∃ m : ℕ, g 0 < S.slabCut (2 * m + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (g 0)
    refine ⟨m, lt_trans hm ?_⟩
    have hI := (S.slabCut_Ioo (2 * m + 1)).1
    push_cast at hI
    linarith
  have hexEven : ∃ m : ℕ, ¬ S.slabCut (2 * m) < g 0 := by
    obtain ⟨m, hm⟩ := exists_nat_gt (g 0)
    refine ⟨m, not_lt.mpr (le_of_lt (lt_trans hm ?_))⟩
    have hI := (S.slabCut_Ioo (2 * m)).1
    push_cast at hI
    linarith
  have hg0 : g 0 = S.r_sm (γ a).1 := by simp [g]
  have hgEnd : g (b - a) = S.r_sm (γ b).1 := by simp [g, add_sub_cancel]
  have hlower : ∀ w : CappedCylinder U, -(1 / 8 : ℝ) < S.r_sm w := fun w => by
    linarith [(abs_lt.mp (S.r_sm_close w)).1, (S.Wctrl.r w).2]
  rw [← hg0, ← hgEnd, abs_le]
  constructor
  · let m := Nat.find hexEven
    have hm : g 0 ≤ S.slabCut (2 * m) := not_lt.mp (Nat.find_spec hexEven)
    cases h : m with
    | zero =>
      have ht := (S.slabCut_Ioo 0).2
      rw [h] at hm
      norm_num at hm ht
      linarith [hlower (γ b).1]
    | succ k =>
      have hk : S.slabCut (2 * k) < g 0 := by
        by_contra hnot
        exact Nat.find_min hexEven (by omega : k < m) hnot
      have ht := (S.slabCut_Ioo (2 * (k + 1))).2
      have hb := (S.slabCut_Ioo (2 * k)).1
      have he := hleft_barrier k hk
      rw [h] at hm
      push_cast at ht hb
      linarith
  · let m := Nat.find hexOdd
    have ht := (S.slabCut_Ioo (2 * m + 1)).2
    have he := hright_barrier m (Nat.find_spec hexOdd)
    cases h : m with
    | zero =>
      rw [h] at ht he
      norm_num at ht he
      linarith [hlower (γ a).1]
    | succ k =>
      have hk : S.slabCut (2 * k + 1) ≤ g 0 :=
        not_lt.mp (Nat.find_min hexOdd (by omega : k < m))
      have hb := (S.slabCut_Ioo (2 * k + 1)).1
      rw [h] at ht he
      push_cast at ht hb
      linarith

/-- Canonical coercion from `WallTrappedSelfIndexedStructure` to `BoundedSpreadPure23Data5D`
with uniform spread `R_spread = 3`! -/
def WallTrappedSelfIndexedStructure.toBoundedSpreadPure23
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hPure23 : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      (S.critIdx w).1 = 2 ∨ (S.critIdx w).1 = 3)
    (hSameLevel : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      S.F_self w.1 = ((S.critIdx w).1 : ℝ)) :
    BoundedSpreadPure23Data5D hU D eU δ where
  Wctrl := S.Wctrl
  r_sm := S.r_sm
  F_self := S.F_self
  X_self := S.X_self
  critIdx := S.critIdx
  R_spread := 3
  R_spread_pos := by norm_num
  r_sm_continuous := S.r_sm_continuous
  r_sm_smooth_int := S.r_sm_smooth_int
  r_sm_close := S.r_sm_close
  r_sm_proper := S.r_sm_proper
  F_self_continuous := S.F_self_continuous
  F_self_bot := S.F_self_bot
  F_self_top := S.F_self_top
  F_self_int_bounds := S.F_self_int_bounds
  F_self_smooth_int := S.F_self_smooth_int
  F_self_isMorse := S.F_self_isMorse
  crit_in_sublevel_finite := fun R => by
    obtain ⟨k, hk⟩ := exists_nat_gt R
    refine (S.crit_in_sublevel_finite k).subset fun w hw => ⟨hw.1, le_trans hw.2 ?_⟩
    have hI := (S.slabCut_Ioo k).1; linarith
  critIdx_unique := S.critIdx_unique
  self_indexed := S.self_indexed
  X_self_nn := S.X_self_nn
  X_self_pos := S.X_self_pos
  hPure23 := hPure23
  hSameLevel := hSameLevel
  X_self_spread := fun _ _ hab _ hγ => wallTrapped_posCollinear_spread_le_three_bs S hab hγ

/-- Canonical coercion from `CappedBoundaryCollarData5D S` to
`BoundedSpreadPure23Collar5D S.toBoundedSpreadPure23`! -/
def CappedBoundaryCollarData5D.toBoundedSpreadPure23
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (C : CappedBoundaryCollarData5D S)
    (hPure23 : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      (S.critIdx w).1 = 2 ∨ (S.critIdx w).1 = 3)
    (hSameLevel : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      S.F_self w.1 = ((S.critIdx w).1 : ℝ)) :
    BoundedSpreadPure23Collar5D (S.toBoundedSpreadPure23 hPure23 hSameLevel) where
  V₀ := C.V₀
  V₁ := C.V₁
  β := C.β
  hV₀_open := C.hV₀_open
  hV₁_open := C.hV₁_open
  hV₀₁_disj := C.hV₀₁_disj
  hM₀_V₀ := C.hM₀_V₀
  hM₁_V₁ := C.hM₁_V₁
  hV₁_sub := C.hV₁_sub
  hβ_sm := C.hβ_sm
  hβ_bound := C.hβ_bound
  hF_collar := C.hF_collar
  hr_bot_indep := C.hr_bot_indep
  hr_top_indep := C.hr_top_indep
  hr_bot_sm := C.hr_bot_sm
  hr_top_sm := C.hr_top_sm

end BoundedSpreadPure23

#print axioms spreadTrapping_window
#print axioms spread_of_height_barriers_5d
#print axioms exists_compact_normalized_flow_of_boundedSpread_5d
#print axioms exists_boundedSpread_regularStrip_5d
#print axioms BoundedSpreadPure23Data5D.r_sm_gt_neg_eighth
#print axioms BoundedSpreadPure23Data5D.sublevel_compact
#print axioms BoundedSpreadPure23Data5D.slab_compact
#print axioms BoundedSpreadPure23Data5D.regular_five_levels
#print axioms BoundedSpreadPure23Data5D.X_self_spread_neg
#print axioms BoundedSpreadPure23Data5D.slabCritSet_finite
#print axioms BoundedSpreadPure23Data5D.regular_level_five_halves
#print axioms BoundedSpreadPure23Data5D.control_diff_le
#print axioms BoundedSpreadPure23Data5D.mem_cappedInterior_of_F_Ioo
#print axioms BoundedSpreadPure23Data5D.compact_int_band_sublevel
#print axioms BoundedSpreadPure23Data5D.exists_middle_regularStrip
#print axioms BoundedSpreadPure23Data5D.middle_strip_ctrl
#print axioms bot_eq_of_pure23_regularCobordismPackage_5d
#print axioms wallTrapped_posCollinear_spread_le_three_bs
#print axioms WallTrappedSelfIndexedStructure.toBoundedSpreadPure23
#print axioms CappedBoundaryCollarData5D.toBoundedSpreadPure23

end Poincare4DModern.Outer
