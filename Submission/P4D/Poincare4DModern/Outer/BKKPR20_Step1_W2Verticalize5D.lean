import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_OneFourTradingAndSameLevel5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerExt5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5
open private chartVec_chartAt_self_5d chartVec_chartAt_self_cast_5d euc4ProdRealIsoEuc5_symm_e4
  from Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerExt5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Nonpositive derivative on a full wall band prevents crossing that wall. -/
private lemma w2_weak_upper_barrier_Icc {g : ℝ → ℝ} {T L η : ℝ} (_hT : 0 ≤ T) (hη : 0 < η)
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_neg : ∀ t ∈ Set.Ioo 0 T, |g t - L| ≤ η → ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt g d t)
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
  -- Near `t₀` on the left, `|g s - L| ≤ η`, so `g` has nonpositive derivative on `(t₁, t₀)`.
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
/-- Alternating non-strict signs throughout wall bands still bound spread. -/
theorem w2_weak_wall_spread_le_four
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (heven : ∀ k w, |S.r_sm w.1 - S.slabCut (2 * k)| ≤ S.δ_wall (2 * k) →
      0 ≤ Y.lieDeriv (S.r_sm ∘ Subtype.val) w)
    (hodd : ∀ k w, |S.r_sm w.1 - S.slabCut (2 * k + 1)| ≤ S.δ_wall (2 * k + 1) →
      Y.lieDeriv (S.r_sm ∘ Subtype.val) w ≤ 0)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → CappedInterior U}
    (hγ : IsPosCollinearCurve Y γ a b) :
    |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ 4 := by
  let g : ℝ → ℝ := fun t => S.r_sm (γ (a + t)).1
  have hg_cont : ContinuousOn g (Set.Icc 0 (b - a)) := by
    refine (S.r_sm_smooth_int.continuous.comp_continuousOn hγ.1).comp
      (continuous_const.add continuous_id).continuousOn ?_
    intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg_deriv : ∀ t ∈ Set.Ioo 0 (b - a), ∃ c : ℝ, 0 < c ∧
      HasDerivAt g (c * Y.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t))) t := by
    intro t ht
    have hat : a + t ∈ Set.Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨c, hc, hd⟩ := isPosCollinearCurve_hasDerivAt_comp hγ S.r_sm_smooth_int hat
    refine ⟨c, hc, ?_⟩
    have hshift : HasDerivAt (fun τ : ℝ => a + τ) (1 : ℝ) t := (hasDerivAt_id t).const_add a
    have hcomp := hd.comp t hshift
    rw [mul_one] at hcomp
    exact hcomp
  have hright_barrier : ∀ k : ℕ, g 0 < S.slabCut (2 * k + 1) →
      g (b - a) < S.slabCut (2 * k + 1) := by
    intro k h0
    refine w2_weak_upper_barrier_Icc (sub_nonneg.mpr hab) (S.δ_wall_bounds (2 * k + 1)).1 hg_cont ?_ h0
      (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
    intro t ht hwal
    obtain ⟨c, hc, hd⟩ := hg_deriv t ht
    have hneg := hodd k (γ (a + t)) hwal
    exact ⟨c * Y.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t)), mul_nonpos_of_nonneg_of_nonpos hc.le hneg, hd⟩
  have hleft_barrier : ∀ k : ℕ, S.slabCut (2 * k) < g 0 →
      S.slabCut (2 * k) < g (b - a) := by
    intro k h0
    have hneg_lt := w2_weak_upper_barrier_Icc (g := fun t => -g t) (L := -S.slabCut (2 * k))
      (sub_nonneg.mpr hab) (S.δ_wall_bounds (2 * k)).1 hg_cont.neg ?_ (neg_lt_neg h0)
      (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
    · linarith
    · intro t ht hwal
      obtain ⟨c, hc, hd⟩ := hg_deriv t ht
      have hwal' : |S.r_sm (γ (a + t)).1 - S.slabCut (2 * k)| ≤ S.δ_wall (2 * k) := by
        simpa [g, abs_sub_comm, sub_neg_eq_add, neg_add_eq_sub] using hwal
      have hpos := heven k (γ (a + t)) hwal'
      exact ⟨-(c * Y.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t))),
        neg_nonpos.mpr (mul_nonneg hc.le hpos), hd.neg⟩
  have hex : ∃ m : ℕ, g 0 < S.slabCut (2 * m + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (g 0)
    refine ⟨m, lt_trans hm ?_⟩
    have hI := (S.slabCut_Ioo (2 * m + 1)).1; push_cast at hI; linarith
  let m := Nat.find hex
  have hm_lt : g 0 < S.slabCut (2 * m + 1) := Nat.find_spec hex
  have hgb_lt : g (b - a) < S.slabCut (2 * m + 1) := hright_barrier m hm_lt
  have hga_eq : g 0 = S.r_sm (γ a).1 := by simp [g]
  have hgb_eq : g (b - a) = S.r_sm (γ b).1 := by simp [g, add_sub_cancel]
  rw [← hga_eq, ← hgb_eq]
  have hhi_bound : S.slabCut (2 * m + 1) < (2 * (m : ℝ) + 1) + 5 / 4 := by
    have := (S.slabCut_Ioo (2 * m + 1)).2; push_cast at this; linarith
  by_cases hm0 : m = 0
  · rw [hm0] at hhi_bound hm_lt hgb_lt
    have hlow_a : -(1 / 8 : ℝ) < g 0 := by
      rw [hga_eq]; linarith [(abs_lt.mp (S.r_sm_close (γ a).1)).1, (S.Wctrl.r (γ a).1).2]
    have hlow_b : -(1 / 8 : ℝ) < g (b - a) := by
      rw [hgb_eq]; linarith [(abs_lt.mp (S.r_sm_close (γ b).1)).1, (S.Wctrl.r (γ b).1).2]
    norm_num at hhi_bound
    rw [abs_le]; constructor <;> linarith
  · have hm1 : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.zero_lt_one
    have hge_prev : S.slabCut (2 * (m - 1) + 1) ≤ g 0 := not_lt.mp (Nat.find_min hex hm1)
    have hgt_even : S.slabCut (2 * (m - 1)) < g 0 :=
      lt_of_lt_of_le (S.slabCut_strictMono (by omega)) hge_prev
    have hgb_gt : S.slabCut (2 * (m - 1)) < g (b - a) := hleft_barrier (m - 1) hgt_even
    have hlo_bound : (2 * ((m - 1 : ℕ) : ℝ)) + 3 / 4 < S.slabCut (2 * (m - 1)) := by
      have := (S.slabCut_Ioo (2 * (m - 1))).1; push_cast at this; linarith
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (Nat.one_le_iff_ne_zero.mpr hm0)
    rw [hm_cast] at hlo_bound
    rw [abs_le]; constructor <;> linarith

/-- Unit vertical field on the open cylinder. Product-chart changes preserve the last coordinate
and the horizontal coordinates are independent of that last coordinate. -/
def w2_verticalInteriorVF : SmoothVectorField 5 (CappedInterior U) := by
  have he4_chart : ∀ (z₀ : CappedInterior U),
      ∀ y ∈ (chartAt Euc5 z₀).target,
        chartVec (chartAt Euc5 z₀)
          (fun _ : CappedInterior U => (EuclideanSpace.single (4 : Fin 5) (1 : ℝ) : Euc5)) y =
          EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
    intro z₀ y hy
    let e₀ := chartAt Euc5 z₀
    let x := e₀.symm y
    have hx : x ∈ e₀.source := e₀.map_target hy
    let ex := chartAt Euc5 x
    let v : Euc5 := EuclideanSpace.single (4 : Fin 5) (1 : ℝ)
    have htrans_deriv : fderiv ℝ (e₀ ∘ ex.symm) (ex x) v = v := by
      have hopen : IsOpen (ex.target ∩ ex.symm ⁻¹' e₀.source) :=
        ex.continuousOn_symm.isOpen_inter_preimage ex.open_target e₀.open_source
      have hmem : ex x ∈ ex.target ∩ ex.symm ⁻¹' e₀.source :=
        ⟨ex.map_source (mem_chart_source Euc5 x), by change ex.symm (ex x) ∈ e₀.source; rwa [ex.left_inv (mem_chart_source Euc5 x)]⟩
      have hline : ∀ᶠ τ in 𝓝 (0 : ℝ), (e₀ ∘ ex.symm) (ex x + τ • v) = e₀ x + τ • v := by
        have hcont : Continuous (fun τ : ℝ => ex x + τ • v) :=
          continuous_const.add (continuous_id.smul continuous_const)
        filter_upwards [hcont.continuousAt.eventually (by
          dsimp only; rw [zero_smul, add_zero]; exact hopen.mem_nhds hmem)] with τ hτ
        have h1 : (euc4ProdRealIsoEuc5.symm (ex x + τ • v)).1 =
            (euc4ProdRealIsoEuc5.symm (ex x)).1 := by
          change _ = _
          rw [map_add, map_smul, show euc4ProdRealIsoEuc5.symm v = (0, 1) from euc4ProdRealIsoEuc5_symm_e4]
          simp
        have h2 : (euc4ProdRealIsoEuc5.symm (ex x + τ • v)).2 = (x.1.1.2 : ℝ) + τ := by
          have h : (euc4ProdRealIsoEuc5.symm (ex x)).2 = (x.1.1.2 : ℝ) := by
            change (euc4ProdRealIsoEuc5.symm (mkCappedInteriorChart U (chartAt Euc4 x.1.1.1) x)).2 = _
            rw [mkCappedInteriorChart_apply, ContinuousLinearEquiv.symm_apply_apply]
          rw [map_add, map_smul, show euc4ProdRealIsoEuc5.symm v = (0,1) from euc4ProdRealIsoEuc5_symm_e4]
          simp [h]
        have hfst : (ex.symm (ex x + τ • v)).1.1.1 = x.1.1.1 := by
          change (chartAt Euc4 x.1.1.1).symm (euc4ProdRealIsoEuc5.symm (ex x + τ • v)).1 = _
          rw [h1]
          change (chartAt Euc4 x.1.1.1).symm (euc4ProdRealIsoEuc5.symm (mkCappedInteriorChart U (chartAt Euc4 x.1.1.1) x)).1 = _
          rw [mkCappedInteriorChart_apply, ContinuousLinearEquiv.symm_apply_apply]
          exact (chartAt Euc4 x.1.1.1).left_inv (mem_chart_source Euc4 x.1.1.1)
        have hsnd : (((ex.symm (ex x + τ • v)).1.1.2 : ℝ)) = (x.1.1.2 : ℝ) + τ := by
          change (((mkCappedInteriorChart U (chartAt Euc4 x.1.1.1)).symm (ex x + τ • v)).1.1.2 : ℝ) = _
          rw [mkCappedInteriorChart_symm_height U _ hτ.1]
          exact h2
        change mkCappedInteriorChart U (chartAt Euc4 z₀.1.1.1) (ex.symm (ex x + τ • v)) =
          mkCappedInteriorChart U (chartAt Euc4 z₀.1.1.1) x + τ • v
        rw [mkCappedInteriorChart_apply, mkCappedInteriorChart_apply, hfst, hsnd]
        apply euc4ProdRealIsoEuc5.symm.injective
        rw [map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply,
          ContinuousLinearEquiv.symm_apply_apply,
          show euc4ProdRealIsoEuc5.symm v = (0,1) from euc4ProdRealIsoEuc5_symm_e4]
        simp
      have hcd : ContDiffAt ℝ ∞ (e₀ ∘ ex.symm) (ex x) := by
        have h1 := (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) z₀)).contMDiffAt
          (e₀.open_source.mem_nhds (by rwa [ex.left_inv (mem_chart_source Euc5 x)] : ex.symm (ex x) ∈ e₀.source))
        have h2 := (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x)).contMDiffAt
          (ex.open_target.mem_nhds (ex.map_source (mem_chart_source Euc5 x)))
        exact (h1.comp (ex x) h2).contDiffAt
      have hline_d : HasDerivAt (fun τ : ℝ => ex x + τ • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (ex x)
      have hfd_at : HasFDerivAt (e₀ ∘ ex.symm) (fderiv ℝ (e₀ ∘ ex.symm) (ex x))
          (ex x + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact (hcd.differentiableAt (by simp)).hasFDerivAt
      have hd1 := hfd_at.comp_hasDerivAt (0 : ℝ) hline_d
      have hd2 : HasDerivAt (fun τ : ℝ => e₀ x + τ • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e₀ x)
      exact (hd1.congr_of_eventuallyEq (hline.mono fun _ h => h.symm)).unique hd2
    have hch := SmoothVectorField.chartVec_change
      (fun _ : CappedInterior U => (EuclideanSpace.single (4 : Fin 5) (1 : ℝ) : Euc5))
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) z₀)
      (ex.map_source (mem_chart_source Euc5 x)) (by change ex.symm (ex x) ∈ e₀.source; rwa [ex.left_inv (mem_chart_source Euc5 x)])
    have hself : chartVec ex (fun _ : CappedInterior U => (EuclideanSpace.single (4 : Fin 5) (1 : ℝ) : Euc5)) (ex x) =
        v := chartVec_chartAt_self_5d _ x
    rw [ex.left_inv (mem_chart_source Euc5 x), e₀.right_inv hy, hself, htrans_deriv] at hch
    exact hch
  exact
    { toFun := fun _ => EuclideanSpace.single (4 : Fin 5) (1 : ℝ)
      smooth_chartVec := fun e he y hy => by
        let x := e.symm y
        have hx : x ∈ e.source := e.map_target hy
        let e₀ := chartAt Euc5 x
        have hx₀ : x ∈ e₀.source := mem_chart_source Euc5 x
        have he₀ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x
        let V := e.target ∩ e.symm ⁻¹' e₀.source
        have hV_open : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
        have hyV : y ∈ V := ⟨hy, hx₀⟩
        have hcd_e0_e : ContDiffOn ℝ ∞ (e₀ ∘ e.symm) V :=
          ContMDiffOn.contDiffOn ((contMDiffOn_of_mem_maximalAtlas he₀).comp
            ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left) (fun _ hz => hz.2))
        have hopen_img : IsOpen (e₀ '' (e₀.source ∩ e.source)) :=
          e₀.isOpen_image_of_subset_source (e₀.open_source.inter e.open_source) inter_subset_left
        have hcd_e_e0 : ContDiffOn ℝ ∞ (e ∘ e₀.symm) (e₀ '' (e₀.source ∩ e.source)) :=
          ContMDiffOn.contDiffOn ((contMDiffOn_of_mem_maximalAtlas he).comp
            ((contMDiffOn_symm_of_mem_maximalAtlas he₀).mono fun w hw => by
              rcases hw with ⟨z, hz, rfl⟩; exact e₀.map_source hz.1)
            (fun w hw => by rcases hw with ⟨z, hz, rfl⟩; change e₀.symm (e₀ z) ∈ e.source; rw [e₀.left_inv hz.1]; exact hz.2))
        have hsm_at : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (e ∘ e₀.symm) (e₀ (e.symm w))
            (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) y :=
          (((hcd_e_e0.fderiv_of_isOpen hopen_img (by simp)).contDiffAt
            (hopen_img.mem_nhds ⟨x, ⟨hx₀, hx⟩, rfl⟩)).comp y (hcd_e0_e.contDiffAt (hV_open.mem_nhds hyV))).clm_apply
            contDiffAt_const
        refine (hsm_at.congr_of_eventuallyEq ?_).contDiffWithinAt
        filter_upwards [hV_open.mem_nhds hyV] with w hw
        have hch := SmoothVectorField.chartVec_change
          (fun _ : CappedInterior U => (EuclideanSpace.single (4 : Fin 5) (1 : ℝ) : Euc5)) he₀ he
          (e₀.map_source hw.2) (by change e₀.symm (e₀ (e.symm w)) ∈ e.source; rw [e₀.left_inv hw.2]; exact e.map_target hw.1)
        rw [e₀.left_inv hw.2, e.right_inv hw.1, he4_chart x _ (e₀.map_source hw.2)] at hch
        exact hch }



/-- The product vertical field does not change radius and strictly increases the collar height. -/
theorem w2_verticalInteriorVF_collar
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (w : CappedInterior U) (hw : w.1 ∈ C.V₀ ∪ C.V₁) :
    (w2_verticalInteriorVF : SmoothVectorField 5 (CappedInterior U)).lieDeriv
      (S.r_sm ∘ Subtype.val) w = 0 ∧
    0 < (w2_verticalInteriorVF : SmoothVectorField 5 (CappedInterior U)).lieDeriv
      (S.F_self ∘ Subtype.val) w := by
  letI := CappedExt.chartedSpace hU
  letI := CappedExt.isManifold hU
  let z := CappedExt.iotaInt U w
  have hz : z ∈ extBot S C ∪ extTop S C := by
    rcases hw with hw | hw
    · exact Or.inl (Or.inr ⟨w.2, by rwa [CappedExt.iotaIntInv_iotaInt]⟩)
    · exact Or.inr (Or.inr ⟨w.2, by rwa [CappedExt.iotaIntInv_iotaInt]⟩)
  have ht := verticalExtVF_lieDeriv_on_collar S C hz
  have hrF := contMDiff_rExt_and_FExt S C
  have htransfer {g : CappedExt U → ℝ} {f : CappedInterior U → ℝ}
      (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
      (hfun : g ∘ CappedExt.iotaInt U = f) :
      (w2_verticalInteriorVF : SmoothVectorField 5 (CappedInterior U)).lieDeriv f w =
        (verticalExtVF hU).lieDeriv g z := by
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, ℝ)) w
      ((hg z).mdifferentiableAt (by simp)) ((CappedExt.contMDiff_iotaInt hU w).mdifferentiableAt (by simp))
    rw [hfun, CappedExt.mfderiv_iotaInt_eq_id hU w] at hcomp
    change mfderivReal 5 f w (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) =
      mfderivReal 5 g z (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))
    exact congrArg (fun L => (L (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) : ℝ)) hcomp
  rw [htransfer (f := S.r_sm ∘ Subtype.val) hrF.1 (funext (rExt_iotaInt S)),
    htransfer (f := S.F_self ∘ Subtype.val) hrF.2 (funext (FExt_iotaInt S C))]
  refine ⟨ht.1, ?_⟩
  rw [ht.2]
  linarith [collarOsc_deriv_t_ge z.val_snd_gt z.val_snd_lt (C.hβ_bound (rExt S z))]

/-- Shrinking boundary collars and making the ascent field exactly unit vertical there
does not change the height, critical points, radius, or controlled maps. The original
alternating signs may become non-strict, but uniform spread survives by the wall-band lemma. -/
theorem exists_w2_verticalized_boundedSpread_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D S'),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.F_self = S.F_self ∧ S'.critIdx = S.critIdx ∧
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ →
        tangentSpaceCastModel (𝓘(ℝ, Euc5)) w (S'.X_self.toFun w) =
          EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) ∧
      (∀ w : CappedInterior U, w.1 ∉ C.V₀ ∪ C.V₁ → S'.X_self.toFun w = S.X_self.toFun w) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
        ∃ V : Set (CappedInterior U), IsOpen V ∧ w ∈ V ∧
          ∀ x ∈ V, S'.X_self.toFun x = S.X_self.toFun x) := by
  classical
  letI := cappedChartedSpace hU
  letI := isManifold_cappedCylinder hU
  letI := sigmaCompactSpace_cappedCylinder hU
  let B := Set.range (cappedBottom U) ∪ Set.range (cappedTop U)
  have hB : IsClosed B := (isClosed_range_cappedBottom U).union (isClosed_range_cappedTop U)
  let cov : Bool → Set (CappedCylinder U) := fun b => if b then C.V₀ ∪ C.V₁ else Bᶜ
  have hcov_open (b : Bool) : IsOpen (cov b) := by
    cases b
    · exact hB.isOpen_compl
    · exact C.hV₀_open.union C.hV₁_open
  have hcov_univ : (Set.univ : Set (CappedCylinder U)) ⊆ ⋃ b, cov b := by
    intro w _
    by_cases hw : w ∈ B
    · refine mem_iUnion.mpr ⟨true, ?_⟩
      rcases hw with hw | hw
      · exact Or.inl (C.hM₀_V₀ hw)
      · exact Or.inr (C.hM₁_V₁ hw)
    · exact mem_iUnion.mpr ⟨false, hw⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) isClosed_univ cov hcov_open hcov_univ
  let ρ : CappedInterior U → ℝ := fun w => φ true w.1
  have hρsm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ :=
    (φ true).contMDiff.comp (contMDiff_cappedInterior_val hU)
  have hsum (w : CappedCylinder U) : φ false w + φ true w = 1 := by
    have h := φ.sum_eq_one (mem_univ w)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h
    linarith
  have hρrng (w : CappedInterior U) : ρ w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨φ.nonneg true w.1, by linarith [hsum w.1, φ.nonneg false w.1]⟩
  have hρzero (w : CappedInterior U) (hw : w.1 ∉ tsupport (φ true)) : ρ w = 0 := by
    change φ true w.1 = 0
    exact image_eq_zero_of_notMem_tsupport hw
  have hρcol (w : CappedInterior U) (hw : ρ w ≠ 0) : w.1 ∈ C.V₀ ∪ C.V₁ :=
    hφ true (subset_tsupport _ hw)
  let V := (tsupport (φ false))ᶜ
  have hVo : IsOpen V := (isClosed_tsupport _).isOpen_compl
  have hBsub : B ⊆ V := fun _ hw hbad => hφ false hbad hw
  have hρone (w : CappedInterior U) (hw : w.1 ∈ V) : ρ w = 1 := by
    have h0 : φ false w.1 = 0 := image_eq_zero_of_notMem_tsupport hw
    change φ true w.1 = 1
    linarith [hsum w.1]
  let X := S.X_self
  let vert : SmoothVectorField 5 (CappedInterior U) := w2_verticalInteriorVF
  let Y := (X.smul (fun w => 1 - ρ w) (contMDiff_const.sub hρsm)).add (vert.smul ρ hρsm)
  have hlie (f : CappedInterior U → ℝ) (w : CappedInterior U) :
      Y.lieDeriv f w = (1 - ρ w) * X.lieDeriv f w + ρ w * vert.lieDeriv f w := by
    simp only [Y, SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]
  have hYeq (w : CappedInterior U) (hw : ρ w = 0) : Y.toFun w = X.toFun w := by
    change (1 - ρ w) • X.toFun w + ρ w • vert.toFun w = _
    rw [hw, sub_zero, one_smul, zero_smul, add_zero]
  have hYvert (w : CappedInterior U) (hw : ρ w = 1) : Y.toFun w = vert.toFun w := by
    change (1 - ρ w) • X.toFun w + ρ w • vert.toFun w = _
    rw [hw, sub_self, zero_smul, one_smul, zero_add]
  have hYradius (w : CappedInterior U) :
      Y.lieDeriv (S.r_sm ∘ Subtype.val) w = (1 - ρ w) * X.lieDeriv (S.r_sm ∘ Subtype.val) w := by
    rw [hlie]
    by_cases h0 : ρ w = 0
    · rw [h0, zero_mul, add_zero]
    · rw [(w2_verticalInteriorVF_collar S C w (hρcol w h0)).1, mul_zero, add_zero]
  have heven (k : ℕ) (w : CappedInterior U)
      (hw : |S.r_sm w.1 - S.slabCut (2 * k)| ≤ S.δ_wall (2 * k)) :
      0 ≤ Y.lieDeriv (S.r_sm ∘ Subtype.val) w := by
    rw [hYradius]
    exact mul_nonneg (sub_nonneg.mpr (hρrng w).2) (S.X_self_walls.1 k w hw).le
  have hodd (k : ℕ) (w : CappedInterior U)
      (hw : |S.r_sm w.1 - S.slabCut (2 * k + 1)| ≤ S.δ_wall (2 * k + 1)) :
      Y.lieDeriv (S.r_sm ∘ Subtype.val) w ≤ 0 := by
    rw [hYradius]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hρrng w).2) (S.X_self_walls.2 k w hw).le
  have hYnn (w : CappedInterior U) : 0 ≤ Y.lieDeriv (S.F_self ∘ Subtype.val) w := by
    by_cases h0 : ρ w = 0
    · simpa only [hlie, h0, sub_zero, one_mul, zero_mul, add_zero] using S.X_self_nn w
    · rw [hlie]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hρrng w).2) (S.X_self_nn w))
        (mul_nonneg (hρrng w).1 (w2_verticalInteriorVF_collar S C w (hρcol w h0)).2.le)
  have hYpos (w : CappedInterior U) :
      0 < Y.lieDeriv (S.F_self ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
    constructor
    · exact not_isCriticalPt_of_lieDeriv_pos
    · intro hc
      by_cases h0 : ρ w = 0
      · simpa only [hlie, h0, sub_zero, one_mul, zero_mul, add_zero] using (S.X_self_pos w).mpr hc
      · rw [hlie]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hρrng w).2) (S.X_self_nn w))
          (mul_pos (lt_of_le_of_ne (hρrng w).1 (Ne.symm h0)) (w2_verticalInteriorVF_collar S C w (hρcol w h0)).2)
  let S' : BoundedSpreadMorseStructure5D hU D eU δ :=
    { S.toBoundedSpread with
      X_self := Y
      X_self_nn := hYnn
      X_self_pos := hYpos
      X_self_spread := fun _ _ hab _ hγ => w2_weak_wall_spread_le_four S Y heven hodd hab hγ }
  let C' : BoundedSpreadBoundaryCollar5D S' :=
    { V₀ := C.V₀ ∩ V
      V₁ := C.V₁ ∩ V
      β := C.β
      hV₀_open := C.hV₀_open.inter hVo
      hV₁_open := C.hV₁_open.inter hVo
      hV₀₁_disj := C.hV₀₁_disj.mono inter_subset_left inter_subset_left
      hM₀_V₀ := fun w hw => ⟨C.hM₀_V₀ hw, hBsub (Or.inl hw)⟩
      hM₁_V₁ := fun w hw => ⟨C.hM₁_V₁ hw, hBsub (Or.inr hw)⟩
      hV₁_sub := inter_subset_left.trans C.hV₁_sub
      hβ_sm := C.hβ_sm
      hβ_bound := C.hβ_bound
      hF_collar := fun w hw => C.hF_collar w (union_subset_union inter_subset_left inter_subset_left hw)
      hr_bot_indep := fun w hw => C.hr_bot_indep w hw.1
      hr_top_indep := fun w hw hu => C.hr_top_indep w hw.1 hu
      hr_bot_sm := C.hr_bot_sm
      hr_top_sm := C.hr_top_sm }
  refine ⟨S', C', rfl, rfl, rfl, rfl, inter_subset_left, inter_subset_left, ?_, ?_, ?_⟩
  · intro w hw
    have h1 : ρ w = 1 := hρone w (union_subset_union (inter_subset_right : C.V₀ ∩ V ⊆ V)
      (inter_subset_right : C.V₁ ∩ V ⊆ V) hw |> fun h => h.elim id id)
    change tangentSpaceCastModel (𝓘(ℝ, Euc5)) w (Y.toFun w) = _
    rw [hYvert w h1]
    rfl
  · intro w hw
    exact hYeq w (by by_contra h; exact hw (hρcol w h))
  · intro w hw
    have hnot : w.1 ∉ tsupport (φ true) := by
      intro h
      exact (not_isCriticalPt_of_lieDeriv_pos (w2_verticalInteriorVF_collar S C w (hφ true h)).2) hw
    let N : Set (CappedInterior U) := Subtype.val ⁻¹' (tsupport (φ true))ᶜ
    exact ⟨N, (isClosed_tsupport _).isOpen_compl.preimage continuous_subtype_val, hnot,
      fun x hx => hYeq x (hρzero x hx)⟩

#print axioms w2_weak_wall_spread_le_four
#print axioms w2_verticalInteriorVF_collar
#print axioms exists_w2_verticalized_boundedSpread_5d

end Poincare4DModern.Outer
