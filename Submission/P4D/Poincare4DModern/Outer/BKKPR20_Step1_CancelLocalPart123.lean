import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancelFull5D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR20 Step 1 — Local & Simultaneous 5D Milnor Handle Cancellation (`Part 4B`)

Builds the complete local and simultaneous Milnor `(k, k + 1)` handle cancellation theorems on any
smooth 5-manifold `M` for ALL indices `k : Fin 5` (including `k = 0`):

1. **Part 1 (`exists_time_dep_flow_euc4` + Gronwall invariances)**:
   Global ODE solutions on `[0, 1]` for compactly supported time-dependent `C^∞` vector fields on
   `Euc4`, preserving `{projV4 k = 0}`, `{projU4 k = 0}`, and `{w ≠ 0}`.
2. **Part 2 (`exists_reparam_integral_curve_pos_scale`)**:
   Exact orbit-image preservation under positive smooth scalar rescaling `Y = α • X`.
3. **Part 3 (`trace_backward_Ws_q_5d`, `trace_forward_Kstr_to_tau0_5d`)**:
   Proves `W^u_{X_str}(p) ∩ W^s_{X_str}(q) ∩ W₀ = γ₀` across all 4 straightening bands of
   `FourBandStraightenData` / `FourBandBackData`, and traces every point of `K_str` forward to
   the `τ = 0` exit cross-section.
4. **Part 4 (`exists_local_milnor_cancellation_5d`, `exists_local_milnor_cancellation_unaligned_5d`)**:
   Installs `modelCancelVF` in `ψ_ch`, verifies forward/backward transiting of every `x ∈ K_mod`,
   and reconstructs the zero-free cobordism height `F_new` via `exists_zeroFree_height_of_transiting_vf_5d`.
5. **Part 5 (`exists_simultaneous_milnor_cancellation_5d`)**:
   Locally finite pairwise-disjoint simultaneous cancellation over an arbitrary index type `ι`.
-/

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc4 := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

lemma mfderiv_model_eq_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x = fderiv ℝ f x := by
  by_cases h : DifferentiableAt ℝ f x
  · have hm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x := mdifferentiableAt_iff_differentiableAt.mpr h
    ext v
    simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
    rfl
  · have hm : ¬ MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x :=
      fun h' => h (mdifferentiableAt_iff_differentiableAt.mp h')
    simp [mfderiv, hm, fderiv_zero_of_not_differentiableAt h]
    rfl

lemma lieDeriv_chart_src {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (X : SmoothVectorField 5 M) {f : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f)
    {e : OpenPartialHomeomorph M Euc5}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {x : M} (hx : x ∈ e.source) :
    X.lieDeriv f x = fderiv ℝ (f ∘ e.symm) (e x) (chartVec e X.toFun (e x)) := by
  have h := X.lieDeriv_chart hf he (e.map_source hx)
  rwa [e.left_inv hx] at h

lemma morseQuad_eq_sum_ite (m n : ℕ) (x : Euc n) :
    morseQuad m n x = ∑ i : Fin n, if i.1 < m then -(x i) ^ 2 else (x i) ^ 2 := by
  unfold morseQuad
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.1 < m
  · have hnot : ¬ (m ≤ i.1) := not_le.mpr h
    simp [h, hnot]
  · have hge : m ≤ i.1 := not_lt.mp h
    simp [h, hge]

lemma insertCoord_apply_ne (k : Fin 5) {i : Fin 5} (hik : i ≠ k) {s : ℝ} :
    insertCoord k (0, s) i = 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
  rw [insertCoord_apply_succAbove]; rfl

lemma γqMap_joinLastEuc (k : Fin 5) (s_q : ℝ) (w : Euc4) (τ : ℝ) :
    γqMap k s_q (joinLastEuc 4 (w, τ)) = insertCoord k (expScale4 k τ w, s_q * Real.exp (-2 * τ)) := by
  unfold γqMap; rw [splitLastEuc_joinLastEuc]

lemma norm_sq_add_projU4_projV4 (k : Fin 5) (w : Euc4) :
    ‖w‖ ^ 2 = ‖projU4 k w‖ ^ 2 + ‖projV4 k w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [projU4_apply, projV4_apply]
  by_cases h : i.1 < k.1 <;> simp [h]

lemma is_const_Icc_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f 0 t)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : f x = f y := by
  have hIoo_const : ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, f u = f v := fun u hu v hv =>
    (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [fderivWithin_of_isOpen isOpen_Ioo ht, (hd t ht).hasFDerivAt.fderiv]
        ext; simp)
      hu hv
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hcl : IsClosed {t ∈ Set.Icc a b | f t = f m} :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsub : closure (Set.Ioo a b) ⊆ {t ∈ Set.Icc a b | f t = f m} :=
    closure_minimal (fun t ht => ⟨⟨ht.1.le, ht.2.le⟩, hIoo_const t ht m hm⟩) hcl
  rw [closure_Ioo hab.ne] at hsub
  exact (hsub hx).2.trans (hsub hy).2.symm

lemma eventually_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' x : ℝ}
    (hd : HasDerivAt f f' x) (hf' : f' < 0) : ∀ᶠ t in 𝓝[>] x, f t < f x := by
  have h1 : Filter.Tendsto (slope f x) (𝓝[>] x) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono x fun _ h => ne_of_gt h)
  filter_upwards [h1.eventually (Iio_mem_nhds hf'), self_mem_nhdsWithin] with t ht hgt
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul] at ht
  linarith

lemma eventually_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' x : ℝ}
    (hd : HasDerivAt f f' x) (hf' : f' < 0) : ∀ᶠ t in 𝓝[<] x, f x < f t := by
  have h1 : Filter.Tendsto (slope f x) (𝓝[<] x) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono x fun _ h => ne_of_lt h)
  filter_upwards [h1.eventually (Iio_mem_nhds hf'), self_mem_nhdsWithin] with t ht hlt
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hlt), zero_mul] at ht
  linarith

/-! ## Part 1 — Compactly Supported Time-Dependent ODE Flows on `Euc4` & Invariances -/

section Part1TimeDepODE

/-- Global `C^∞` integral curve on `[0, 1]` through any `(s₀, w₀) ∈ [0, 1] × closedBall 0 R` for
a compactly supported time-dependent vector field `V : ℝ × Euc4 → Euc4`, staying inside
`closedBall 0 R` for all `s ∈ [0, 1]`. -/
lemma exists_time_dep_flow_euc4
    {V : ℝ × Euc4 → Euc4} {R : ℝ} (hR : 0 < R)
    (hV_sm : ContDiff ℝ ∞ V)
    (hV_space : ∀ s w, R ≤ ‖w‖ → V (s, w) = 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    {w₀ : Euc4} (hw₀ : ‖w₀‖ ≤ R) :
    ∃ γ : ℝ → Euc4,
      γ s₀ = w₀ ∧
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ ≤ R) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (V (s, γ s)) s) := by
  classical
  -- Cutoff `χ_t(s) = 1` on `|s| ≤ 2`, `0` on `|s| ≥ 3`; `χ_x(w) = 1` on `‖w‖ ≤ R + 1`, `0` on `‖w‖ ≥ R + 2`.
  let χ_t : ℝ → ℝ := fun s => cancelBoxCut (4 : ℝ) (9 : ℝ) (s ^ 2)
  let χ_x : Euc4 → ℝ := fun w => cancelBoxCut ((R + 1) ^ 2) ((R + 2) ^ 2) (‖w‖ ^ 2)
  have hχt_sm : ContDiff ℝ ∞ χ_t := (contDiff_cancelBoxCut 4 9).comp (contDiff_id.pow 2)
  have hχx_sm : ContDiff ℝ ∞ χ_x := by
    have hsq : ContDiff ℝ ∞ (fun w : Euc4 => ‖w‖ ^ 2) := by
      have hEq : (fun w : Euc4 => ‖w‖ ^ 2) = fun w => ∑ i : Fin 4, (w i) ^ 2 := by
        funext w; rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [hEq]; exact ContDiff.sum fun i _ => (EuclideanSpace.proj i : Euc4 →L[ℝ] ℝ).contDiff.pow 2
    exact (contDiff_cancelBoxCut _ _).comp hsq
  let Y_vec : Euc5 → Euc5 := fun z =>
    let p := splitLastEuc 4 z
    joinLastEuc 4 (χ_t p.2 • V (p.2, p.1), χ_x p.1 * χ_t p.2)
  have hYvec_sm : ContDiff ℝ ∞ Y_vec := by
    have hp1 : ContDiff ℝ ∞ (fun z : Euc5 => (splitLastEuc 4 z).1) := contDiff_fst.comp (splitLastEuc 4).contDiff
    have hp2 : ContDiff ℝ ∞ (fun z : Euc5 => (splitLastEuc 4 z).2) := contDiff_snd.comp (splitLastEuc 4).contDiff
    exact (joinLastEuc 4).contDiff.comp
      (((hχt_sm.comp hp2).smul (hV_sm.comp (hp2.prodMk hp1))).prodMk ((hχx_sm.comp hp1).mul (hχt_sm.comp hp2)))
  let Y : SmoothVectorField 5 Euc5 :=
    { toFun := fun z => Y_vec z
      smooth_chartVec := fun e he => by
        have he_sm : ContDiffOn ℝ ∞ e e.source :=
          (contMDiffOn_of_mem_maximalAtlas he).contDiffOn
        have hes_sm : ContDiffOn ℝ ∞ e.symm e.target :=
          (contMDiffOn_symm_of_mem_maximalAtlas he).contDiffOn
        have hfd_sm : ContDiffOn ℝ ∞ (fun z => fderiv ℝ e (e.symm z)) e.target :=
          (he_sm.fderiv_of_isOpen e.open_source (by simp)).comp hes_sm e.mapsTo_symm
        have hcomp : ContDiffOn ℝ ∞ (fun z => fderiv ℝ e (e.symm z) (Y_vec (e.symm z))) e.target :=
          hfd_sm.clm_apply (hYvec_sm.contDiffOn.comp hes_sm (Set.mapsTo_univ _ _))
        exact hcomp.congr fun z hz => by
          change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm z) (Y_vec (e.symm z)) = _
          rw [mfderiv_model_eq_fderiv]; rfl }
  let K_Y : Set Euc5 := joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) (R + 2) ×ˢ Set.Icc (-3 : ℝ) 3)
  have hKY_cpt : IsCompact K_Y :=
    ((isCompact_closedBall (0 : Euc4) (R + 2)).prod isCompact_Icc).image (joinLastEuc 4).continuous
  have hY_van : ∀ z ∉ K_Y, Y.toFun z = 0 := by
    intro z hz
    change joinLastEuc 4 (χ_t (splitLastEuc 4 z).2 • V ((splitLastEuc 4 z).2, (splitLastEuc 4 z).1),
      χ_x (splitLastEuc 4 z).1 * χ_t (splitLastEuc 4 z).2) = 0
    have hnot : ¬ (‖(splitLastEuc 4 z).1‖ ≤ R + 2 ∧ |(splitLastEuc 4 z).2| ≤ 3) := by
      rintro ⟨h1, h2⟩
      exact hz ⟨splitLastEuc 4 z, ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h1, abs_le.mp h2⟩,
        joinLastEuc_splitLastEuc 4 z⟩
    by_cases ht : |(splitLastEuc 4 z).2| ≤ 3
    · have hw : R + 2 < ‖(splitLastEuc 4 z).1‖ := lt_of_not_ge fun h => hnot ⟨h, ht⟩
      have hV0 : V ((splitLastEuc 4 z).2, (splitLastEuc 4 z).1) = 0 := hV_space _ _ (by linarith only [hw])
      have hχx0 : χ_x (splitLastEuc 4 z).1 = 0 :=
        cancelBoxCut_zero_of_ge (by nlinarith only [hR]) (pow_le_pow_left₀ (by positivity) hw.le 2)
      rw [hV0, smul_zero, hχx0, zero_mul]
      exact map_zero (joinLastEuc 4)
    · push Not at ht
      have hχt0 : χ_t (splitLastEuc 4 z).2 = 0 :=
        cancelBoxCut_zero_of_ge (by norm_num) (by
          have hsq : (3 : ℝ) ^ 2 ≤ |(splitLastEuc 4 z).2| ^ 2 := pow_le_pow_left₀ (by norm_num) ht.le 2
          rw [sq_abs] at hsq; linarith only [hsq])
      rw [hχt0, zero_smul, mul_zero]
      exact map_zero (joinLastEuc 4)
  obtain ⟨Ψ, hΨ0, _, _, hΨ_sm, hΨ_curve, _⟩ :=
    SmoothVectorField.exists_global_smooth_flow_compact_support Y hKY_cpt hY_van
  let c : ℝ → Euc5 := fun s => Ψ (s - s₀) (joinLastEuc 4 (w₀, s₀))
  let γ : ℝ → Euc4 := fun s => (splitLastEuc 4 (c s)).1
  let τ : ℝ → ℝ := fun s => (splitLastEuc 4 (c s)).2
  have hc_deriv : ∀ s : ℝ, HasDerivAt c (Y_vec (c s)) s := fun s => by
    have he_ma : OpenPartialHomeomorph.refl Euc5 ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ Euc5 :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (0 : Euc5)
    have hd := (hΨ_curve (joinLastEuc 4 (w₀, s₀))).2 (s - s₀) trivial (OpenPartialHomeomorph.refl Euc5) he_ma trivial
    have hcv : chartVec (OpenPartialHomeomorph.refl Euc5) Y.toFun (c s) = Y_vec (c s) := by
      dsimp only [chartVec]
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) id (c s) (Y_vec (c s)) = Y_vec (c s)
      rw [mfderiv_id]; rfl
    change HasDerivAt (fun t => Ψ t (joinLastEuc 4 (w₀, s₀))) (chartVec (OpenPartialHomeomorph.refl Euc5) Y.toFun (c s)) (s - s₀) at hd
    rw [hcv] at hd
    have hcomp := hd.scomp s ((hasDerivAt_id s).sub_const s₀)
    exact hcomp.congr_deriv (one_smul ℝ _)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (χ_t (τ s) • V (τ s, γ s)) s := fun s => by
    have hd := (ContinuousLinearMap.fst ℝ Euc4 ℝ).hasFDerivAt.comp_hasDerivAt s
      ((splitLastEuc 4).hasFDerivAt.comp_hasDerivAt s (hc_deriv s))
    exact hd.congr_deriv (by
      change (splitLastEuc 4 (joinLastEuc 4 (χ_t (τ s) • V (τ s, γ s), χ_x (γ s) * χ_t (τ s)))).1 = _
      rw [splitLastEuc_joinLastEuc])
  have hτ_deriv : ∀ s : ℝ, HasDerivAt τ (χ_x (γ s) * χ_t (τ s)) s := fun s => by
    have hd := (ContinuousLinearMap.snd ℝ Euc4 ℝ).hasFDerivAt.comp_hasDerivAt s
      ((splitLastEuc 4).hasFDerivAt.comp_hasDerivAt s (hc_deriv s))
    exact hd.congr_deriv (by
      change (splitLastEuc 4 (joinLastEuc 4 (χ_t (τ s) • V (τ s, γ s), χ_x (γ s) * χ_t (τ s)))).2 = _
      rw [splitLastEuc_joinLastEuc])
  have hγ_s₀ : γ s₀ = w₀ := by
    change (splitLastEuc 4 (Ψ (s₀ - s₀) (joinLastEuc 4 (w₀, s₀)))).1 = w₀
    rw [sub_self, hΨ0, splitLastEuc_joinLastEuc]
  have hτ_s₀ : τ s₀ = s₀ := by
    change (splitLastEuc 4 (Ψ (s₀ - s₀) (joinLastEuc 4 (w₀, s₀)))).2 = s₀
    rw [sub_self, hΨ0, splitLastEuc_joinLastEuc]
  have hγ_cont : Continuous γ := (continuous_fst.comp (splitLastEuc 4).continuous).comp
    (hΨ_sm.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const))
  have hτ_cont : Continuous τ := (continuous_snd.comp (splitLastEuc 4).continuous).comp
    (hΨ_sm.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const))
  -- Step 1: `‖γ s‖ ≤ R` for ALL `s : ℝ` (since `V = 0` wherever `‖w‖ ≥ R`)!
  have hγ_le_R : ∀ s : ℝ, ‖γ s‖ ≤ R := by
    intro s
    by_contra hgt; push Not at hgt
    rcases lt_or_ge s₀ s with hlt | hge
    · let S : Set ℝ := {u ∈ Set.Icc s₀ s | ‖γ u‖ ≤ R}
      have hS_ne : S.Nonempty := ⟨s₀, ⟨le_rfl, hlt.le⟩, by rwa [hγ_s₀]⟩
      have hS_bdd : BddAbove S := ⟨s, fun u hu => hu.1.2⟩
      have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_le (continuous_norm.comp hγ_cont) continuous_const)
      let a : ℝ := sSup S
      have ha_mem : a ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
      have ha_lt : a < s := lt_of_le_of_ne ha_mem.1.2 fun hEq => by linarith only [hEq ▸ ha_mem.2, hgt]
      have hgt_open : ∀ u ∈ Set.Ioo a s, R < ‖γ u‖ := fun u hu => by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨ha_mem.1.1.trans hu.1.le, hu.2.le⟩, hle⟩) hu.1
      have hconst := is_const_Icc_of_hasDerivAt_zero ha_lt
        (fun u _ => (hγ_deriv u).continuousAt.continuousWithinAt)
        (fun u hu => by
          have hd := hγ_deriv u
          rwa [hV_space _ _ (hgt_open u hu).le, smul_zero] at hd)
        ⟨le_rfl, ha_lt.le⟩ ⟨ha_lt.le, le_rfl⟩
      linarith only [hconst ▸ ha_mem.2, hgt]
    · have hlt : s < s₀ := lt_of_le_of_ne hge fun hEq => by linarith only [hEq ▸ hγ_s₀ ▸ hw₀, hgt]
      let S : Set ℝ := {u ∈ Set.Icc s s₀ | ‖γ u‖ ≤ R}
      have hS_ne : S.Nonempty := ⟨s₀, ⟨hlt.le, le_rfl⟩, by rwa [hγ_s₀]⟩
      have hS_bdd : BddBelow S := ⟨s, fun u hu => hu.1.1⟩
      have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_le (continuous_norm.comp hγ_cont) continuous_const)
      let a : ℝ := sInf S
      have ha_mem : a ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
      have ha_gt : s < a := lt_of_le_of_ne ha_mem.1.1 fun hEq => by linarith only [hEq ▸ ha_mem.2, hgt]
      have hgt_open : ∀ u ∈ Set.Ioo s a, R < ‖γ u‖ := fun u hu => by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hu.1.le, hu.2.le.trans ha_mem.1.2⟩, hle⟩) hu.2
      have hconst := is_const_Icc_of_hasDerivAt_zero ha_gt
        (fun u _ => (hγ_deriv u).continuousAt.continuousWithinAt)
        (fun u hu => by
          have hd := hγ_deriv u
          rwa [hV_space _ _ (hgt_open u hu).le, smul_zero] at hd)
        ⟨le_rfl, ha_gt.le⟩ ⟨ha_gt.le, le_rfl⟩
      linarith only [hconst ▸ ha_mem.2, hgt]
  -- Step 2: `χ_x (γ s) = 1` for ALL `s`, hence `τ s = s` on `[0, 1]`!
  have hχx_one : ∀ s : ℝ, χ_x (γ s) = 1 := fun s =>
    cancelBoxCut_one_of_le (by nlinarith only [hR]) (pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hγ_le_R s]) 2)
  have hτ_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, τ s = s := by
    have hle2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |τ s| ≤ 2 := by
      intro s hs
      by_contra hgt; push Not at hgt
      rcases lt_or_ge s₀ s with hlt | hge
      · let S : Set ℝ := {u ∈ Set.Icc s₀ s | 2 ≤ |τ u|}
        have hS_ne : S.Nonempty := ⟨s, ⟨hlt.le, le_rfl⟩, hgt.le⟩
        have hS_bdd : BddBelow S := ⟨s₀, fun u hu => hu.1.1⟩
        have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const (continuous_abs.comp hτ_cont))
        let a : ℝ := sInf S
        have ha_mem : a ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
        have ha_gt : s₀ < a := lt_of_le_of_ne ha_mem.1.1 fun hEq => by
          have h1 : |τ s₀| ≤ 1 := by rw [hτ_s₀, abs_of_nonneg hs₀.1]; exact hs₀.2
          linarith only [hEq ▸ ha_mem.2, h1]
        have hlt2 : ∀ u ∈ Set.Ioo s₀ a, |τ u| ≤ 2 := fun u hu => by
          by_contra h2; push Not at h2
          exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hu.1.le, hu.2.le.trans ha_mem.1.2⟩, h2.le⟩) hu.2
        have hconst := is_const_Icc_of_hasDerivAt_zero (f := fun u => τ u - u) ha_gt
          (fun u _ => (hτ_cont.sub continuous_id).continuousAt.continuousWithinAt)
          (fun u hu => by
            have h1 := (hτ_deriv u).sub (hasDerivAt_id u)
            rw [hχx_one u, one_mul] at h1
            dsimp only [χ_t] at h1
            rwa [cancelBoxCut_one_of_le (by norm_num) (by
              have := pow_le_pow_left₀ (abs_nonneg _) (hlt2 u hu) 2; rw [sq_abs] at this; linarith only [this]), sub_self] at h1)
          ⟨le_rfl, ha_gt.le⟩ ⟨ha_gt.le, le_rfl⟩
        have hτa : τ a = a := by linarith only [hconst, hτ_s₀]
        have ha1 : |a| ≤ 1 := by rw [abs_of_nonneg (hs₀.1.trans ha_mem.1.1)]; exact ha_mem.1.2.trans hs.2
        linarith only [hτa ▸ ha_mem.2, ha1]
      · have hlt : s < s₀ := lt_of_le_of_ne hge fun hEq => by
          have h1 : |τ s₀| ≤ 1 := by rw [hτ_s₀, abs_of_nonneg hs₀.1]; exact hs₀.2
          linarith only [hEq ▸ hgt, h1]
        let S : Set ℝ := {u ∈ Set.Icc s s₀ | 2 ≤ |τ u|}
        have hS_ne : S.Nonempty := ⟨s, ⟨le_rfl, hlt.le⟩, hgt.le⟩
        have hS_bdd : BddAbove S := ⟨s₀, fun u hu => hu.1.2⟩
        have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const (continuous_abs.comp hτ_cont))
        let a : ℝ := sSup S
        have ha_mem : a ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
        have ha_lt : a < s₀ := lt_of_le_of_ne ha_mem.1.2 fun hEq => by
          have h1 : |τ s₀| ≤ 1 := by rw [hτ_s₀, abs_of_nonneg hs₀.1]; exact hs₀.2
          linarith only [hEq ▸ ha_mem.2, h1]
        have hlt2 : ∀ u ∈ Set.Ioo a s₀, |τ u| ≤ 2 := fun u hu => by
          by_contra h2; push Not at h2
          exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨ha_mem.1.1.trans hu.1.le, hu.2.le⟩, h2.le⟩) hu.1
        have hconst := is_const_Icc_of_hasDerivAt_zero (f := fun u => τ u - u) ha_lt
          (fun u _ => (hτ_cont.sub continuous_id).continuousAt.continuousWithinAt)
          (fun u hu => by
            have h1 := (hτ_deriv u).sub (hasDerivAt_id u)
            rw [hχx_one u, one_mul] at h1
            dsimp only [χ_t] at h1
            rwa [cancelBoxCut_one_of_le (by norm_num) (by
              have := pow_le_pow_left₀ (abs_nonneg _) (hlt2 u hu) 2; rw [sq_abs] at this; linarith only [this]), sub_self] at h1)
          ⟨le_rfl, ha_lt.le⟩ ⟨ha_lt.le, le_rfl⟩
        have hτa : τ a = a := by linarith only [hconst, hτ_s₀]
        have ha1 : |a| ≤ 1 := by rw [abs_of_nonneg (hs.1.trans ha_mem.1.1)]; exact ha_mem.1.2.trans hs₀.2
        linarith only [hτa ▸ ha_mem.2, ha1]
    intro s hs
    have hconst := is_const_Icc_of_hasDerivAt_zero (f := fun u => τ u - u) (zero_lt_one : (0 : ℝ) < 1)
      (fun u _ => (hτ_cont.sub continuous_id).continuousAt.continuousWithinAt)
      (fun u hu => by
        have h1 := (hτ_deriv u).sub (hasDerivAt_id u)
        rw [hχx_one u, one_mul] at h1
        dsimp only [χ_t] at h1
        rwa [cancelBoxCut_one_of_le (by norm_num) (by
          have := pow_le_pow_left₀ (abs_nonneg _) (hle2 u ⟨hu.1.le, hu.2.le⟩) 2; rw [sq_abs] at this; linarith only [this]), sub_self] at h1)
      hs hs₀
    linarith only [hconst, hτ_s₀]
  refine ⟨γ, hγ_s₀, hγ_cont.continuousOn, fun s _ => hγ_le_R s, fun s hs => ?_⟩
  have hd := hγ_deriv s
  rw [hτ_eq s hs] at hd
  dsimp only [χ_t] at hd
  rw [cancelBoxCut_one_of_le (by norm_num) (by nlinarith only [hs.1, hs.2]), one_smul] at hd
  exact hd

/-- Vertical invariance: if `projV4 k (V (s, w)) = 0` everywhere, then `projV4 k (γ s)` is constant on `[0, 1]`. -/
lemma time_dep_ode_presV {k : Fin 5} {V : ℝ × Euc4 → Euc4} {γ : ℝ → Euc4}
    (hV_presV : ∀ s w, projV4 k (V (s, w)) = 0)
    (hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (V (s, γ s)) s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    projV4 k (γ s) = projV4 k (γ 0) :=
  is_const_Icc_of_hasDerivAt_zero (zero_lt_one : (0 : ℝ) < 1)
    (fun t ht => ((projV4 k).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)).continuousAt.continuousWithinAt)
    (fun t ht => by
      have hd := (projV4 k).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ⟨ht.1.le, ht.2.le⟩)
      rwa [hV_presV] at hd)
    hs ⟨le_rfl, zero_le_one⟩

/-- Gronwall invariance for a linear projection `P : Euc4 →L[ℝ] Euc4` along `γ'(s) = V (s, γ s)` on `[0, 1]`:
if `P (V (s, w)) = 0` whenever `P w = 0` (with `V` smooth and `‖γ s‖ ≤ R`), then `P (γ 0) = 0 → P (γ 1) = 0`
(and by reversing time, `P (γ 1) = 0 → P (γ 0) = 0` too!). -/
lemma time_dep_ode_pres_proj_fwd {V : ℝ × Euc4 → Euc4} {R : ℝ} (hR : 0 < R)
    (hV_sm : ContDiff ℝ ∞ V) (P : Euc4 →L[ℝ] Euc4) (hP_idem : ∀ w, P (P w) = P w)
    (hV_pres : ∀ s w, P w = 0 → P (V (s, w)) = 0)
    {γ : ℝ → Euc4}
    (hγ_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ ≤ R)
    (hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (V (s, γ s)) s)
    (h0 : P (γ 0) = 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, P (γ s) = 0 := by
  classical
  -- Uniform Lipschitz constant `L ≥ 0` of `w ↦ P (V (s, w))` on `[0, 1] × closedBall 0 (R + ‖P‖ * R + 1)`.
  let R_big : ℝ := R + ‖P‖ * R + 1
  have hRbig_pos : 0 < R_big := by positivity
  let f : ℝ × Euc4 → Euc4 := fun p => P (V p)
  have hf_sm : ContDiff ℝ ∞ f := P.contDiff.comp hV_sm
  let K : Set (ℝ × Euc4) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Euc4) R_big
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R_big)
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, Metric.mem_closedBall_self hRbig_pos.le⟩
  have hfd_cont : Continuous (fun p : ℝ × Euc4 => ‖fderiv ℝ f p‖) :=
    continuous_norm.comp ((hf_sm.fderiv_right (m := (0 : WithTop ℕ∞)) (by simp)).continuous)
  obtain ⟨p_max, _, hp_max⟩ := hK_cpt.exists_isMaxOn hK_ne hfd_cont.continuousOn
  let L : ℝ := ‖fderiv ℝ f p_max‖ + 1
  have hL_pos : 0 < L := by positivity
  -- MVT along the segment `[w - P w, w]`: `‖P (V (s, w))‖ ≤ L * ‖P w‖` for `s ∈ [0, 1], ‖w‖ ≤ R`!
  have hlip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ w : Euc4, ‖w‖ ≤ R → ‖P (V (s, w))‖ ≤ L * ‖P w‖ := by
    intro s hs w hw
    let w₀ : Euc4 := w - P w
    have hPw₀ : P w₀ = 0 := by dsimp [w₀]; rw [map_sub, hP_idem, sub_self]
    have hV₀ : f (s, w₀) = 0 := hV_pres s w₀ hPw₀
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (s, w₀ + t • P w) ∈ K := fun t ht => by
      refine ⟨hs, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : w₀ + t • P w = w - (1 - t) • P w := by dsimp [w₀]; module
      rw [h1]
      calc ‖w - (1 - t) • P w‖ ≤ ‖w‖ + ‖(1 - t) • P w‖ := norm_sub_le _ _
        _ = ‖w‖ + |1 - t| * ‖P w‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ R + 1 * (‖P‖ * R) := by
              have h1t : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [ht.1, ht.2]
              have hPw : ‖P w‖ ≤ ‖P‖ * R := (P.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg P))
              nlinarith only [hw, h1t, hPw, norm_nonneg (P w)]
        _ ≤ R_big := by dsimp [R_big]; linarith
    let g : ℝ → Euc4 := fun t => f (s, w₀ + t • P w)
    have hg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g (fderiv ℝ f (s, w₀ + t • P w) ((0 : ℝ), P w)) t := fun t _ => by
      have hfd : HasFDerivAt f (fderiv ℝ f (s, w₀ + t • P w)) (s, w₀ + t • P w) :=
        (hf_sm.differentiable (by simp) _).hasFDerivAt
      have hline : HasDerivAt (fun u : ℝ => (s, w₀ + u • P w)) ((0 : ℝ), P w) t :=
        (hasDerivAt_const t s).prodMk ((hasDerivAt_const t w₀).add ((hasDerivAt_id t).smul_const (P w)) |>.congr_deriv (by simp))
      exact hfd.comp_hasDerivAt t hline
    have hbd_g : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ f (s, w₀ + t • P w) ((0 : ℝ), P w)‖ ≤ L * ‖P w‖ := fun t ht => by
      have h1 : ‖fderiv ℝ f (s, w₀ + t • P w)‖ ≤ L :=
        le_trans (hp_max (hseg t ht)) (by dsimp [L]; linarith)
      have hnorm : ‖((0 : ℝ), P w)‖ = ‖P w‖ := by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      calc ‖fderiv ℝ f (s, w₀ + t • P w) ((0 : ℝ), P w)‖
          ≤ ‖fderiv ℝ f (s, w₀ + t • P w)‖ * ‖((0 : ℝ), P w)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * ‖P w‖ := by rw [hnorm]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun t => fderiv ℝ f (s, w₀ + t • P w) ((0 : ℝ), P w))
      (s := Set.Icc (0 : ℝ) 1) (C := L * ‖P w‖)
      (fun t ht => (hg_d t ht).hasDerivWithinAt)
      hbd_g
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hg1 : g 1 = P (V (s, w)) := by dsimp [g, f, w₀]; rw [one_smul, sub_add_cancel]
    have hg0 : g 0 = 0 := by dsimp [g]; rw [zero_smul, add_zero, hV₀]
    rw [hg1, hg0, sub_zero, sub_zero, norm_one, mul_one] at hmvt
    exact hmvt
  -- Energy `E(s) := Real.exp (-2 * L * s) * ‖P (γ s)‖ ^ 2` is antitone on `[0, 1]`!
  let E : ℝ → ℝ := fun s => Real.exp (-2 * L * s) * ‖P (γ s)‖ ^ 2
  have hE_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt E (Real.exp (-2 * L * s) * (-2 * L * ‖P (γ s)‖ ^ 2 + 2 * inner ℝ (P (γ s)) (P (V (s, γ s))))) s := by
    intro s hs
    have hPγ : HasDerivAt (fun t => P (γ t)) (P (V (s, γ s))) s :=
      P.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s hs)
    have hsq : HasDerivAt (fun t => ‖P (γ t)‖ ^ 2) (2 * inner ℝ (P (γ s)) (P (V (s, γ s)))) s := by
      have h1 := hPγ.inner ℝ hPγ
      have hEq : (fun t => inner ℝ (P (γ t)) (P (γ t))) = fun t => ‖P (γ t)‖ ^ 2 := by
        funext t; exact real_inner_self_eq_norm_sq _
      rw [hEq] at h1
      exact h1.congr_deriv (by rw [real_inner_comm (P (V (s, γ s))) (P (γ s))]; ring)
    have hexp : HasDerivAt (fun t => Real.exp (-2 * L * t)) (Real.exp (-2 * L * s) * (-2 * L)) s :=
      (((hasDerivAt_id s).const_mul (-2 * L)).exp).congr_deriv (by dsimp only [id]; ring)
    exact (hexp.mul hsq).congr_deriv (by ring)
  have hE_anti : AntitoneOn E (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs => (hE_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hE_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
    rw [(hE_deriv s hsI).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hcs : inner ℝ (P (γ s)) (P (V (s, γ s))) ≤ ‖P (γ s)‖ * ‖P (V (s, γ s))‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hlp := hlip s hsI (γ s) (hγ_bd s hsI)
    nlinarith only [hcs, hlp, norm_nonneg (P (γ s)), hL_pos]
  intro s hs
  have hle : E s ≤ E 0 := hE_anti ⟨le_rfl, zero_le_one⟩ hs hs.1
  have hE0 : E 0 = 0 := by dsimp [E]; rw [h0, norm_zero, zero_pow (by norm_num), mul_zero]
  rw [hE0] at hle
  have hsq0 : ‖P (γ s)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
  exact norm_eq_zero.mp (by nlinarith only [hsq0, norm_nonneg (P (γ s))])

/-- `projU4 k` invariance (both directions) along `γ'(s) = V (s, γ s)` on `[0, 1]`. -/
lemma time_dep_ode_presU {k : Fin 5} {V : ℝ × Euc4 → Euc4} {R : ℝ} (hR : 0 < R)
    (hV_sm : ContDiff ℝ ∞ V)
    (hV_presU : ∀ s w, projU4 k w = 0 → projU4 k (V (s, w)) = 0)
    {γ : ℝ → Euc4}
    (hγ_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ ≤ R)
    (hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (V (s, γ s)) s) :
    projU4 k (γ 0) = 0 ↔ projU4 k (γ 1) = 0 := by
  constructor
  · intro h0
    exact time_dep_ode_pres_proj_fwd hR hV_sm (projU4 k) (projU4_projU4 k) hV_presU hγ_bd hγ_deriv h0 1 ⟨zero_le_one, le_rfl⟩
  · intro h1
    let V_rev : ℝ × Euc4 → Euc4 := fun p => -V (1 - p.1, p.2)
    have hVrev_sm : ContDiff ℝ ∞ V_rev := (hV_sm.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)).neg
    have hVrev_presU : ∀ s w, projU4 k w = 0 → projU4 k (V_rev (s, w)) = 0 := fun s w hw => by
      dsimp [V_rev]; rw [map_neg, hV_presU _ _ hw, neg_zero]
    let γ_rev : ℝ → Euc4 := fun s => γ (1 - s)
    have hγrev_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ_rev s‖ ≤ R := fun s hs =>
      hγ_bd (1 - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
    have hγrev_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ_rev (V_rev (s, γ_rev s)) s := fun s hs => by
      have hd := (hγ_deriv (1 - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩).scomp s
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
      exact hd.congr_deriv (by dsimp [γ_rev, V_rev]; rw [zero_sub, neg_one_smul])
    have hres := time_dep_ode_pres_proj_fwd hR hVrev_sm (projU4 k) (projU4_projU4 k) hVrev_presU
      hγrev_bd hγrev_d (by simpa [γ_rev] using h1) 1 ⟨zero_le_one, le_rfl⟩
    simpa [γ_rev] using hres

/-- Non-vanishing invariance: if `V (s, 0) = 0` for all `s`, then `γ 0 ≠ 0 ↔ γ 1 ≠ 0`. -/
lemma time_dep_ode_ne_zero {V : ℝ × Euc4 → Euc4} {R : ℝ} (hR : 0 < R)
    (hV_sm : ContDiff ℝ ∞ V) (hV_zero : ∀ s, V (s, 0) = 0)
    {γ : ℝ → Euc4}
    (hγ_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ ≤ R)
    (hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (V (s, γ s)) s) :
    γ 0 ≠ 0 ↔ γ 1 ≠ 0 := by
  have hiff : γ 0 = 0 ↔ γ 1 = 0 := by
    constructor
    · intro h0
      exact time_dep_ode_pres_proj_fwd hR hV_sm (ContinuousLinearMap.id ℝ Euc4) (fun _ => rfl)
        (fun s w hw => by change V (s, w) = 0; rw [show w = 0 from hw]; exact hV_zero s)
        hγ_bd hγ_deriv h0 1 ⟨zero_le_one, le_rfl⟩
    · intro h1
      let V_rev : ℝ × Euc4 → Euc4 := fun p => -V (1 - p.1, p.2)
      have hVrev_sm : ContDiff ℝ ∞ V_rev := (hV_sm.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)).neg
      let γ_rev : ℝ → Euc4 := fun s => γ (1 - s)
      have hres := time_dep_ode_pres_proj_fwd hR hVrev_sm (ContinuousLinearMap.id ℝ Euc4) (fun _ => rfl)
        (fun s w hw => by change -V (1 - s, w) = 0; rw [show w = 0 from hw, hV_zero, neg_zero])
        (fun s hs => hγ_bd (1 - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩)
        (fun s hs => by
          have hd := (hγ_deriv (1 - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩).scomp s
            ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
          exact hd.congr_deriv (by dsimp [γ_rev, V_rev]; rw [zero_sub, neg_one_smul]))
        (by simpa [γ_rev] using h1) 1 ⟨zero_le_one, le_rfl⟩
      simpa [γ_rev] using hres
  exact not_congr hiff

end Part1TimeDepODE

/-! ## Part 2 — Positive-Scale Orbit Reparameterization -/

section Part2PosScaleReparam

/-- If `Y.toFun x = α x • X.toFun x` on an open set `W` with `α` continuous & strictly positive on `W`,
then any integral curve segment `Φ_X · x` staying inside `W` on `[t_a, t_b]` (`t_a ≤ 0 ≤ t_b`) is traced
with the **exact same orbit image and endpoints** by the flow `Φ_Y` on `[τ_a, τ_b]`! -/
lemma exists_reparam_integral_curve_pos_scale
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X X_cut Y Y_cut : SmoothVectorField 5 M}
    {W : Set M} (hW_open : IsOpen W)
    (hXcut_eq : ∀ x ∈ W, X_cut.toFun x = X.toFun x)
    (hYcut_eq : ∀ x ∈ W, Y_cut.toFun x = Y.toFun x)
    {α : M → ℝ} (hα_cont : ContinuousOn α W)
    (hα_pos : ∀ x ∈ W, 0 < α x)
    (hY_eq : ∀ x ∈ W, Y.toFun x = α x • X.toFun x)
    {Φ_X Φ_Y : ℝ → M → M}
    (hΦX0 : ∀ x, Φ_X 0 x = x)
    (hΦX_sm : Continuous (Function.uncurry Φ_X))
    (hΦX_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ_X t x) Set.univ)
    (hΦY0 : ∀ x, Φ_Y 0 x = x)
    (hΦY_add : ∀ s t x, Φ_Y s (Φ_Y t x) = Φ_Y (s + t) x)
    (hΦY_sm : Continuous (Function.uncurry Φ_Y))
    (hΦY_curve : ∀ x, Y_cut.IsIntegralCurve (fun t => Φ_Y t x) Set.univ)
    {x : M} {t_a t_b : ℝ} (hta : t_a ≤ 0) (htb : 0 ≤ t_b)
    (hstay : ∀ t ∈ Set.Icc t_a t_b, Φ_X t x ∈ W) :
    ∃ (τ_a τ_b : ℝ) (h : ℝ → ℝ),
      τ_a ≤ 0 ∧ 0 ≤ τ_b ∧ (t_a < 0 → τ_a < 0) ∧ (0 < t_b → 0 < τ_b) ∧
      ContinuousOn h (Set.Icc τ_a τ_b) ∧
      h τ_a = t_a ∧ h 0 = 0 ∧ h τ_b = t_b ∧
      (∀ τ ∈ Set.Icc τ_a τ_b, h τ ∈ Set.Icc t_a t_b) ∧
      (∀ τ ∈ Set.Icc τ_a τ_b, Φ_Y τ x = Φ_X (h τ) x) := by
  classical
  let c : ℝ → M := fun t => Φ_X t x
  have hc_cont : Continuous c := hΦX_sm.comp (continuous_id.prodMk continuous_const)
  -- Since `c([t_a, t_b]) ⊆ W` and `W` is open, extend to a slightly larger open interval `(t_a - ε, t_b + ε)`!
  have hO_t : IsOpen (c ⁻¹' W) := hW_open.preimage hc_cont
  have hIcc_sub : Set.Icc t_a t_b ⊆ c ⁻¹' W := fun t ht => hstay t ht
  obtain ⟨ε, hε_pos, hε_sub⟩ : ∃ ε > 0, Set.Ioo (t_a - ε) (t_b + ε) ⊆ c ⁻¹' W := by
    have hloc : ∀ t ∈ Set.Icc t_a t_b, ∃ δ > 0, Metric.ball t δ ⊆ c ⁻¹' W := fun t ht =>
      Metric.isOpen_iff.mp hO_t t (hIcc_sub ht)
    choose δ hδ_pos hδ_sub using fun t : Set.Icc t_a t_b => hloc t.1 t.2
    obtain ⟨T, hT_mem, hT_cov⟩ := (isCompact_Icc (a := t_a) (b := t_b)).elim_nhds_subcover
      (fun t => if h : t ∈ Set.Icc t_a t_b then Metric.ball t (δ ⟨t, h⟩ / 2) else ∅)
      (fun t ht => by simp only [ht, ↓reduceDIte]; exact Metric.ball_mem_nhds t (half_pos (hδ_pos ⟨t, ht⟩)))
    have hT_ne : T.Nonempty := by
      obtain ⟨t, htT, _⟩ := Set.mem_iUnion₂.mp (hT_cov ⟨hta, htb⟩); exact ⟨t, htT⟩
    obtain ⟨t_min, htmin_mem, htmin_le⟩ := T.exists_min_image
      (fun t => if h : t ∈ Set.Icc t_a t_b then δ ⟨t, h⟩ / 2 else 1) hT_ne
    have htmin_I : t_min ∈ Set.Icc t_a t_b := hT_mem t_min htmin_mem
    refine ⟨δ ⟨t_min, htmin_I⟩ / 2, half_pos (hδ_pos ⟨t_min, htmin_I⟩), fun u hu => ?_⟩
    let u₀ : ℝ := max t_a (min t_b u)
    have hu₀_I : u₀ ∈ Set.Icc t_a t_b := ⟨le_max_left _ _, max_le (hta.trans htb) (min_le_left _ _)⟩
    obtain ⟨t₀, ht₀T, hu₀_ball⟩ := Set.mem_iUnion₂.mp (hT_cov hu₀_I)
    have ht₀_I : t₀ ∈ Set.Icc t_a t_b := hT_mem t₀ ht₀T
    simp only [ht₀_I, ↓reduceDIte] at hu₀_ball
    have hmin_le : δ ⟨t_min, htmin_I⟩ / 2 ≤ δ ⟨t₀, ht₀_I⟩ / 2 := by
      have := htmin_le t₀ ht₀T; simpa [htmin_I, ht₀_I] using this
    have hdist_u : dist u u₀ < δ ⟨t_min, htmin_I⟩ / 2 := by
      rw [Real.dist_eq, abs_lt]
      by_cases h1 : u < t_a
      · have : u₀ = t_a := by dsimp [u₀]; rw [min_eq_right (by linarith only [h1, hta, htb]), max_eq_left h1.le]
        rw [this]; constructor <;> linarith only [hu.1, h1, hδ_pos ⟨t_min, htmin_I⟩]
      · push Not at h1
        by_cases h2 : t_b < u
        · have : u₀ = t_b := by dsimp [u₀]; rw [min_eq_left h2.le, max_eq_right (hta.trans htb)]
          rw [this]; constructor <;> linarith only [hu.2, h2, hδ_pos ⟨t_min, htmin_I⟩]
        · push Not at h2
          have : u₀ = u := by dsimp [u₀]; rw [min_eq_right h2, max_eq_right h1]
          rw [this, sub_self]; constructor <;> linarith only [hδ_pos ⟨t_min, htmin_I⟩]
    exact hδ_sub ⟨t₀, ht₀_I⟩ (by
      rw [Metric.mem_ball]
      calc dist u t₀ ≤ dist u u₀ + dist u₀ t₀ := dist_triangle _ _ _
        _ < δ ⟨t_min, htmin_I⟩ / 2 + δ ⟨t₀, ht₀_I⟩ / 2 := add_lt_add hdist_u (Metric.mem_ball.mp hu₀_ball)
        _ ≤ δ ⟨t₀, ht₀_I⟩ := by linarith only [hmin_le])
  let I_ext : Set ℝ := Set.Ioo (t_a - ε) (t_b + ε)
  let r : ℝ → ℝ := fun t => (α (c t))⁻¹
  have hr_cont : ContinuousOn r I_ext :=
    (hα_cont.comp hc_cont.continuousOn hε_sub).inv₀ fun t ht => (hα_pos _ (hε_sub ht)).ne'
  have hr_pos : ∀ t ∈ I_ext, 0 < r t := fun t ht => inv_pos.mpr (hα_pos _ (hε_sub ht))
  let clamp : ℝ → ℝ := fun t => max (t_a - 3 * ε / 4) (min (t_b + 3 * ε / 4) t)
  have hclamp_ext : ∀ t : ℝ, clamp t ∈ I_ext := fun t =>
    ⟨by have : t_a - 3 * ε / 4 ≤ clamp t := le_max_left _ _; linarith only [this, hε_pos],
     by have : clamp t ≤ t_b + 3 * ε / 4 := max_le (by linarith only [hta, htb, hε_pos]) (min_le_left _ _)
        linarith only [this, hε_pos]⟩
  have hclamp_eq : ∀ t ∈ Set.Icc (t_a - 3 * ε / 4) (t_b + 3 * ε / 4), clamp t = t := fun t ht => by
    dsimp [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  let r_glob : ℝ → ℝ := fun t => r (clamp t)
  have hrglob_cont : Continuous r_glob :=
    hr_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_ext
  let g : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, r_glob u
  have hg_0 : g 0 = 0 := intervalIntegral.integral_same
  have hg_deriv : ∀ t ∈ Set.Icc (t_a - 3 * ε / 4) (t_b + 3 * ε / 4), HasDerivAt g (r t) t := fun t ht => by
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hrglob_cont.intervalIntegrable 0 t) (hrglob_cont.stronglyMeasurableAtFilter _ _) hrglob_cont.continuousAt
    simpa [r_glob, hclamp_eq t ht] using hd
  have hg_strict : StrictMonoOn g (Set.Icc (t_a - ε / 2) (t_b + ε / 2)) := by
    have hsub : Set.Icc (t_a - ε / 2) (t_b + ε / 2) ⊆ Set.Icc (t_a - 3 * ε / 4) (t_b + 3 * ε / 4) := fun t ht =>
      ⟨by linarith only [ht.1, hε_pos], by linarith only [ht.2, hε_pos]⟩
    have hsub_ext : Set.Icc (t_a - ε / 2) (t_b + ε / 2) ⊆ I_ext := fun t ht =>
      ⟨by linarith only [ht.1, hε_pos], by linarith only [ht.2, hε_pos]⟩
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hg_deriv t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => by rw [(hg_deriv t (hsub (interior_subset ht))).deriv]; exact hr_pos t (hsub_ext (interior_subset ht)))
  let τ_a : ℝ := g t_a
  let τ_b : ℝ := g t_b
  have hta_in : t_a ∈ Set.Icc (t_a - ε / 2) (t_b + ε / 2) := ⟨by linarith only [hε_pos], by linarith only [hta, htb, hε_pos]⟩
  have h0_in : (0 : ℝ) ∈ Set.Icc (t_a - ε / 2) (t_b + ε / 2) := ⟨by linarith only [hta, hε_pos], by linarith only [htb, hε_pos]⟩
  have htb_in : t_b ∈ Set.Icc (t_a - ε / 2) (t_b + ε / 2) := ⟨by linarith only [hta, htb, hε_pos], by linarith only [hε_pos]⟩
  have hτa_le : τ_a ≤ 0 := by rw [← hg_0]; exact hg_strict.monotoneOn hta_in h0_in hta
  have hτb_ge : 0 ≤ τ_b := by rw [← hg_0]; exact hg_strict.monotoneOn h0_in htb_in htb
  have hτa_lt : t_a < 0 → τ_a < 0 := fun h => by rw [← hg_0]; exact hg_strict hta_in h0_in h
  have hτb_gt : 0 < t_b → 0 < τ_b := fun h => by rw [← hg_0]; exact hg_strict h0_in htb_in h
  -- Build the continuous inverse `h : [τ_a, τ_b] → [t_a, t_b]` via `StrictMonoOn.orderIso` on `[t_a - ε/2, t_b + ε/2]`!
  let I_mid : Set ℝ := Set.Icc (t_a - ε / 2) (t_b + ε / 2)
  have hImid_sub : I_mid ⊆ I_ext := fun t ht =>
    ⟨by linarith only [ht.1, hε_pos], by linarith only [ht.2, hε_pos]⟩
  have hImid_sub3 : I_mid ⊆ Set.Icc (t_a - 3 * ε / 4) (t_b + 3 * ε / 4) := fun t ht =>
    ⟨by linarith only [ht.1, hε_pos], by linarith only [ht.2, hε_pos]⟩
  have hg_cont_mid : ContinuousOn g I_mid := fun t ht =>
    (hg_deriv t (hImid_sub3 ht)).continuousAt.continuousWithinAt
  have hImid_le : t_a - ε / 2 ≤ t_b + ε / 2 := by linarith only [hta, htb, hε_pos]
  let J_mid : Set ℝ := Set.Icc (g (t_a - ε / 2)) (g (t_b + ε / 2))
  have hg_img : g '' I_mid = J_mid := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hg_strict.monotoneOn ⟨le_rfl, hImid_le⟩ ht ht.1, hg_strict.monotoneOn ht ⟨hImid_le, le_rfl⟩ ht.2⟩
    · exact intermediate_value_Icc hImid_le hg_cont_mid
  let h : ℝ → ℝ := Function.invFunOn g I_mid
  have hh_left : ∀ t ∈ I_mid, h (g t) = t := fun t ht =>
    hg_strict.injOn.leftInvOn_invFunOn ht
  have hh_mem : ∀ τ ∈ J_mid, h τ ∈ I_mid := fun τ hτ => by
    rw [← hg_img] at hτ
    exact Function.invFunOn_mem hτ
  have hh_right : ∀ τ ∈ J_mid, g (h τ) = τ := fun τ hτ => by
    rw [← hg_img] at hτ
    exact Function.invFunOn_eq hτ
  have hτa_gt : g (t_a - ε / 2) < τ_a := hg_strict ⟨le_rfl, hImid_le⟩ hta_in (by linarith only [hε_pos])
  have hτb_lt : τ_b < g (t_b + ε / 2) := hg_strict htb_in ⟨hImid_le, le_rfl⟩ (by linarith only [hε_pos])
  have hIcc_J : Set.Icc τ_a τ_b ⊆ J_mid := fun τ hτ =>
    ⟨hτa_gt.le.trans hτ.1, hτ.2.trans hτb_lt.le⟩
  have hh_Icc : ∀ τ ∈ Set.Icc τ_a τ_b, h τ ∈ Set.Icc t_a t_b := fun τ hτ => by
    have hm := hh_mem τ (hIcc_J hτ)
    have hr := hh_right τ (hIcc_J hτ)
    constructor
    · by_contra hlt; push Not at hlt
      exact not_lt_of_ge hτ.1 (by rw [← hr]; exact hg_strict hm hta_in hlt)
    · by_contra hlt; push Not at hlt
      exact not_lt_of_ge hτ.2 (by rw [← hr]; exact hg_strict htb_in hm hlt)
  have hh_contAt : ∀ τ ∈ Set.Icc τ_a τ_b, ContinuousAt h τ := by
    intro τ hτ
    rw [Metric.continuousAt_iff]
    intro η hη
    let t := h τ
    have ht_Icc : t ∈ Set.Icc t_a t_b := hh_Icc τ hτ
    let η' : ℝ := min (η / 2) (ε / 4)
    have hη'_pos : 0 < η' := lt_min (half_pos hη) (by linarith only [hε_pos])
    have hη'_le : η' ≤ ε / 4 := min_le_right _ _
    have ht_lo_mid : t - η' ∈ I_mid := ⟨by linarith only [ht_Icc.1, hη'_le, hε_pos],
      by linarith only [ht_Icc.2, hη'_pos, hε_pos]⟩
    have ht_hi_mid : t + η' ∈ I_mid := ⟨by linarith only [ht_Icc.1, hη'_pos, hε_pos],
      by linarith only [ht_Icc.2, hη'_le, hε_pos]⟩
    have hgt_eq : g t = τ := hh_right τ (hIcc_J hτ)
    have hg_lo : g (t - η') < τ := by rw [← hgt_eq]; exact hg_strict ht_lo_mid (hh_mem τ (hIcc_J hτ)) (by linarith only [hη'_pos])
    have hg_hi : τ < g (t + η') := by rw [← hgt_eq]; exact hg_strict (hh_mem τ (hIcc_J hτ)) ht_hi_mid (by linarith only [hη'_pos])
    let δ : ℝ := min (τ - g (t - η')) (g (t + η') - τ)
    refine ⟨δ, lt_min (sub_pos.mpr hg_lo) (sub_pos.mpr hg_hi), fun τ' hτ' => ?_⟩
    rw [Real.dist_eq] at hτ' ⊢
    have h1 : g (t - η') < τ' := by linarith only [(abs_lt.mp hτ').1, min_le_left (τ - g (t - η')) (g (t + η') - τ)]
    have h2 : τ' < g (t + η') := by linarith only [(abs_lt.mp hτ').2, min_le_right (τ - g (t - η')) (g (t + η') - τ)]
    have hτ'_J : τ' ∈ J_mid := ⟨(hg_strict.monotoneOn ⟨le_rfl, hImid_le⟩ ht_lo_mid ht_lo_mid.1).trans h1.le,
      h2.le.trans (hg_strict.monotoneOn ht_hi_mid ⟨hImid_le, le_rfl⟩ ht_hi_mid.2)⟩
    have hm' := hh_mem τ' hτ'_J
    have hr' := hh_right τ' hτ'_J
    have hlo' : t - η' < h τ' := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (hg_strict.monotoneOn hm' ht_lo_mid hge) (by rwa [hr'])
    have hhi' : h τ' < t + η' := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (hg_strict.monotoneOn ht_hi_mid hm' hge) (by rwa [hr'])
    rw [abs_lt]
    have hle_half : η' ≤ η / 2 := min_le_left _ _
    exact ⟨by linarith only [hlo', hle_half, hη], by linarith only [hhi', hle_half, hη]⟩
  have hh_deriv : ∀ τ ∈ Set.Icc τ_a τ_b, HasDerivAt h (α (c (h τ))) τ := by
    intro τ hτ
    have ht_ext : h τ ∈ I_ext := hImid_sub (hh_mem τ (hIcc_J hτ))
    have hg_d := hg_deriv (h τ) (hImid_sub3 (hh_mem τ (hIcc_J hτ)))
    have hrt_ne : r (h τ) ≠ 0 := (hr_pos (h τ) ht_ext).ne'
    have hinv_eq : (r (h τ))⁻¹ = α (c (h τ)) := inv_inv _
    rw [← hinv_eq]
    have hev_eq : ∀ᶠ τ' in 𝓝 τ, g (h τ') = τ' := by
      have hopen : IsOpen (Set.Ioo (g (t_a - ε / 2)) (g (t_b + ε / 2))) := isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨lt_of_lt_of_le hτa_gt hτ.1, lt_of_le_of_lt hτ.2 hτb_lt⟩] with τ' hτ'
      exact hh_right τ' ⟨hτ'.1.le, hτ'.2.le⟩
    exact hg_d.of_local_left_inverse (hh_contAt τ hτ) hrt_ne hev_eq
  have hY_ic : ∀ {u v : ℝ}, τ_a ≤ u → v ≤ τ_b → Y_cut.IsIntegralCurve (fun τ => c (h τ)) (Set.Ioo u v) := by
    intro u v hu hv
    refine ⟨hc_cont.comp_continuousOn (fun τ hτ => (hh_contAt τ ⟨hu.trans hτ.1.le, hτ.2.le.trans hv⟩).continuousWithinAt),
      fun τ hτ e he hmem => ?_⟩
    have hτ_Icc : τ ∈ Set.Icc τ_a τ_b := ⟨hu.trans hτ.1.le, hτ.2.le.trans hv⟩
    have hcW : c (h τ) ∈ W := hstay (h τ) (hh_Icc τ hτ_Icc)
    have hXc := (hΦX_curve x).2 (h τ) trivial e he hmem
    have hcomp := hXc.scomp τ (hh_deriv τ hτ_Icc)
    have hcv_eq : α (c (h τ)) • chartVec e X_cut.toFun (e (c (h τ))) = chartVec e Y_cut.toFun (e (c (h τ))) := by
      dsimp only [chartVec]
      rw [e.left_inv hmem, hXcut_eq _ hcW, hYcut_eq _ hcW, hY_eq _ hcW, map_smul, map_smul]
    rw [hcv_eq] at hcomp
    exact hcomp
  have hh0 : h 0 = 0 := by have h1 := hh_left 0 h0_in; rwa [hg_0] at h1
  have hhta : h τ_a = t_a := hh_left t_a hta_in
  have hhtb : h τ_b = t_b := hh_left t_b htb_in
  have hch_cont : ContinuousOn (fun τ => c (h τ)) (Set.Icc τ_a τ_b) :=
    hc_cont.comp_continuousOn fun τ hτ => (hh_contAt τ hτ).continuousWithinAt
  have hΦY_eq : ∀ τ ∈ Set.Icc τ_a τ_b, Φ_Y τ x = c (h τ) := by
    have hpos : ∀ τ ∈ Set.Icc (0 : ℝ) τ_b, Φ_Y τ x = c (h τ) := by
      rcases eq_or_lt_of_le hτb_ge with h0 | hlt
      · intro τ hτ; have ht0 : τ = 0 := le_antisymm (h0 ▸ hτ.2) hτ.1
        rw [ht0, hΦY0, hh0]; exact (hΦX0 x).symm
      · have hflow := flow_eq_of_isIntegralCurve_Icc hΦY0 hΦY_add hΦY_sm hΦY_curve hlt
          (hch_cont.mono (by exact fun τ hτ => ⟨hτa_le.trans hτ.1, hτ.2⟩))
          (hY_ic hτa_le le_rfl)
          (t_start := 0) (x := x) (by rw [hΦY0, hh0]; exact (hΦX0 x).symm)
        intro τ hτ; have := hflow τ hτ; rwa [zero_add, sub_zero] at this
    have hneg : ∀ τ ∈ Set.Icc τ_a (0 : ℝ), Φ_Y τ x = c (h τ) := by
      rcases eq_or_lt_of_le hτa_le with h0 | hlt
      · intro τ hτ; have ht0 : τ = 0 := le_antisymm hτ.2 (h0.symm ▸ hτ.1)
        rw [ht0, hΦY0, hh0]; exact (hΦX0 x).symm
      · have hflow := flow_eq_of_isIntegralCurve_Icc hΦY0 hΦY_add hΦY_sm hΦY_curve hlt
          (hch_cont.mono (by exact fun τ hτ => ⟨hτ.1, hτ.2.trans hτb_ge⟩))
          (hY_ic le_rfl hτb_ge)
          (t_start := 0) (x := c (h τ_a)) (by rw [hΦY0])
        have h0eq : Φ_Y (-τ_a) (c (h τ_a)) = x := by
          have := hflow 0 ⟨hlt.le, le_rfl⟩
          rw [zero_add, zero_sub] at this
          rw [this, hh0]; exact hΦX0 x
        have hxa : Φ_Y τ_a x = c (h τ_a) := by
          rw [← h0eq, hΦY_add, add_neg_cancel, hΦY0]
        intro τ hτ
        have := hflow τ hτ
        rw [zero_add] at this
        calc Φ_Y τ x = Φ_Y ((τ - τ_a) + τ_a) x := by congr 1; ring
          _ = Φ_Y (τ - τ_a) (Φ_Y τ_a x) := (hΦY_add _ _ _).symm
          _ = Φ_Y (τ - τ_a) (c (h τ_a)) := by rw [hxa]
          _ = c (h τ) := this
    intro τ hτ
    rcases le_total τ 0 with hle | hge
    · exact hneg τ ⟨hτ.1, hle⟩
    · exact hpos τ ⟨hge, hτ.2⟩
  exact ⟨τ_a, τ_b, h, hτa_le, hτb_ge, hτa_lt, hτb_gt,
    fun τ hτ => (hh_contAt τ hτ).continuousWithinAt, hhta, hh0, hhtb, hh_Icc, hΦY_eq⟩

end Part2PosScaleReparam

/-! ## Part 3 — Backward Tracing of `W^s_{X_str}(q)` & Forward Exit of `K_str` Across All 4 Bands -/

section Part3FourBandTrace

private lemma isCompact_band_q'
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M}
    {Φ₀ : ℝ → M → M} {k : Fin 5} {q : M} {r_p r_q s_p s_q T₀ : ℝ}
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    {R a b : ℝ} (hR : 0 < R) (hRle : R ≤ D.R_cap) (ha : -(1 / 4 : ℝ) < a) (hb : b ≤ 0) :
    IsCompact (D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a b)))) := by
  have hc1 : IsCompact (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a b))) :=
    (((isCompact_closedBall (0 : Euc4) R).prod isCompact_Icc).image (joinLastEuc 4).continuous).image
      (contDiff_γqMap k s_q).continuous
  exact hc1.image_of_continuousOn (D.φ_q'.continuousOn_symm.mono fun z hz => (D.hγq_tgt_of_band hR hRle ha hb z hz).2)

private lemma mem_W0_of_γq_q'
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M}
    {Φ₀ : ℝ → M → M} {k : Fin 5} {q : M} {r_p r_q s_p s_q T₀ : ℝ}
    (hrq : 0 < r_q)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    {w : Euc4} {t : ℝ} (hw : ‖w‖ ≤ D.R_cap) (ht_lo : -(1 / 4 : ℝ) < t) (ht_hi : t ≤ 0) :
    D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, t))) ∈ W₀ ∧
    γqMap k s_q (joinLastEuc 4 (w, t)) ∈ Metric.ball (0 : Euc5) (r_q / 2) := by
  have hb := (D.hγq_tgt_of_band D.hRcap_pos le_rfl ht_lo ht_hi _
    ⟨_, ⟨⟨w, t⟩, ⟨by rwa [Metric.mem_closedBall, dist_zero_right], ⟨le_rfl, le_rfl⟩⟩, rfl⟩, rfl⟩).1
  refine ⟨?_, hb⟩
  have h1 : D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, t))) ∈ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) := by
    rw [← D.hφq'_img_ball]; exact ⟨_, hb, rfl⟩
  exact hφq_W₀ (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) h1)

private lemma notMem_Kstr_of_disj_band_time
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M}
    {Φ₀ : ℝ → M → M} {k : Fin 5} {q : M} {r_p r_q s_p s_q T₀ : ℝ}
    (hsq : 0 < s_q)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    {w : Euc4} {τ : ℝ} (hw : ‖w‖ ≤ D.R_cap) (hτ_lo : -(1 / 4 : ℝ) < τ) (hτ_hi : τ ≤ 0)
    (h1 : τ ∉ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)))
    (h2 : τ ∉ Set.Icc (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ)))
    (h3 : τ ∉ Set.Icc (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ)))
    (h4 : τ ∉ Set.Icc (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ))) :
    D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, τ))) ∉ D.K_str := by
  have hband : ∀ {R a b : ℝ}, 0 < R → R ≤ D.R_cap → -(1 / 4 : ℝ) < a → b ≤ 0 → τ ∉ Set.Icc a b →
      D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, τ))) ∉
        D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a b))) := by
    intro R a b hR hRle ha hb hτ_not hmem
    rcases hmem with ⟨y₂, hy₂, hEq⟩
    have hy₁_tgt : γqMap k s_q (joinLastEuc 4 (w, τ)) ∈ D.φ_q'.target :=
      (D.hγq_tgt_of_band D.hRcap_pos le_rfl hτ_lo hτ_hi _
        ⟨_, ⟨⟨w, τ⟩, ⟨by rwa [Metric.mem_closedBall, dist_zero_right], ⟨le_rfl, le_rfl⟩⟩, rfl⟩, rfl⟩).2
    have hy₂_tgt : y₂ ∈ D.φ_q'.target := (D.hγq_tgt_of_band hR hRle ha hb y₂ hy₂).2
    have hy_eq : y₂ = γqMap k s_q (joinLastEuc 4 (w, τ)) := D.φ_q'.symm.injOn hy₂_tgt hy₁_tgt hEq
    have hdisj := disjoint_gammaQ_time_bands (A₁ := {w}) (A₂ := Metric.closedBall (0 : Euc4) R) k hsq
      (show Disjoint ({τ} : Set ℝ) (Set.Icc a b) by rw [Set.disjoint_singleton_left]; exact hτ_not)
    exact Set.disjoint_left.mp hdisj ⟨_, ⟨⟨w, τ⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ (hy_eq ▸ hy₂)
  rw [D.hKstr_eq]
  rintro (((m1 | m2) | m3) | m4)
  · rw [D.hK₁_eq'] at m1; exact hband D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) h1 m1
  · rw [D.hK₂_eq] at m2; exact hband D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) h2 m2
  · rw [D.hK₃_eq] at m3; exact hband D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) h3 m3
  · rw [D.hK₄_eq] at m4; exact hband (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) h4 m4

/-- Untouched vertical gap tracer (both forward and backward from any `s₀ ∈ [t_a, t_b]`) in `D.φ_q'`. -/
private lemma trace_gap_q'_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M}
    {Φ₀ : ℝ → M → M} {k : Fin 5} {q : M} {r_p r_q s_p s_q T₀ : ℝ}
    (hrq : 0 < r_q) (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    {w_g : Euc4} (hwg : ‖w_g‖ ≤ D.R_cap)
    {t_a t_b s₀ : ℝ} (hta : -(18 / 100 : ℝ) ≤ t_a) (hlt : t_a < t_b) (htb : t_b ≤ 0)
    (hs₀ : s₀ ∈ Set.Icc t_a t_b)
    (hd1 : Disjoint (Set.Ioo t_a t_b) (Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))))
    (hd2 : Disjoint (Set.Ioo t_a t_b) (Set.Icc (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ))))
    (hd3 : Disjoint (Set.Ioo t_a t_b) (Set.Icc (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ))))
    (hd4 : Disjoint (Set.Ioo t_a t_b) (Set.Icc (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ)))) :
    ∀ t ∈ Set.Icc t_a t_b,
      D.Φ_str (t - s₀) (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, s₀)))) =
        D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, t))) ∧
      D.Φ_str (t - s₀) (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, s₀)))) ∈ W₀ := by
  let c : ℝ → M := fun τ => D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, τ)))
  have hc_W₀ : ∀ τ ∈ Set.Icc t_a t_b, c τ ∈ W₀ := fun τ hτ =>
    (mem_W0_of_γq_q' hrq hφq_W₀ D hwg (by linarith only [hta, hτ.1]) (hτ.2.trans htb)).1
  have hvert := gammaQ_vertical_isIntegralCurve_5d hrq hsq (by linarith only [hta] : -(1 / 4 : ℝ) < t_a) htb
    D.hφq'_ma D.hcb_q' (by linarith only [hwg, D.hRcap_rq, hsq, hsq_lt])
    (fun τ hτ => D.hφq'_X _ (Metric.closedBall_subset_closedBall (by linarith only [hrq])
      (Metric.ball_subset_closedBall (mem_W0_of_γq_q' hrq hφq_W₀ D hwg (by linarith only [hta, hτ.1]) (hτ.2.le.trans htb)).2)))
  have hc_ic : D.X_str_cut.IsIntegralCurve c (Set.Ioo t_a t_b) := by
    refine ⟨hvert.2.1, fun τ hτ e he hmem => ?_⟩
    have h1 := hvert.2.2 τ hτ e he hmem
    have hnotK : c τ ∉ D.K_str := notMem_Kstr_of_disj_band_time hsq D hwg
      (by linarith only [hta, hτ.1]) (hτ.2.le.trans htb)
      (Set.disjoint_left.mp hd1 hτ) (Set.disjoint_left.mp hd2 hτ)
      (Set.disjoint_left.mp hd3 hτ) (Set.disjoint_left.mp hd4 hτ)
    have hcv : chartVec e D.X_str_cut.toFun (e (c τ)) = chartVec e X.toFun (e (c τ)) := by
      dsimp only [chartVec]; rw [e.left_inv hmem, D.hXstrcut_eq _ (hc_W₀ τ ⟨hτ.1.le, hτ.2.le⟩), D.hXstr_out _ hnotK]
    rwa [← hcv] at h1
  have hflow := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
    hlt hvert.1 hc_ic (t_start := 0) (x := c t_a) (by rw [D.hΦs0])
  have hs₀_eq : D.Φ_str (s₀ - t_a) (c t_a) = c s₀ := by
    have := hflow s₀ hs₀; rwa [zero_add] at this
  intro t ht
  have hEq : D.Φ_str (t - s₀) (c s₀) = c t := by
    calc D.Φ_str (t - s₀) (c s₀) = D.Φ_str (t - s₀) (D.Φ_str (s₀ - t_a) (c t_a)) := by rw [hs₀_eq]
      _ = D.Φ_str (t - t_a) (c t_a) := by rw [D.hΦs_add]; congr 1; ring
      _ = c t := by have := hflow t ht; rwa [zero_add] at this
  exact ⟨hEq, hEq ▸ hc_W₀ t ht⟩

/-- Band 4 vertical time-equalizer tracer (both forward and backward from ANY `s₀ ∈ [-4/100, -2/100]`
and ANY `‖w_g‖ ≤ D.R_cap`, including Band 4's spatial cutoff shell!). -/
private lemma trace_band4_q'_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M} (hW₀_open : IsOpen W₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x) (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {q : M} {r_p r_q s_p s_q T₀ : ℝ}
    (hrq : 0 < r_q) (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    (B : FourBandBackData D)
    {w_g : Euc4} (hwg : ‖w_g‖ ≤ D.R_cap)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ))) :
    ∃ (τ_a τ_b : ℝ), τ_a ≤ 0 ∧ 0 ≤ τ_b ∧
      (∀ τ ∈ Set.Icc τ_a τ_b, D.Φ_str τ (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, s₀)))) ∈ W₀) ∧
      D.Φ_str τ_a (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, s₀)))) =
        D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, -(4 / 100 : ℝ)))) ∧
      D.Φ_str τ_b (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, s₀)))) =
        D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, -(2 / 100 : ℝ)))) := by
  let W₄ : Set M := (W₀ ∩ {x : M | 0 < X.lieDeriv F x}) \ (D.K₁ ∪ D.K₂ ∪ D.K₃)
  have hK123_cl : IsClosed (D.K₁ ∪ D.K₂ ∪ D.K₃) := by
    have h1 : IsCompact D.K₁ := by rw [D.hK₁_eq']; exact isCompact_band_q' D D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num)
    have h2 : IsCompact D.K₂ := by rw [D.hK₂_eq]; exact isCompact_band_q' D D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num)
    have h3 : IsCompact D.K₃ := by rw [D.hK₃_eq]; exact isCompact_band_q' D D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num)
    exact ((h1.union h2).union h3).isClosed
  have hW₄_open : IsOpen W₄ :=
    (hW₀_open.inter (isOpen_lt continuous_const (X.contMDiff_lieDeriv hF).continuous)).sdiff hK123_cl
  let α : M → ℝ := fun x => D.X₄.lieDeriv F x / X.lieDeriv F x
  have hα_cont : ContinuousOn α W₄ :=
    ((D.X₄.contMDiff_lieDeriv hF).continuous.continuousOn).div
      ((X.contMDiff_lieDeriv hF).continuous.continuousOn) fun x hx => hx.1.2.ne'
  have hα_props : ∀ x ∈ W₄, 0 < α x ∧ D.X_str.toFun x = α x • X.toFun x := by
    intro x hx
    obtain ⟨c, hc_pos, _, hc_eq⟩ := B.hX₄_F_bounds.1 x
    have hlie : D.X₄.lieDeriv F x = c * X.lieDeriv F x := by
      unfold SmoothVectorField.lieDeriv; rw [hc_eq, map_smul, smul_eq_mul]
    have hα_eq : α x = c := by dsimp [α]; rw [hlie, mul_div_cancel_right₀ _ hx.1.2.ne']
    exact ⟨hα_eq ▸ hc_pos, (D.hXstr_4 x hx.2).trans (hα_eq ▸ hc_eq)⟩
  let x₀ : M := D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, s₀)))
  -- Verify `Φ₀ (t - s₀) x₀ = D.φ_q'.symm (γqMap k s_q (w_g, t)) ∈ W₄` on `[-4/100, -2/100]`!
  let c : ℝ → M := fun t => D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, t)))
  have hc_W₀ : ∀ t ∈ Set.Icc (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ)), c t ∈ W₀ := fun t ht =>
    (mem_W0_of_γq_q' hrq hφq_W₀ D hwg (by linarith only [ht.1]) (by linarith only [ht.2])).1
  have hvert := gammaQ_vertical_isIntegralCurve_5d hrq hsq (by norm_num : -(1 / 4 : ℝ) < -(4 / 100 : ℝ)) (by norm_num : -(2 / 100 : ℝ) ≤ 0)
    D.hφq'_ma D.hcb_q' (by linarith only [hwg, D.hRcap_rq, hsq, hsq_lt])
    (fun t ht => D.hφq'_X _ (Metric.closedBall_subset_closedBall (by linarith only [hrq])
      (Metric.ball_subset_closedBall (mem_W0_of_γq_q' hrq hφq_W₀ D hwg (by linarith only [ht.1]) (by linarith only [ht.2])).2)))
  have hc_ic0 : X_cut₀.IsIntegralCurve c (Set.Ioo (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ))) := by
    refine ⟨hvert.2.1, fun t ht e he hmem => ?_⟩
    have h1 := hvert.2.2 t ht e he hmem
    have hcv : chartVec e X_cut₀.toFun (e (c t)) = chartVec e X.toFun (e (c t)) := by
      dsimp only [chartVec]; rw [e.left_inv hmem, hXcut₀_eq _ (hc_W₀ t ⟨ht.1.le, ht.2.le⟩)]
    rwa [← hcv] at h1
  have hflow0 := flow_eq_of_isIntegralCurve_Icc hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
    (by norm_num : -(4 / 100 : ℝ) < -(2 / 100 : ℝ)) hvert.1 hc_ic0 (t_start := 0) (x := c (-(4 / 100 : ℝ))) (by rw [hΦ₀0])
  have hs₀_eq : Φ₀ (s₀ - -(4 / 100 : ℝ)) (c (-(4 / 100 : ℝ))) = x₀ := by
    have := hflow0 s₀ hs₀; rwa [zero_add] at this
  have hΦ₀_c : ∀ t ∈ Set.Icc (-(4 / 100 : ℝ) - s₀) (-(2 / 100 : ℝ) - s₀), Φ₀ t x₀ = c (t + s₀) := by
    intro t ht
    calc Φ₀ t x₀ = Φ₀ t (Φ₀ (s₀ - -(4 / 100 : ℝ)) (c (-(4 / 100 : ℝ)))) := by rw [hs₀_eq]
      _ = Φ₀ ((t + s₀) - -(4 / 100 : ℝ)) (c (-(4 / 100 : ℝ))) := by rw [hΦ₀_add]; congr 1; ring
      _ = c (t + s₀) := by have := hflow0 (t + s₀) ⟨by linarith only [ht.1], by linarith only [ht.2]⟩; rwa [zero_add] at this
  have hstay_W₄ : ∀ t ∈ Set.Icc (-(4 / 100 : ℝ) - s₀) (-(2 / 100 : ℝ) - s₀), Φ₀ t x₀ ∈ W₄ := by
    intro t ht
    rw [hΦ₀_c t ht]
    have htI : t + s₀ ∈ Set.Icc (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ)) := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hball := (mem_W0_of_γq_q' hrq hφq_W₀ D hwg (t := t + s₀) (by linarith only [htI.1]) (by linarith only [htI.2])).2
    have hne0 : γqMap k s_q (joinLastEuc 4 (w_g, t + s₀)) ≠ 0 := fun h0 => by
      have hk := congrArg (fun z : Euc5 => z k) h0
      unfold γqMap at hk; rw [splitLastEuc_joinLastEuc, insertCoord_apply_same] at hk
      exact (mul_pos hsq (Real.exp_pos _)).ne' hk
    have hpos : 0 < X.lieDeriv F (c (t + s₀)) := by
      have hcb : γqMap k s_q (joinLastEuc 4 (w_g, t + s₀)) ∈ Metric.ball (0 : Euc5) r_q :=
        Metric.ball_subset_ball (by linarith only [hrq]) hball
      have hcb' : γqMap k s_q (joinLastEuc 4 (w_g, t + s₀)) ∈ Metric.closedBall (0 : Euc5) r_q :=
        Metric.ball_subset_closedBall hcb
      rw [X.lieDeriv_chart hF D.hφq'_ma (D.hcb_q' hcb'), D.hφq'_X _ hcb']
      have hev : (F ∘ D.φ_q'.symm) =ᶠ[𝓝 (γqMap k s_q (joinLastEuc 4 (w_g, t + s₀)))] fun z => F q + morseQuad (k.1 + 1) 5 z :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hcb) fun z hz => D.hφq'_F z (Metric.ball_subset_closedBall hz)
      rw [hev.fderiv_eq, fderiv_const_add, fderiv_morseQuad_morseGrad2]; positivity
    have hnot123 : c (t + s₀) ∉ D.K₁ ∪ D.K₂ ∪ D.K₃ := by
      have hdisj : ∀ {R a b : ℝ}, 0 < R → R ≤ D.R_cap → -(1 / 4 : ℝ) < a → b < -(4 / 100 : ℝ) →
          c (t + s₀) ∉ D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a b))) := by
        intro R a b hR hRle ha hb hmem
        rcases hmem with ⟨y₂, hy₂, hEq⟩
        have hy₁_tgt := (D.hγq_tgt_of_band D.hRcap_pos le_rfl (by linarith only [htI.1]) (by linarith only [htI.2]) _
          ⟨_, ⟨⟨w_g, t + s₀⟩, ⟨by rwa [Metric.mem_closedBall, dist_zero_right], ⟨le_rfl, le_rfl⟩⟩, rfl⟩, rfl⟩).2
        have hy₂_tgt := (D.hγq_tgt_of_band hR hRle ha (by linarith only [hb]) y₂ hy₂).2
        have hy_eq := D.φ_q'.symm.injOn hy₂_tgt hy₁_tgt hEq
        have hd := disjoint_gammaQ_time_bands (A₁ := {w_g}) (A₂ := Metric.closedBall (0 : Euc4) R) k hsq
          (show Disjoint ({t + s₀} : Set ℝ) (Set.Icc a b) by rw [Set.disjoint_singleton_left]; intro hm; linarith only [htI.1, hm.2, hb])
        exact Set.disjoint_left.mp hd ⟨_, ⟨⟨w_g, t + s₀⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ (hy_eq ▸ hy₂)
      rintro ((m1 | m2) | m3)
      · rw [D.hK₁_eq'] at m1; exact hdisj D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) m1
      · rw [D.hK₂_eq] at m2; exact hdisj D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) m2
      · rw [D.hK₃_eq] at m3; exact hdisj D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) m3
    exact ⟨⟨hc_W₀ (t + s₀) htI, hpos⟩, hnot123⟩
  obtain ⟨τ_a, τ_b, h, hτa_le, hτb_ge, _, _, _, hhta, _, hhtb, hh_Icc, hΦ_eq⟩ :=
    exists_reparam_integral_curve_pos_scale hW₄_open
      (fun x hx => hXcut₀_eq x hx.1.1) (fun x hx => D.hXstrcut_eq x hx.1.1)
      hα_cont (fun x hx => (hα_props x hx).1) (fun x hx => (hα_props x hx).2)
      hΦ₀0 hΦ₀_sm.continuous hΦ₀_curve D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
      (t_a := -(4 / 100 : ℝ) - s₀) (t_b := -(2 / 100 : ℝ) - s₀)
      (by linarith only [hs₀.1]) (by linarith only [hs₀.2]) hstay_W₄
  refine ⟨τ_a, τ_b, hτa_le, hτb_ge, fun τ hτ => ?_, ?_, ?_⟩
  · rw [hΦ_eq τ hτ]; exact (hstay_W₄ (h τ) (hh_Icc τ hτ)).1.1
  · rw [hΦ_eq τ_a ⟨le_rfl, hτa_le.trans hτb_ge⟩, hhta, hΦ₀_c _ ⟨le_rfl, by linarith only [hs₀.1, hs₀.2]⟩]
    dsimp [c]; congr 4; ring
  · rw [hΦ_eq τ_b ⟨hτa_le.trans hτb_ge, le_rfl⟩, hhtb, hΦ₀_c _ ⟨by linarith only [hs₀.1, hs₀.2], le_rfl⟩]
    dsimp [c]; congr 4; ring

/-- Unified twist-band tracer (for Bands 2 and 3 in `D.φ_q'`, handling BOTH `‖w₀‖ ≤ R_j` and
`R_j < ‖w₀‖`, both forward and backward from ANY `s₀ ∈ [t₀, t₁]`). -/
private lemma trace_twist_band_q'_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M}
    {Φ₀ : ℝ → M → M} {k : Fin 5} {q : M} {r_p r_q s_p s_q T₀ : ℝ}
    (hrq : 0 < r_q) (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    {V : ℝ × Euc4 → Euc4} {R_j t₀ t₁ : ℝ} {X_j : SmoothVectorField 5 M} {K_other : Set M}
    (hRj_pos : 0 < R_j) (hRj_cap : R_j < D.R_cap)
    (ht₀_lo : -(16 / 100 : ℝ) ≤ t₀) (ht_lt : t₀ < t₁) (ht₁_hi : t₁ ≤ 0)
    (hV_sm : ContDiff ℝ ∞ V) (hV_space : ∀ s w, R_j ≤ ‖w‖ → V (s, w) = 0)
    (hXstr_j : ∀ x ∉ K_other, D.X_str.toFun x = X_j.toFun x)
    (hXj_disj : ∀ w : Euc4, ‖w‖ ≤ R_j → ∀ τ ∈ Set.Ioo t₀ t₁,
      D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, τ))) ∉ K_other)
    (hOut_notK : ∀ w : Euc4, R_j < ‖w‖ → ‖w‖ ≤ D.R_cap → ∀ τ ∈ Set.Ioo t₀ t₁,
      D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, τ))) ∉ D.K_str)
    (hXj_ic : ∀ γ : ℝ → Euc4, (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (V (s, γ s)) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ ≤ R_j) →
      X_j.IsIntegralCurve (fun τ => D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (γ ((τ - t₀) / (t₁ - t₀)), τ))))
        (Set.Ioo t₀ t₁))
    {w₀ : Euc4} (hw₀ : ‖w₀‖ ≤ D.R_cap) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc t₀ t₁) :
    ∃ γ : ℝ → Euc4,
      γ ((s₀ - t₀) / (t₁ - t₀)) = w₀ ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ ≤ D.R_cap) ∧
      (‖w₀‖ ≤ R_j → ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ ≤ R_j) ∧
      (R_j < ‖w₀‖ → ∀ s, γ s = w₀) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (V (s, γ s)) s) ∧
      ∀ t ∈ Set.Icc t₀ t₁,
        D.Φ_str (t - s₀) (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w₀, s₀)))) =
          D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (γ ((t - t₀) / (t₁ - t₀)), t))) ∧
        D.Φ_str (t - s₀) (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w₀, s₀)))) ∈ W₀ := by
  have hdt_pos : 0 < t₁ - t₀ := sub_pos.mpr ht_lt
  by_cases hle : ‖w₀‖ ≤ R_j
  · have hu₀ : (s₀ - t₀) / (t₁ - t₀) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith only [hs₀.1]) hdt_pos.le, (div_le_one hdt_pos).mpr (by linarith only [hs₀.2])⟩
    obtain ⟨γ, hγ_s₀, hγ_cont, hγ_bd, hγ_d⟩ := exists_time_dep_flow_euc4 hRj_pos hV_sm hV_space hu₀ hle
    let c : ℝ → M := fun τ => D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (γ ((τ - t₀) / (t₁ - t₀)), τ)))
    have hsc : ∀ τ ∈ Set.Icc t₀ t₁, (τ - t₀) / (t₁ - t₀) ∈ Set.Icc (0 : ℝ) 1 := fun τ hτ =>
      ⟨div_nonneg (by linarith only [hτ.1]) hdt_pos.le, (div_le_one hdt_pos).mpr (by linarith only [hτ.2])⟩
    have hc_W₀ : ∀ τ ∈ Set.Icc t₀ t₁, c τ ∈ W₀ := fun τ hτ =>
      (mem_W0_of_γq_q' hrq hφq_W₀ D ((hγ_bd _ (hsc τ hτ)).trans hRj_cap.le) (by linarith only [ht₀_lo, hτ.1]) (hτ.2.trans ht₁_hi)).1
    have hc_cont : ContinuousOn c (Set.Icc t₀ t₁) := by
      have hy : ContinuousOn (fun τ => γqMap k s_q (joinLastEuc 4 (γ ((τ - t₀) / (t₁ - t₀)), τ))) (Set.Icc t₀ t₁) :=
        (contDiff_γqMap k s_q).continuous.comp_continuousOn ((joinLastEuc 4).continuous.comp_continuousOn
          ((hγ_cont.comp ((continuous_id.sub continuous_const).div_const _).continuousOn hsc).prodMk continuousOn_id))
      exact D.φ_q'.continuousOn_symm.comp hy fun τ hτ =>
        (D.hγq_tgt_of_band hRj_pos hRj_cap.le (by linarith only [ht₀_lo]) ht₁_hi _
          ⟨_, ⟨⟨γ _, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hγ_bd _ (hsc τ hτ), hτ⟩, rfl⟩, rfl⟩).2
    have hX_ic := hXj_ic γ hγ_d hγ_bd
    have hc_ic : D.X_str_cut.IsIntegralCurve c (Set.Ioo t₀ t₁) := by
      refine ⟨hX_ic.1, fun τ hτ e he hmem => ?_⟩
      have h1 := hX_ic.2 τ hτ e he hmem
      have hcv : chartVec e D.X_str_cut.toFun (e (c τ)) = chartVec e X_j.toFun (e (c τ)) := by
        dsimp only [chartVec]
        rw [e.left_inv hmem, D.hXstrcut_eq _ (hc_W₀ τ ⟨hτ.1.le, hτ.2.le⟩),
          hXstr_j _ (hXj_disj _ (hγ_bd _ (hsc τ ⟨hτ.1.le, hτ.2.le⟩)) τ hτ)]
      rwa [← hcv] at h1
    have hflow := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
      ht_lt hc_cont hc_ic (t_start := 0) (x := c t₀) (by rw [D.hΦs0])
    have hs₀_eq : D.Φ_str (s₀ - t₀) (c t₀) = c s₀ := by
      have := hflow s₀ hs₀; rwa [zero_add] at this
    refine ⟨γ, hγ_s₀, fun s hs => (hγ_bd s hs).trans hRj_cap.le, fun _ => hγ_bd, fun hgt => absurd hle (not_le.mpr hgt),
      hγ_d, fun t ht => ?_⟩
    have hEq : D.Φ_str (t - s₀) (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w₀, s₀)))) = c t := by
      have hcs₀ : D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w₀, s₀))) = c s₀ := by dsimp [c]; rw [hγ_s₀]
      rw [hcs₀, ← hs₀_eq, D.hΦs_add, show t - s₀ + (s₀ - t₀) = t - t₀ by ring]
      have := hflow t ht; rwa [zero_add] at this
    exact ⟨hEq, hEq ▸ hc_W₀ t ht⟩
  · push Not at hle
    let γ : ℝ → Euc4 := fun _ => w₀
    let c : ℝ → M := fun τ => D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w₀, τ)))
    have hc_W₀ : ∀ τ ∈ Set.Icc t₀ t₁, c τ ∈ W₀ := fun τ hτ =>
      (mem_W0_of_γq_q' hrq hφq_W₀ D hw₀ (by linarith only [ht₀_lo, hτ.1]) (hτ.2.trans ht₁_hi)).1
    have hvert := gammaQ_vertical_isIntegralCurve_5d hrq hsq (by linarith only [ht₀_lo] : -(1 / 4 : ℝ) < t₀) ht₁_hi
      D.hφq'_ma D.hcb_q' (by linarith only [hw₀, D.hRcap_rq, hsq, hsq_lt])
      (fun τ hτ => D.hφq'_X _ (Metric.closedBall_subset_closedBall (by linarith only [hrq])
        (Metric.ball_subset_closedBall (mem_W0_of_γq_q' hrq hφq_W₀ D hw₀ (by linarith only [ht₀_lo, hτ.1]) (hτ.2.le.trans ht₁_hi)).2)))
    have hc_ic : D.X_str_cut.IsIntegralCurve c (Set.Ioo t₀ t₁) := by
      refine ⟨hvert.2.1, fun τ hτ e he hmem => ?_⟩
      have h1 := hvert.2.2 τ hτ e he hmem
      have hcv : chartVec e D.X_str_cut.toFun (e (c τ)) = chartVec e X.toFun (e (c τ)) := by
        dsimp only [chartVec]; rw [e.left_inv hmem, D.hXstrcut_eq _ (hc_W₀ τ ⟨hτ.1.le, hτ.2.le⟩),
          D.hXstr_out _ (hOut_notK w₀ hle hw₀ τ hτ)]
      rwa [← hcv] at h1
    have hflow := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
      ht_lt hvert.1 hc_ic (t_start := 0) (x := c t₀) (by rw [D.hΦs0])
    have hs₀_eq : D.Φ_str (s₀ - t₀) (c t₀) = c s₀ := by
      have := hflow s₀ hs₀; rwa [zero_add] at this
    refine ⟨γ, rfl, fun _ _ => hw₀, fun h => absurd h (not_le.mpr hle), fun _ _ => rfl,
      fun s _ => by rw [hV_space s w₀ hle.le]; exact hasDerivAt_const s w₀, fun t ht => ?_⟩
    have hEq : D.Φ_str (t - s₀) (c s₀) = c t := by
      rw [← hs₀_eq, D.hΦs_add, show t - s₀ + (s₀ - t₀) = t - t₀ by ring]
      have := hflow t ht; rwa [zero_add] at this
    exact ⟨hEq, hEq ▸ hc_W₀ t ht⟩

set_option maxHeartbeats 600000 in
/-- **Key Theorem (`trace_backward_Ws_q_5d`)**:
Traces ANY `w_end ∈ closedBall 0 D.R_cap` on `W^s_{X_str}(q) \ γ₀` (`projV4 k w_end = 0`, `w_end ≠ 0`)
backward under `D.Φ_str` from `D.φ_q'.symm (insertCoord k (w_end, s_q))` across all 4 straightening
bands into EITHER:
- **Case A**: `φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -18/100)))` with `projV4 k w_0 = 0`, `w_0 ≠ 0`,
  `‖w_0‖ ≤ D.R_cap` (which has `F < min_{K_str} F` and lies in `W^s_loc(q) \ γ₀`), OR
- **Case B**: `φ_p.symm (insertCoord k (w_p, s_p))` with `projU4 k w_p ≠ 0`, `‖w_p‖ < min (r_p / 8) s_p`! -/
theorem trace_backward_Ws_q_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M} (hW₀_open : IsOpen W₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x) (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {q : M} {r_p r_q s_p s_q T₀ : ℝ}
    (hrq : 0 < r_q) (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    (B : FourBandBackData D)
    {w_end : Euc4} (hw_end : ‖w_end‖ ≤ D.R_cap) (hV0 : projV4 k w_end = 0) (hne0 : w_end ≠ 0) :
    ∃ T_b : ℝ, 0 < T_b ∧
      (∀ t ∈ Set.Icc (-T_b) 0, D.Φ_str t (D.φ_q'.symm (insertCoord k (w_end, s_q))) ∈ W₀) ∧
      ((∃ w_0 : Euc4, ‖w_0‖ ≤ D.R_cap ∧ projV4 k w_0 = 0 ∧ w_0 ≠ 0 ∧
        D.Φ_str (-T_b) (D.φ_q'.symm (insertCoord k (w_end, s_q))) =
          φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -(18 / 100 : ℝ))))) ∨
       (∃ w_p : Euc4, ‖w_p‖ < min (r_p / 8) s_p ∧ projU4 k w_p ≠ 0 ∧
        D.Φ_str (-T_b) (D.φ_q'.symm (insertCoord k (w_end, s_q))) =
          φ_p.symm (insertCoord k (w_p, s_p)))) := by
  classical
  let S4 := signFlip4 k D.su D.sv
  let S5 := signFlip5 k D.su D.sv
  have hS4_norm : ∀ w : Euc4, ‖S4 w‖ = ‖w‖ := fun w => by
    have hsq' : ‖S4 w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖if i.1 = 0 ∧ D.su ∧ 0 < k.1 then -w i else if i.1 = 3 ∧ D.sv ∧ k.1 < 4 then -w i else w i‖ ^ 2 = ‖w i‖ ^ 2
      split_ifs <;> simp
    nlinarith only [hsq', norm_nonneg (S4 w), norm_nonneg w]
  have hS4_presU : ∀ w : Euc4, projU4 k (S4 w) = 0 ↔ projU4 k w = 0 := fun w => by
    constructor <;> intro h <;> ext j <;> rw [projU4_apply] <;> by_cases hj : j.1 < k.1
    · simp only [hj, ↓reduceIte]
      have h1 := congrArg (fun z : Euc4 => z j) h; rw [projU4_apply] at h1; simp only [hj, ↓reduceIte] at h1
      change (if j.1 = 0 ∧ D.su ∧ 0 < k.1 then -w j else if j.1 = 3 ∧ D.sv ∧ k.1 < 4 then -w j else w j) = 0 at h1
      change w j = 0
      split_ifs at h1 <;> linarith only [h1]
    · simp only [hj, ↓reduceIte]; rfl
    · simp only [hj, ↓reduceIte]
      have h1 := congrArg (fun z : Euc4 => z j) h; rw [projU4_apply] at h1; simp only [hj, ↓reduceIte] at h1
      change (if j.1 = 0 ∧ D.su ∧ 0 < k.1 then -w j else if j.1 = 3 ∧ D.sv ∧ k.1 < 4 then -w j else w j) = 0
      change w j = 0 at h1
      rw [h1]; split_ifs <;> simp
    · simp only [hj, ↓reduceIte]; rfl
  have hS4_presV : ∀ w : Euc4, projV4 k (S4 w) = 0 ↔ projV4 k w = 0 := fun w => by
    constructor <;> intro h <;> ext j <;> rw [projV4_apply] <;> by_cases hj : j.1 < k.1
    · simp only [hj, ↓reduceIte]; rfl
    · simp only [hj, ↓reduceIte]
      have h1 := congrArg (fun z : Euc4 => z j) h; rw [projV4_apply] at h1; simp only [hj, ↓reduceIte] at h1
      change (if j.1 = 0 ∧ D.su ∧ 0 < k.1 then -w j else if j.1 = 3 ∧ D.sv ∧ k.1 < 4 then -w j else w j) = 0 at h1
      change w j = 0
      split_ifs at h1 <;> linarith only [h1]
    · simp only [hj, ↓reduceIte]; rfl
    · simp only [hj, ↓reduceIte]
      have h1 := congrArg (fun z : Euc4 => z j) h; rw [projV4_apply] at h1; simp only [hj, ↓reduceIte] at h1
      change (if j.1 = 0 ∧ D.su ∧ 0 < k.1 then -w j else if j.1 = 3 ∧ D.sv ∧ k.1 < 4 then -w j else w j) = 0
      change w j = 0 at h1
      rw [h1]; split_ifs <;> simp
  let x_end : M := D.φ_q'.symm (insertCoord k (w_end, s_q))
  have hx_end_eq : x_end = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_end, 0))) := by
    change D.φ_q'.symm (insertCoord k (w_end, s_q)) =
      D.φ_q'.symm (insertCoord k (expScale4 k (splitLastEuc 4 (joinLastEuc 4 (w_end, (0 : ℝ)))).2
        (splitLastEuc 4 (joinLastEuc 4 (w_end, (0 : ℝ)))).1,
        s_q * Real.exp (-2 * (splitLastEuc 4 (joinLastEuc 4 (w_end, (0 : ℝ)))).2)))
    rw [splitLastEuc_joinLastEuc, expScale4_zero, mul_zero, Real.exp_zero, mul_one]
  -- Helper: disjointness of `w ∉ closedBall 0 R_j` from `K_j` (and other bands by time)!
  have hdisj_time_band : ∀ {R a b : ℝ} {w : Euc4} {τ : ℝ},
      0 < R → R ≤ D.R_cap → -(1 / 4 : ℝ) < a → b ≤ 0 → ‖w‖ ≤ D.R_cap → -(1 / 4 : ℝ) < τ → τ ≤ 0 →
      (τ ∉ Set.Icc a b ∨ R < ‖w‖) →
      D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, τ))) ∉
        D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a b))) := by
    intro R a b w τ hR hRle ha hb hw hτlo hτhi hcond hmem
    rcases hmem with ⟨y₂, hy₂, hEq⟩
    have hy₁_tgt := (D.hγq_tgt_of_band D.hRcap_pos le_rfl hτlo hτhi _
      ⟨_, ⟨⟨w, τ⟩, ⟨by rwa [Metric.mem_closedBall, dist_zero_right], ⟨le_rfl, le_rfl⟩⟩, rfl⟩, rfl⟩).2
    have hy₂_tgt := (D.hγq_tgt_of_band hR hRle ha hb y₂ hy₂).2
    have hy_eq := D.φ_q'.symm.injOn hy₂_tgt hy₁_tgt hEq
    rcases hy₂ with ⟨_, ⟨⟨w₂, τ₂⟩, ⟨hw₂, hτ₂⟩, rfl⟩, rfl⟩
    have hpair : joinLastEuc 4 (w₂, τ₂) = joinLastEuc 4 (w, τ) := by
      have h1 := congrArg (γqMapInv k s_q) hy_eq
      rw [γqMapInv_γqMap k hsq, γqMapInv_γqMap k hsq] at h1; exact h1
    have hp := (joinLastEuc 4).injective hpair
    have hw_eq : w₂ = w := congrArg Prod.fst hp
    have hτ_eq : τ₂ = τ := congrArg Prod.snd hp
    rcases hcond with hnotT | hgtW
    · exact hnotT (hτ_eq ▸ hτ₂)
    · rw [Metric.mem_closedBall, dist_zero_right, hw_eq] at hw₂; linarith only [hw₂, hgtW]
  -- Step 1: Gap 4→5 (`[-2/100, 0]`) backward from `0` to `-2/100`!
  have hgap45 := trace_gap_q'_5d hrq hsq hsq_lt hφq_W₀ D hw_end (by norm_num) (by norm_num : -(2 / 100 : ℝ) < 0) le_rfl
    ⟨by norm_num, le_rfl⟩
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
  -- Step 2: Band 4 (`[-4/100, -2/100]`) backward from `-2/100` to `-4/100` (time `τ₄ ≤ 0`)!
  obtain ⟨τ₄, τ₄_b, hτ₄_le, hτ₄_b, hB4_W₀, hB4_end, _⟩ :=
    trace_band4_q'_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrq hsq hsq_lt hφq_W₀ D B hw_end ⟨by norm_num, le_rfl⟩
  -- Step 3: Gap 3→4 (`[-6/100, -4/100]`) backward from `-4/100` to `-6/100`!
  have hgap34 := trace_gap_q'_5d hrq hsq hsq_lt hφq_W₀ D hw_end (by norm_num) (by norm_num : -(6 / 100 : ℝ) < -(4 / 100 : ℝ)) (by norm_num)
    ⟨by norm_num, le_rfl⟩
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
  -- Step 4: Band 3 (`[-8/100, -6/100]`) backward from `-6/100` to `-8/100`!
  obtain ⟨γ₃, hγ₃_1, hγ₃_cap, hγ₃_R₃, hγ₃_const, hγ₃_d, hB3_tr⟩ :=
    trace_twist_band_q'_5d hrq hsq hsq_lt hφq_W₀ D D.hR₃_pos D.hR₃_lt (by norm_num) (by norm_num : -(8 / 100 : ℝ) < -(6 / 100 : ℝ)) (by norm_num)
      B.hV₃_props.1 B.hV₃_props.2.2.1 D.hXstr_3
      (fun w hw τ hτ hm => by
        rcases hm with (m1 | m2) | m4
        · rw [D.hK₁_eq'] at m1; exact hdisj_time_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) (hw.trans D.hR₃_lt.le) (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.1, h.2]) m1
        · rw [D.hK₂_eq] at m2; exact hdisj_time_band D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) (hw.trans D.hR₃_lt.le) (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.1, h.2]) m2
        · rw [D.hK₄_eq] at m4; exact hdisj_time_band (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) (hw.trans D.hR₃_lt.le) (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m4)
      (fun w hwgt hwcap τ hτ hm => by
        rw [D.hKstr_eq] at hm; rcases hm with ((m1 | m2) | m3) | m4
        · rw [D.hK₁_eq'] at m1; exact hdisj_time_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) hwcap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.1, h.2]) m1
        · rw [D.hK₂_eq] at m2; exact hdisj_time_band D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) hwcap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.1, h.2]) m2
        · rw [D.hK₃_eq] at m3; exact hdisj_time_band D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) hwcap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inr hwgt) m3
        · rw [D.hK₄_eq] at m4; exact hdisj_time_band (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) hwcap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m4)
      D.hX₃_ic hw_end ⟨by norm_num, le_rfl⟩
  rw [div_self (by norm_num : (-(6 / 100 : ℝ) - -(8 / 100 : ℝ)) ≠ 0)] at hγ₃_1
  let w_2 : Euc4 := γ₃ 0
  have hw₂_cap : ‖w_2‖ ≤ D.R_cap := hγ₃_cap 0 ⟨le_rfl, zero_le_one⟩
  -- Step 5: Gap 2→3 (`[-10/100, -8/100]`) backward from `-8/100` to `-10/100`!
  have hgap23 := trace_gap_q'_5d hrq hsq hsq_lt hφq_W₀ D hw₂_cap (by norm_num) (by norm_num : -(10 / 100 : ℝ) < -(8 / 100 : ℝ)) (by norm_num)
    ⟨by norm_num, le_rfl⟩
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
  -- Step 6: Band 2 (`[-12/100, -10/100]`) backward from `-10/100` to `-12/100`!
  obtain ⟨γ₂, hγ₂_1, hγ₂_cap, hγ₂_R₂, hγ₂_const, hγ₂_d, hB2_tr⟩ :=
    trace_twist_band_q'_5d hrq hsq hsq_lt hφq_W₀ D D.hR₂_pos D.hR₂_lt (by norm_num) (by norm_num : -(12 / 100 : ℝ) < -(10 / 100 : ℝ)) (by norm_num)
      B.hV₂_props.1 B.hV₂_props.2.2.1 D.hXstr_2
      (fun w hw τ hτ hm => by
        rcases hm with (m1 | m3) | m4
        · rw [D.hK₁_eq'] at m1; exact hdisj_time_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) (hw.trans D.hR₂_lt.le) (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.1, h.2]) m1
        · rw [D.hK₃_eq] at m3; exact hdisj_time_band D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) (hw.trans D.hR₂_lt.le) (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m3
        · rw [D.hK₄_eq] at m4; exact hdisj_time_band (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) (hw.trans D.hR₂_lt.le) (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m4)
      (fun w hwgt hwcap τ hτ hm => by
        rw [D.hKstr_eq] at hm; rcases hm with ((m1 | m2) | m3) | m4
        · rw [D.hK₁_eq'] at m1; exact hdisj_time_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) hwcap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.1, h.2]) m1
        · rw [D.hK₂_eq] at m2; exact hdisj_time_band D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) hwcap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inr hwgt) m2
        · rw [D.hK₃_eq] at m3; exact hdisj_time_band D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) hwcap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m3
        · rw [D.hK₄_eq] at m4; exact hdisj_time_band (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) hwcap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m4)
      D.hX₂_ic hw₂_cap ⟨by norm_num, le_rfl⟩
  rw [div_self (by norm_num : (-(10 / 100 : ℝ) - -(12 / 100 : ℝ)) ≠ 0)] at hγ₂_1
  let w_1 : Euc4 := γ₂ 0
  have hw₁_cap : ‖w_1‖ ≤ D.R_cap := hγ₂_cap 0 ⟨le_rfl, zero_le_one⟩
  -- Step 7: Gap 1→2 (`[-14/100, -12/100]`) backward from `-12/100` to `-14/100`!
  have hgap12 := trace_gap_q'_5d hrq hsq hsq_lt hφq_W₀ D hw₁_cap (by norm_num) (by norm_num : -(14 / 100 : ℝ) < -(12 / 100 : ℝ)) (by norm_num)
    ⟨by norm_num, le_rfl⟩
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
    (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
  -- Chain Steps 1–7: from `t = 0` (`x_end`) back to `t = -T_14` (`T_14 = 12/100 - τ₄ > 0`) at `(w_1, -14/100)`!
  let T_14 : ℝ := (12 / 100 : ℝ) - τ₄
  have hT14_pos : 0 < T_14 := by dsimp [T_14]; linarith only [hτ₄_le]
  have hchain14 : (∀ t ∈ Set.Icc (-T_14) 0, D.Φ_str t x_end ∈ W₀) ∧
      D.Φ_str (-T_14) x_end = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_1, -(14 / 100 : ℝ)))) := by
    have hp1 : D.Φ_str (-(2 / 100 : ℝ)) x_end = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_end, -(2 / 100 : ℝ)))) := by
      have h := (hgap45 (-(2 / 100 : ℝ)) ⟨le_rfl, by norm_num⟩).1; rw [sub_zero, ← hx_end_eq] at h; exact h
    have hp2 : D.Φ_str (τ₄ - 2 / 100) x_end = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_end, -(4 / 100 : ℝ)))) := by
      rw [show τ₄ - 2 / 100 = τ₄ + -(2 / 100 : ℝ) by ring, ← D.hΦs_add, hp1]; exact hB4_end
    have hp3 : D.Φ_str (τ₄ - 4 / 100) x_end = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_end, -(6 / 100 : ℝ)))) := by
      rw [show τ₄ - 4 / 100 = (-(6 / 100 : ℝ) - -(4 / 100 : ℝ)) + (τ₄ - 2 / 100) by ring, ← D.hΦs_add, hp2]
      exact (hgap34 (-(6 / 100 : ℝ)) ⟨le_rfl, by norm_num⟩).1
    have hp4 : D.Φ_str (τ₄ - 6 / 100) x_end = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_2, -(8 / 100 : ℝ)))) := by
      rw [show τ₄ - 6 / 100 = (-(8 / 100 : ℝ) - -(6 / 100 : ℝ)) + (τ₄ - 4 / 100) by ring, ← D.hΦs_add, hp3]
      have h := (hB3_tr (-(8 / 100 : ℝ)) ⟨le_rfl, by norm_num⟩).1
      rwa [sub_self, zero_div] at h
    have hp5 : D.Φ_str (τ₄ - 8 / 100) x_end = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_2, -(10 / 100 : ℝ)))) := by
      rw [show τ₄ - 8 / 100 = (-(10 / 100 : ℝ) - -(8 / 100 : ℝ)) + (τ₄ - 6 / 100) by ring, ← D.hΦs_add, hp4]
      exact (hgap23 (-(10 / 100 : ℝ)) ⟨le_rfl, by norm_num⟩).1
    have hp6 : D.Φ_str (τ₄ - 10 / 100) x_end = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_1, -(12 / 100 : ℝ)))) := by
      rw [show τ₄ - 10 / 100 = (-(12 / 100 : ℝ) - -(10 / 100 : ℝ)) + (τ₄ - 8 / 100) by ring, ← D.hΦs_add, hp5]
      have h := (hB2_tr (-(12 / 100 : ℝ)) ⟨le_rfl, by norm_num⟩).1
      rwa [sub_self, zero_div] at h
    have hp7 : D.Φ_str (-T_14) x_end = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_1, -(14 / 100 : ℝ)))) := by
      rw [show -T_14 = (-(14 / 100 : ℝ) - -(12 / 100 : ℝ)) + (τ₄ - 10 / 100) by dsimp [T_14]; ring, ← D.hΦs_add, hp6]
      exact (hgap12 (-(14 / 100 : ℝ)) ⟨le_rfl, by norm_num⟩).1
    refine ⟨fun t ht => ?_, hp7⟩
    by_cases c1 : -(2 / 100 : ℝ) ≤ t
    · have h := (hgap45 t ⟨c1, ht.2⟩).2; rwa [sub_zero, ← hx_end_eq] at h
    · by_cases c2 : τ₄ - 2 / 100 ≤ t
      · rw [show t = (t + 2 / 100) + -(2 / 100 : ℝ) by ring, ← D.hΦs_add, hp1]
        exact hB4_W₀ (t + 2 / 100) ⟨by linarith only [c2], by linarith only [c1, hτ₄_b]⟩
      · by_cases c3 : τ₄ - 4 / 100 ≤ t
        · rw [show t = ((t - τ₄ - 2 / 100) - -(4 / 100 : ℝ)) + (τ₄ - 2 / 100) by ring, ← D.hΦs_add, hp2]
          exact (hgap34 (t - τ₄ - 2 / 100) ⟨by linarith only [c3], by linarith only [c2]⟩).2
        · by_cases c4 : τ₄ - 6 / 100 ≤ t
          · rw [show t = ((t - τ₄ - 2 / 100) - -(6 / 100 : ℝ)) + (τ₄ - 4 / 100) by ring, ← D.hΦs_add, hp3]
            exact (hB3_tr (t - τ₄ - 2 / 100) ⟨by linarith only [c4], by linarith only [c3]⟩).2
          · by_cases c5 : τ₄ - 8 / 100 ≤ t
            · rw [show t = ((t - τ₄ - 2 / 100) - -(8 / 100 : ℝ)) + (τ₄ - 6 / 100) by ring, ← D.hΦs_add, hp4]
              exact (hgap23 (t - τ₄ - 2 / 100) ⟨by linarith only [c5], by linarith only [c4]⟩).2
            · by_cases c6 : τ₄ - 10 / 100 ≤ t
              · rw [show t = ((t - τ₄ - 2 / 100) - -(10 / 100 : ℝ)) + (τ₄ - 8 / 100) by ring, ← D.hΦs_add, hp5]
                exact (hB2_tr (t - τ₄ - 2 / 100) ⟨by linarith only [c6], by linarith only [c5]⟩).2
              · rw [show t = ((t - τ₄ - 2 / 100) - -(12 / 100 : ℝ)) + (τ₄ - 10 / 100) by ring, ← D.hΦs_add, hp6]
                exact (hgap12 (t - τ₄ - 2 / 100) ⟨by dsimp [T_14] at ht; linarith only [ht.1], by linarith only [c6]⟩).2
  -- Switch `φ_q' → φ_q` at `τ = -14/100`: `w_1' := S4.symm w_1`!
  let w_1' : Euc4 := S4.symm w_1
  have hw₁'_norm : ‖w_1'‖ = ‖w_1‖ := by rw [← hS4_norm w_1', S4.apply_symm_apply]
  have h14_q : D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_1, -(14 / 100 : ℝ)))) =
      φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_1', -(14 / 100 : ℝ)))) := by
    rw [D.hφq'_symm, show w_1 = S4 w_1' from (S4.apply_symm_apply w_1).symm,
      ← signFlip5_γqMap k D.su D.sv s_q w_1' (-(14 / 100 : ℝ)), S5.symm_apply_apply]
  -- Split into Case A (`B.R₁_inner < ‖w_end‖`) vs Case B (`‖w_end‖ ≤ B.R₁_inner`)!
  by_cases hInner : B.R₁_inner < ‖w_end‖
  · -- **CASE A**: `w_end` completely misses Bands 3 & 2 (`R₃, R₂ < R₁_inner`), so `w_1 = w_end`!
    have hw2_eq : w_2 = w_end := hγ₃_const (lt_trans B.hRcap_bounds.2.2.2.2.2.2.1 hInner) 0
    have hw1_eq : w_1 = w_end := by
      have h1 : D.R₂ < ‖w_2‖ := hw2_eq ▸ lt_trans B.hRcap_bounds.2.2.2.2.2.1 hInner
      exact (hγ₂_const h1 0).trans hw2_eq
    have hw₁'_V0 : projV4 k w_1' = 0 := (hS4_presV w_1').mp (by rw [S4.apply_symm_apply, hw1_eq]; exact hV0)
    have hw₁'_ne0 : w_1' ≠ 0 := fun h0 => hne0 (by rw [← hw1_eq, ← S4.apply_symm_apply w_1, show S4.symm w_1 = 0 from h0, map_zero])
    -- Trace Band 1 (`[-16/100, -14/100]`) in `φ_q` (either `‖w_1'‖ ≤ R₁` via `exists_time_dep_flow_euc4` or `> R₁` vertical)!
    have hB1 : ∃ w_0 : Euc4, ‖w_0‖ ≤ D.R_cap ∧ projV4 k w_0 = 0 ∧ w_0 ≠ 0 ∧
        (∀ t ∈ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)),
          D.Φ_str (t - -(14 / 100 : ℝ)) (φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_1', -(14 / 100 : ℝ))))) ∈ W₀) ∧
        D.Φ_str (-(2 / 100 : ℝ)) (φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_1', -(14 / 100 : ℝ))))) =
          φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -(16 / 100 : ℝ)))) := by
      by_cases hle1 : ‖w_1'‖ ≤ D.R₁
      · obtain ⟨γ₁, hγ₁_1, hγ₁_cont, hγ₁_bd, hγ₁_d⟩ :=
          exists_time_dep_flow_euc4 D.hR₁_pos B.hV₁_props.1 B.hV₁_props.2.2.1 ⟨zero_le_one, le_rfl⟩ hle1
        let c₁ : ℝ → M := fun τ => φ_q.symm (γqMap k s_q (joinLastEuc 4 (γ₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ))), τ)))
        have hsc : ∀ τ ∈ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)),
            (τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun τ hτ =>
          ⟨div_nonneg (by linarith only [hτ.1]) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith only [hτ.2])⟩
        have hc₁_eq' : ∀ τ, c₁ τ = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (S4 (γ₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ)))), τ))) := fun τ => by
          dsimp [c₁]; rw [D.hφq'_symm, ← signFlip5_γqMap k D.su D.sv s_q _ τ, S5.symm_apply_apply]
        have hc₁_W₀ : ∀ τ ∈ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)), c₁ τ ∈ W₀ := fun τ hτ => by
          rw [hc₁_eq' τ]
          exact (mem_W0_of_γq_q' hrq hφq_W₀ D (by rw [hS4_norm]; exact (hγ₁_bd _ (hsc τ hτ)).trans D.hR₁_lt.le)
            (by linarith only [hτ.1]) (by linarith only [hτ.2])).1
        have hc₁_cont : ContinuousOn c₁ (Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))) := by
          have hy : ContinuousOn (fun τ => γqMap k s_q (joinLastEuc 4 (γ₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ))), τ)))
              (Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))) :=
            (contDiff_γqMap k s_q).continuous.comp_continuousOn ((joinLastEuc 4).continuous.comp_continuousOn
              ((hγ₁_cont.comp ((continuous_id.sub continuous_const).div_const _).continuousOn hsc).prodMk continuousOn_id))
          exact φ_q.continuousOn_symm.comp hy fun τ hτ => by
            have hb := (D.hγq_tgt_of_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) _
              ⟨_, ⟨⟨γ₁ _, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hγ₁_bd _ (hsc τ hτ), hτ⟩, rfl⟩, rfl⟩).1
            exact hcb_q (Metric.closedBall_subset_closedBall (by linarith only [hrq]) (Metric.ball_subset_closedBall hb))
        have hX₁_ic := D.hX₁_ic γ₁ hγ₁_d hγ₁_bd
        have hc₁_ic : D.X_str_cut.IsIntegralCurve c₁ (Set.Ioo (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))) := by
          refine ⟨hX₁_ic.1, fun τ hτ e he hmem => ?_⟩
          have h1 := hX₁_ic.2 τ hτ e he hmem
          have hk₁ : c₁ τ ∈ D.K₁ := by
            rw [D.hK₁_eq]
            exact ⟨_, ⟨_, ⟨⟨γ₁ _, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hγ₁_bd _ (hsc τ ⟨hτ.1.le, hτ.2.le⟩), ⟨hτ.1.le, hτ.2.le⟩⟩, rfl⟩, rfl⟩, rfl⟩
          have hcv : chartVec e D.X_str_cut.toFun (e (c₁ τ)) = chartVec e D.X₁.toFun (e (c₁ τ)) := by
            dsimp only [chartVec]
            rw [e.left_inv hmem, D.hXstrcut_eq _ (hc₁_W₀ τ ⟨hτ.1.le, hτ.2.le⟩), D.hXstr_1 _ fun hm => by
              rcases hm with (m2 | m3) | m4
              · exact Set.disjoint_left.mp D.h12 hk₁ m2
              · exact Set.disjoint_left.mp D.h13 hk₁ m3
              · exact Set.disjoint_left.mp D.h14 hk₁ m4]
          rwa [← hcv] at h1
        have hflow := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
          (by norm_num : -(16 / 100 : ℝ) < -(14 / 100 : ℝ)) hc₁_cont hc₁_ic (t_start := 0) (x := c₁ (-(16 / 100 : ℝ))) (by rw [D.hΦs0])
        have h14_eq : D.Φ_str (2 / 100 : ℝ) (c₁ (-(16 / 100 : ℝ))) = φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_1', -(14 / 100 : ℝ)))) := by
          have := hflow (-(14 / 100 : ℝ)) ⟨by norm_num, le_rfl⟩
          rw [zero_add, show -(14 / 100 : ℝ) - -(16 / 100 : ℝ) = 2 / 100 by ring] at this
          rw [this]; dsimp [c₁]; rw [div_self (by norm_num), hγ₁_1]
        have hV0_0 : projV4 k (γ₁ 0) = 0 := by
          have h := time_dep_ode_presV B.hV₁_props.2.2.2.1 hγ₁_d ⟨zero_le_one, le_rfl⟩
          rw [hγ₁_1, hw₁'_V0] at h; exact h.symm
        have hne_0 : γ₁ 0 ≠ 0 := (time_dep_ode_ne_zero D.hR₁_pos B.hV₁_props.1 B.hV₁_props.2.2.2.2 hγ₁_bd hγ₁_d).mpr (hγ₁_1 ▸ hw₁'_ne0)
        refine ⟨γ₁ 0, (hγ₁_bd 0 ⟨le_rfl, zero_le_one⟩).trans D.hR₁_lt.le, hV0_0, hne_0, fun t ht => ?_, ?_⟩
        · rw [← h14_eq, D.hΦs_add, show t - -(14 / 100 : ℝ) + 2 / 100 = t - -(16 / 100 : ℝ) by ring]
          have := hflow t ht; rw [zero_add] at this; rw [this]; exact hc₁_W₀ t ht
        · rw [← h14_eq, D.hΦs_add, show -(2 / 100 : ℝ) + 2 / 100 = 0 by ring, D.hΦs0]
          dsimp [c₁]; rw [sub_self, zero_div]
      · push Not at hle1
        have hw1_gt : D.R₁ < ‖w_1‖ := by rwa [← hw₁'_norm]
        let c₁ : ℝ → M := fun τ => D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_1, τ)))
        have hc₁_W₀ : ∀ τ ∈ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)), c₁ τ ∈ W₀ := fun τ hτ =>
          (mem_W0_of_γq_q' hrq hφq_W₀ D hw₁_cap (by linarith only [hτ.1]) (by linarith only [hτ.2])).1
        have hvert := gammaQ_vertical_isIntegralCurve_5d hrq hsq (by norm_num : -(1 / 4 : ℝ) < -(16 / 100 : ℝ)) (by norm_num : -(14 / 100 : ℝ) ≤ 0)
          D.hφq'_ma D.hcb_q' (by linarith only [hw₁_cap, D.hRcap_rq, hsq, hsq_lt])
          (fun τ hτ => D.hφq'_X _ (Metric.closedBall_subset_closedBall (by linarith only [hrq])
            (Metric.ball_subset_closedBall (mem_W0_of_γq_q' hrq hφq_W₀ D hw₁_cap (by linarith only [hτ.1]) (by linarith only [hτ.2])).2)))
        have hc₁_ic : D.X_str_cut.IsIntegralCurve c₁ (Set.Ioo (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))) := by
          refine ⟨hvert.2.1, fun τ hτ e he hmem => ?_⟩
          have h1 := hvert.2.2 τ hτ e he hmem
          have hnotK : c₁ τ ∉ D.K_str := by
            rw [D.hKstr_eq]; rintro (((m1 | m2) | m3) | m4)
            · rw [D.hK₁_eq'] at m1; exact hdisj_time_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) hw₁_cap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inr hw1_gt) m1
            · rw [D.hK₂_eq] at m2; exact hdisj_time_band D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) hw₁_cap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m2
            · rw [D.hK₃_eq] at m3; exact hdisj_time_band D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) hw₁_cap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m3
            · rw [D.hK₄_eq] at m4; exact hdisj_time_band (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) hw₁_cap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m4
          have hcv : chartVec e D.X_str_cut.toFun (e (c₁ τ)) = chartVec e X.toFun (e (c₁ τ)) := by
            dsimp only [chartVec]; rw [e.left_inv hmem, D.hXstrcut_eq _ (hc₁_W₀ τ ⟨hτ.1.le, hτ.2.le⟩), D.hXstr_out _ hnotK]
          rwa [← hcv] at h1
        have hflow := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
          (by norm_num : -(16 / 100 : ℝ) < -(14 / 100 : ℝ)) hvert.1 hc₁_ic (t_start := 0) (x := c₁ (-(16 / 100 : ℝ))) (by rw [D.hΦs0])
        have h14_eq' : D.Φ_str (2 / 100 : ℝ) (c₁ (-(16 / 100 : ℝ))) = φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_1', -(14 / 100 : ℝ)))) := by
          have := hflow (-(14 / 100 : ℝ)) ⟨by norm_num, le_rfl⟩
          rw [zero_add, show -(14 / 100 : ℝ) - -(16 / 100 : ℝ) = 2 / 100 by ring] at this
          rw [this]; exact h14_q
        have h16_q : c₁ (-(16 / 100 : ℝ)) = φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_1', -(16 / 100 : ℝ)))) := by
          dsimp [c₁]; rw [D.hφq'_symm, show w_1 = S4 w_1' from (S4.apply_symm_apply w_1).symm,
            ← signFlip5_γqMap k D.su D.sv s_q w_1' _, S5.symm_apply_apply]
        refine ⟨w_1', by rwa [hw₁'_norm], hw₁'_V0, hw₁'_ne0, fun t ht => ?_, ?_⟩
        · rw [← h14_eq', D.hΦs_add, show t - -(14 / 100 : ℝ) + 2 / 100 = t - -(16 / 100 : ℝ) by ring]
          have := hflow t ht; rw [zero_add] at this; rw [this]; exact hc₁_W₀ t ht
        · rw [← h14_eq', D.hΦs_add, show -(2 / 100 : ℝ) + 2 / 100 = 0 by ring, D.hΦs0, h16_q]
    obtain ⟨w_0, hw₀_cap, hw₀_V0, hw₀_ne0, hB1_W₀, hB1_end⟩ := hB1
    -- Gap `[-18/100, -16/100]` backward from `-16/100` to `-18/100`!
    have hgap0 := trace_gap_q'_5d hrq hsq hsq_lt hφq_W₀ D (w_g := S4 w_0) (by rw [hS4_norm]; exact hw₀_cap)
      le_rfl (by norm_num : -(18 / 100 : ℝ) < -(16 / 100 : ℝ)) (by norm_num) ⟨by norm_num, le_rfl⟩
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
    have hq_eq_16 : D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (S4 w_0, -(16 / 100 : ℝ)))) =
        φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -(16 / 100 : ℝ)))) := by
      rw [D.hφq'_symm, ← signFlip5_γqMap k D.su D.sv s_q w_0 _, S5.symm_apply_apply]
    have hq_eq_18 : D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (S4 w_0, -(18 / 100 : ℝ)))) =
        φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))) := by
      rw [D.hφq'_symm, ← signFlip5_γqMap k D.su D.sv s_q w_0 _, S5.symm_apply_apply]
    refine ⟨T_14 + 4 / 100, by linarith only [hT14_pos], fun t ht => ?_, Or.inl ⟨w_0, hw₀_cap, hw₀_V0, hw₀_ne0, ?_⟩⟩
    · by_cases c1 : -T_14 ≤ t
      · exact hchain14.1 t ⟨c1, ht.2⟩
      · by_cases c2 : -(T_14 + 2 / 100) ≤ t
        · rw [show t = ((t + T_14 - 14 / 100) - -(14 / 100 : ℝ)) + (-T_14) by ring, ← D.hΦs_add, hchain14.2, h14_q]
          exact hB1_W₀ (t + T_14 - 14 / 100) ⟨by linarith only [c2], by linarith only [c1]⟩
        · have h16 : D.Φ_str (-(T_14 + 2 / 100)) x_end = φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -(16 / 100 : ℝ)))) := by
            rw [show -(T_14 + 2 / 100) = -(2 / 100 : ℝ) + (-T_14) by ring, ← D.hΦs_add, hchain14.2, h14_q]; exact hB1_end
          rw [show t = ((t + T_14 - 14 / 100) - -(16 / 100 : ℝ)) + (-(T_14 + 2 / 100)) by ring, ← D.hΦs_add, h16, ← hq_eq_16]
          exact (hgap0 (t + T_14 - 14 / 100) ⟨by linarith only [ht.1], by linarith only [c2]⟩).2
    · have h16 : D.Φ_str (-(T_14 + 2 / 100)) x_end = φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -(16 / 100 : ℝ)))) := by
        rw [show -(T_14 + 2 / 100) = -(2 / 100 : ℝ) + (-T_14) by ring, ← D.hΦs_add, hchain14.2, h14_q]; exact hB1_end
      rw [show -(T_14 + 4 / 100) = (-(18 / 100 : ℝ) - -(16 / 100 : ℝ)) + (-(T_14 + 2 / 100)) by ring, ← D.hΦs_add, h16, ← hq_eq_16]
      rw [(hgap0 (-(18 / 100 : ℝ)) ⟨le_rfl, by norm_num⟩).1, hq_eq_18]
  · -- **CASE B**: `‖w_end‖ ≤ B.R₁_inner`!
    push Not at hInner
    have hw2_in : ‖w_2‖ ≤ B.R₁_inner := by
      by_cases h3 : ‖w_end‖ ≤ D.R₃
      · exact (hγ₃_R₃ h3 0 ⟨le_rfl, zero_le_one⟩).trans B.hRcap_bounds.2.2.2.2.2.2.1.le
      · dsimp [w_2]; rw [hγ₃_const (lt_of_not_ge h3) 0]; exact hInner
    have hw1_in : ‖w_1‖ ≤ B.R₁_inner := by
      by_cases h2 : ‖w_2‖ ≤ D.R₂
      · exact (hγ₂_R₂ h2 0 ⟨le_rfl, zero_le_one⟩).trans B.hRcap_bounds.2.2.2.2.2.1.le
      · dsimp [w_1]; rw [hγ₂_const (lt_of_not_ge h2) 0]; exact hw2_in
    have hw₁'_in : w_1' ∈ Metric.closedBall (0 : Euc4) B.R₁_inner := by
      rw [Metric.mem_closedBall, dist_zero_right, hw₁'_norm]; exact hw1_in
    obtain ⟨hH₁_bd, u, hu_dom, hP₀_eq, hEu_P₀, hEu_sm, hP₀_sm, hτu_gt, hseg0_out⟩ := B.hR₁inner_back w_1' hw₁'_in
    -- Prove `projU4 k u ≠ 0` by contradiction using `hH₁_presU` + forward `projU4`-invariance of Bands 2 & 3!
    have hu_U_ne : projU4 k u ≠ 0 := by
      intro hu0
      have hw1'_U : projU4 k w_1' = 0 := by
        have h := B.hH₁_extra.2.2 u hu_dom hu0
        rw [hP₀_eq, B.hH₁_extra.2.1 1 w_1'] at h; exact h
      have hw1_U : projU4 k w_1 = 0 := by
        rw [show w_1 = S4 w_1' from (S4.apply_symm_apply w_1).symm]; exact (hS4_presU w_1').mpr hw1'_U
      have hw2_U : projU4 k w_2 = 0 := by
        have h := (time_dep_ode_presU D.hRcap_pos B.hV₂_props.1 B.hV₂_props.2.2.2.1 hγ₂_cap hγ₂_d).mp hw1_U
        rwa [hγ₂_1] at h
      have hwend_U : projU4 k w_end = 0 := by
        have h := (time_dep_ode_presU D.hRcap_pos B.hV₃_props.1 B.hV₃_props.2.2.2.1 hγ₃_cap hγ₃_d).mp hw2_U
        rwa [hγ₃_1] at h
      have h0 : w_end = 0 := by rw [← projU4_add_projV4 k w_end, hwend_U, hV0, add_zero]
      exact hne0 h0
    have hEu_U_ne : projU4 k (D.E_in u) ≠ 0 := by
      intro h0; apply hu_U_ne
      have h1 : D.E_in u = expScale4 k D.t_in u := D.hEin_eq u
      rw [h1] at h0; dsimp only [expScale4] at h0
      rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
    -- Band 1 via `D.H₁ (s, w_0)` (`w_0 := B.H₁inv (1, w_1') = D.P₀ (D.E_in u)`), Gap `[-18/100, -16/100]`, then `Φ₀` back to `s_p`!
    let w_0 : Euc4 := B.H₁inv (1, w_1')
    have hw₀_cb : w_0 ∈ Metric.closedBall (0 : Euc4) (D.R₁ / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have := hH₁_bd 0 ⟨le_rfl, zero_le_one⟩; rwa [D.hH₁_0] at this
    let γ₁ : ℝ → Euc4 := fun s => D.H₁ (s, w_0)
    have hγ₁_ic := D.hX₁_ic γ₁ (fun s hs => D.hH₁_deriv_raw w_0 hw₀_cb s hs (hH₁_bd s hs))
      (fun s hs => (hH₁_bd s hs).trans (by linarith only [D.hR₁_pos]))
    let c₁ : ℝ → M := fun τ => φ_q.symm (γqMap k s_q (joinLastEuc 4 (γ₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ))), τ)))
    have hsc : ∀ τ ∈ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)),
        (τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun τ hτ =>
      ⟨div_nonneg (by linarith only [hτ.1]) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith only [hτ.2])⟩
    have hc₁_eq' : ∀ τ, c₁ τ = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (S4 (γ₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ)))), τ))) := fun τ => by
      dsimp [c₁]; rw [D.hφq'_symm, ← signFlip5_γqMap k D.su D.sv s_q _ τ, S5.symm_apply_apply]
    have hc₁_W₀ : ∀ τ ∈ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)), c₁ τ ∈ W₀ := fun τ hτ => by
      rw [hc₁_eq' τ]
      exact (mem_W0_of_γq_q' hrq hφq_W₀ D (by rw [hS4_norm]; linarith only [hH₁_bd _ (hsc τ hτ), D.hR₁_pos, D.hR₁_lt])
        (by linarith only [hτ.1]) (by linarith only [hτ.2])).1
    have hc₁_cont : ContinuousOn c₁ (Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))) := by
      have hy : Continuous (fun τ : ℝ => γqMap k s_q (joinLastEuc 4 (γ₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ))), τ))) :=
        (contDiff_γqMap k s_q).continuous.comp ((joinLastEuc 4).continuous.comp
          ((D.hH₁_sm.continuous.comp (((continuous_id.sub continuous_const).div_const _).prodMk continuous_const)).prodMk continuous_id))
      exact φ_q.continuousOn_symm.comp hy.continuousOn fun τ hτ => by
        let uτ : ℝ := (τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ))
        have hb := (D.hγq_tgt_of_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num)
          (γqMap k s_q (joinLastEuc 4 (γ₁ uτ, τ)))
          ⟨_, ⟨⟨γ₁ uτ, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hH₁_bd uτ (hsc τ hτ), D.hR₁_pos], hτ⟩, rfl⟩, rfl⟩).1
        exact hcb_q (Metric.closedBall_subset_closedBall (by linarith only [hrq]) (Metric.ball_subset_closedBall hb))
    have hc₁_ic : D.X_str_cut.IsIntegralCurve c₁ (Set.Ioo (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))) := by
      refine ⟨hγ₁_ic.1, fun τ hτ e he hmem => ?_⟩
      have h1 := hγ₁_ic.2 τ hτ e he hmem
      have hk₁ : c₁ τ ∈ D.K₁ := by
        rw [D.hK₁_eq]
        exact ⟨_, ⟨_, ⟨⟨γ₁ _, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hH₁_bd _ (hsc τ ⟨hτ.1.le, hτ.2.le⟩), D.hR₁_pos], ⟨hτ.1.le, hτ.2.le⟩⟩, rfl⟩, rfl⟩, rfl⟩
      have hcv : chartVec e D.X_str_cut.toFun (e (c₁ τ)) = chartVec e D.X₁.toFun (e (c₁ τ)) := by
        dsimp only [chartVec]
        rw [e.left_inv hmem, D.hXstrcut_eq _ (hc₁_W₀ τ ⟨hτ.1.le, hτ.2.le⟩), D.hXstr_1 _ fun hm => by
          rcases hm with (m2 | m3) | m4
          · exact Set.disjoint_left.mp D.h12 hk₁ m2
          · exact Set.disjoint_left.mp D.h13 hk₁ m3
          · exact Set.disjoint_left.mp D.h14 hk₁ m4]
      rwa [← hcv] at h1
    have hflow1 := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
      (by norm_num : -(16 / 100 : ℝ) < -(14 / 100 : ℝ)) hc₁_cont hc₁_ic (t_start := 0) (x := c₁ (-(16 / 100 : ℝ))) (by rw [D.hΦs0])
    have h14_eq1 : D.Φ_str (2 / 100 : ℝ) (c₁ (-(16 / 100 : ℝ))) = φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_1', -(14 / 100 : ℝ)))) := by
      have := hflow1 (-(14 / 100 : ℝ)) ⟨by norm_num, le_rfl⟩
      rw [zero_add, show -(14 / 100 : ℝ) - -(16 / 100 : ℝ) = 2 / 100 by ring] at this
      rw [this]; dsimp [c₁, γ₁]; rw [div_self (by norm_num), B.hH₁_extra.2.1 1 w_1']
    have h16_eq : D.Φ_str (-(T_14 + 2 / 100)) x_end = φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -(16 / 100 : ℝ)))) := by
      have hstep : D.Φ_str (-(2 / 100 : ℝ)) (φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_1', -(14 / 100 : ℝ))))) = c₁ (-(16 / 100 : ℝ)) := by
        rw [← h14_eq1, D.hΦs_add, neg_add_cancel, D.hΦs0]
      rw [show -(T_14 + 2 / 100) = -(2 / 100 : ℝ) + (-T_14) by ring, ← D.hΦs_add, hchain14.2, h14_q, hstep]
      dsimp [c₁, γ₁]; rw [sub_self, zero_div, D.hH₁_0]
    -- Gap `[-18/100, -16/100]` backward to `(w_0, -18/100)`!
    have hw₀_cap : ‖w_0‖ ≤ D.R_cap := by
      have := hH₁_bd 0 ⟨le_rfl, zero_le_one⟩; rw [D.hH₁_0] at this; linarith only [this, D.hR₁_pos, D.hR₁_lt]
    have hgap0 := trace_gap_q'_5d hrq hsq hsq_lt hφq_W₀ D (w_g := S4 w_0) (by rw [hS4_norm]; exact hw₀_cap)
      le_rfl (by norm_num : -(18 / 100 : ℝ) < -(16 / 100 : ℝ)) (by norm_num) ⟨by norm_num, le_rfl⟩
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
    have hq_eq_16 : D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (S4 w_0, -(16 / 100 : ℝ)))) =
        φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -(16 / 100 : ℝ)))) := by
      rw [D.hφq'_symm, ← signFlip5_γqMap k D.su D.sv s_q w_0 _, S5.symm_apply_apply]
    have hq_eq_18 : D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (S4 w_0, -(18 / 100 : ℝ)))) =
        φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))) := by
      rw [D.hφq'_symm, ← signFlip5_γqMap k D.su D.sv s_q w_0 _, S5.symm_apply_apply]
    have h18_eq : D.Φ_str (-(T_14 + 4 / 100)) x_end = φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))) := by
      rw [show -(T_14 + 4 / 100) = (-(18 / 100 : ℝ) - -(16 / 100 : ℝ)) + (-(T_14 + 2 / 100)) by ring,
        ← D.hΦs_add, h16_eq, ← hq_eq_16, (hgap0 (-(18 / 100 : ℝ)) ⟨le_rfl, by norm_num⟩).1, hq_eq_18]
    -- Finally, `Φ₀` back along `[0, τ₀ (E_in u) - 18/100]` (completely disjoint from `D.K_str`!) to `φ_p.symm (E_in u, s_p)`!
    let w_p : Euc4 := D.E_in u
    let x_p : M := φ_p.symm (insertCoord k (w_p, s_p))
    have hhit := D.hP₀_hit w_p hEu_P₀
    have hback18 : Φ₀ (D.τ₀ w_p - 18 / 100) x_p = φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))) := by
      have hstep : Φ₀ (D.τ₀ w_p - 18 / 100) x_p = Φ₀ (-(18 / 100 : ℝ)) (φ_q.symm (insertCoord k (D.P₀ w_p, s_q))) := by
        rw [← hhit.2.2, hΦ₀_add]; congr 1; ring
      rw [hstep, show D.P₀ w_p = w_0 from hP₀_eq]
      have huniq : Φ₀ (-(18 / 100 : ℝ)) (φ_q.symm (insertCoord k (w_0, s_q))) =
          φ_q.symm (insertCoord k (expScale4 k (-(18 / 100 : ℝ)) w_0, s_q * Real.exp (-2 * -(18 / 100 : ℝ)))) := by
        have hseg := gammaQ_vertical_isIntegralCurve_5d hrq hsq (by norm_num : -(1 / 4 : ℝ) < -(18 / 100 : ℝ)) le_rfl
          hφq_ma hcb_q (by linarith only [hw₀_cap, D.hRcap_rq, hsq, hsq_lt])
          (fun τ hτ => hφq_X _ (Metric.closedBall_subset_closedBall (by linarith only [hrq])
            (Metric.ball_subset_closedBall (D.hγq_tgt_of_band D.hRcap_pos le_rfl (by norm_num) le_rfl _
              ⟨_, ⟨⟨w_0, τ⟩, ⟨by rwa [Metric.mem_closedBall, dist_zero_right], ⟨hτ.1.le, hτ.2.le⟩⟩, rfl⟩, rfl⟩).1)))
        have hic0 : X_cut₀.IsIntegralCurve (fun τ => φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, τ)))) (Set.Ioo (-(18 / 100 : ℝ)) 0) := by
          refine ⟨hseg.2.1, fun τ hτ e he hmem => ?_⟩
          have h1 := hseg.2.2 τ hτ e he hmem
          have hW : φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, τ))) ∈ W₀ := by
            have hb := (D.hγq_tgt_of_band D.hRcap_pos le_rfl (by norm_num) le_rfl _
              ⟨_, ⟨⟨w_0, τ⟩, ⟨by rwa [Metric.mem_closedBall, dist_zero_right], ⟨hτ.1.le, hτ.2.le⟩⟩, rfl⟩, rfl⟩).1
            exact hφq_W₀ ⟨_, Metric.closedBall_subset_closedBall (by linarith only [hrq]) (Metric.ball_subset_closedBall hb), rfl⟩
          have hcv : chartVec e X_cut₀.toFun (e (φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, τ))))) =
              chartVec e X.toFun (e (φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, τ))))) := by
            dsimp only [chartVec]; rw [e.left_inv hmem, hXcut₀_eq _ hW]
          rwa [← hcv] at h1
        have hfl := flow_eq_of_isIntegralCurve_Icc hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
          (by norm_num : -(18 / 100 : ℝ) < 0) hseg.1 hic0 (t_start := 0) (x := φ_q.symm (γqMap k s_q (joinLastEuc 4 (w_0, -(18 / 100 : ℝ))))) (by rw [hΦ₀0])
        have h0eq := hfl 0 ⟨by norm_num, le_rfl⟩
        rw [zero_add, zero_sub, neg_neg] at h0eq
        have hγ0 : γqMap k s_q (joinLastEuc 4 (w_0, 0)) = insertCoord k (w_0, s_q) := by
          change insertCoord k (expScale4 k (splitLastEuc 4 (joinLastEuc 4 (w_0, (0 : ℝ)))).2
            (splitLastEuc 4 (joinLastEuc 4 (w_0, (0 : ℝ)))).1,
            s_q * Real.exp (-2 * (splitLastEuc 4 (joinLastEuc 4 (w_0, (0 : ℝ)))).2)) = insertCoord k (w_0, s_q)
          rw [splitLastEuc_joinLastEuc, expScale4_zero, mul_zero, Real.exp_zero, mul_one]
        rw [hγ0] at h0eq
        have hinv := congrArg (Φ₀ (-(18 / 100 : ℝ))) h0eq.symm
        rw [hΦ₀_add, neg_add_cancel, hΦ₀0] at hinv
        have hγ18 : γqMap k s_q (joinLastEuc 4 (w_0, -(18 / 100 : ℝ))) =
            insertCoord k (expScale4 k (-(18 / 100 : ℝ)) w_0, s_q * Real.exp (-2 * -(18 / 100 : ℝ))) := by
          change insertCoord k (expScale4 k (splitLastEuc 4 (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))).2
            (splitLastEuc 4 (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))).1,
            s_q * Real.exp (-2 * (splitLastEuc 4 (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))).2)) = _
          rw [splitLastEuc_joinLastEuc]
        rwa [hγ18] at hinv
      have hγ18 : γqMap k s_q (joinLastEuc 4 (w_0, -(18 / 100 : ℝ))) =
          insertCoord k (expScale4 k (-(18 / 100 : ℝ)) w_0, s_q * Real.exp (-2 * -(18 / 100 : ℝ))) := by
        change insertCoord k (expScale4 k (splitLastEuc 4 (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))).2
          (splitLastEuc 4 (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))).1,
          s_q * Real.exp (-2 * (splitLastEuc 4 (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))).2)) = _
        rw [splitLastEuc_joinLastEuc]
      rwa [hγ18]
    have h0A_ic : D.X_str_cut.IsIntegralCurve (fun t => Φ₀ t x_p) (Set.Ioo 0 (D.τ₀ w_p - 18 / 100)) := by
      refine ⟨(hΦ₀_curve x_p).1.mono (Set.subset_univ _), fun t ht e he hmem => ?_⟩
      have h1 := (hΦ₀_curve x_p).2 t trivial e he hmem
      have hW : Φ₀ t x_p ∈ W₀ := hhit.2.1 t ⟨ht.1.le, by linarith only [ht.2]⟩
      have hcv : chartVec e D.X_str_cut.toFun (e (Φ₀ t x_p)) = chartVec e X_cut₀.toFun (e (Φ₀ t x_p)) := by
        dsimp only [chartVec]; rw [e.left_inv hmem, D.hXstrcut_eq _ hW, D.hXstr_out _ (hseg0_out t ⟨ht.1.le, ht.2.le⟩), hXcut₀_eq _ hW]
      rwa [← hcv] at h1
    have hflow0A := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
      (by linarith only [hτu_gt] : (0 : ℝ) < D.τ₀ w_p - 18 / 100)
      (hΦ₀_sm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn h0A_ic
      (t_start := 0) (x := x_p) (by change D.Φ_str 0 x_p = Φ₀ 0 x_p; rw [D.hΦs0, hΦ₀0])
    have hstr_0A : ∀ t ∈ Set.Icc (0 : ℝ) (D.τ₀ w_p - 18 / 100), D.Φ_str t x_p = Φ₀ t x_p := fun t ht => by
      have := hflow0A t ht; rwa [zero_add, sub_zero] at this
    let T_b : ℝ := (T_14 + 4 / 100) + (D.τ₀ w_p - 18 / 100)
    have hTb_pos : 0 < T_b := by dsimp [T_b]; linarith only [hT14_pos, hτu_gt]
    refine ⟨T_b, hTb_pos, fun t ht => ?_, Or.inr ⟨w_p, hEu_sm, hEu_U_ne, ?_⟩⟩
    · by_cases c1 : -T_14 ≤ t
      · exact hchain14.1 t ⟨c1, ht.2⟩
      · by_cases c2 : -(T_14 + 2 / 100) ≤ t
        · rw [show t = ((t + T_14 - 14 / 100) - -(16 / 100 : ℝ)) + (-(T_14 + 2 / 100)) by ring, ← D.hΦs_add]
          have hstep : D.Φ_str (-(T_14 + 2 / 100)) x_end = c₁ (-(16 / 100 : ℝ)) := by
            rw [h16_eq]; dsimp [c₁, γ₁]; rw [sub_self, zero_div, D.hH₁_0]
          rw [hstep]
          have := hflow1 (t + T_14 - 14 / 100) ⟨by linarith only [c2], by linarith only [c1]⟩
          rw [zero_add] at this; rw [this]; exact hc₁_W₀ _ ⟨by linarith only [c2], by linarith only [c1]⟩
        · by_cases c3 : -(T_14 + 4 / 100) ≤ t
          · rw [show t = ((t + T_14 - 14 / 100) - -(16 / 100 : ℝ)) + (-(T_14 + 2 / 100)) by ring, ← D.hΦs_add, h16_eq, ← hq_eq_16]
            exact (hgap0 (t + T_14 - 14 / 100) ⟨by linarith only [c3], by linarith only [c2]⟩).2
          · have hback : D.Φ_str (D.τ₀ w_p - 18 / 100) x_p = D.Φ_str (-(T_14 + 4 / 100)) x_end := by
              rw [hstr_0A _ ⟨by linarith only [hτu_gt], le_rfl⟩, hback18, h18_eq]
            have hEq : D.Φ_str t x_end = Φ₀ (t + T_b) x_p := by
              rw [← hstr_0A (t + T_b) ⟨by linarith only [ht.1], by dsimp [T_b]; linarith only [c3]⟩]
              calc D.Φ_str t x_end = D.Φ_str (t + (T_14 + 4 / 100)) (D.Φ_str (-(T_14 + 4 / 100)) x_end) := by
                      rw [D.hΦs_add]; congr 1; ring
                _ = D.Φ_str (t + (T_14 + 4 / 100)) (D.Φ_str (D.τ₀ w_p - 18 / 100) x_p) := by rw [← hback]
                _ = D.Φ_str (t + T_b) x_p := by rw [D.hΦs_add]; congr 1; dsimp [T_b]; ring
            rw [hEq]; exact hhit.2.1 (t + T_b) ⟨by linarith only [ht.1], by dsimp [T_b]; linarith only [c3]⟩
    · have hback : D.Φ_str (D.τ₀ w_p - 18 / 100) x_p = D.Φ_str (-(T_14 + 4 / 100)) x_end := by
        rw [hstr_0A _ ⟨by linarith only [hτu_gt], le_rfl⟩, hback18, h18_eq]
      calc D.Φ_str (-T_b) x_end = D.Φ_str (-(D.τ₀ w_p - 18 / 100)) (D.Φ_str (-(T_14 + 4 / 100)) x_end) := by
              rw [D.hΦs_add]; congr 1; dsimp [T_b]; ring
        _ = D.Φ_str (-(D.τ₀ w_p - 18 / 100)) (D.Φ_str (D.τ₀ w_p - 18 / 100) x_p) := by rw [← hback]
        _ = x_p := by rw [D.hΦs_add, neg_add_cancel, D.hΦs0]

/-- **Forward Exit of `D.K_str` (`trace_forward_Kstr_to_tau0_5d`)**:
Every point `x ∈ D.K_str` flows forward under `D.Φ_str` inside `W₀` to the `τ = 0` cross-section
`D.φ_q'.symm (insertCoord k (w_end, s_q))` with `‖w_end‖ ≤ D.R_cap`! -/
theorem trace_forward_Kstr_to_tau0_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M} (hW₀_open : IsOpen W₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x) (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {q : M} {r_p r_q s_p s_q T₀ : ℝ}
    (hrq : 0 < r_q) (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    (B : FourBandBackData D)
    {x : M} (hx : x ∈ D.K_str) :
    ∃ (t_f : ℝ) (w_end : Euc4), 0 < t_f ∧ ‖w_end‖ ≤ D.R_cap ∧
      (∀ t ∈ Set.Icc (0 : ℝ) t_f, D.Φ_str t x ∈ W₀) ∧
      D.Φ_str t_f x = D.φ_q'.symm (insertCoord k (w_end, s_q)) := by
  classical
  let S4 := signFlip4 k D.su D.sv
  let S5 := signFlip5 k D.su D.sv
  have hS4_norm : ∀ w : Euc4, ‖S4 w‖ = ‖w‖ := fun w => by
    have hsq' : ‖S4 w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖if i.1 = 0 ∧ D.su ∧ 0 < k.1 then -w i else if i.1 = 3 ∧ D.sv ∧ k.1 < 4 then -w i else w i‖ ^ 2 = ‖w i‖ ^ 2
      split_ifs <;> simp
    nlinarith only [hsq', norm_nonneg (S4 w), norm_nonneg w]
  have hdisj_time_band : ∀ {R a b : ℝ} {w : Euc4} {τ : ℝ},
      0 < R → R ≤ D.R_cap → -(1 / 4 : ℝ) < a → b ≤ 0 → ‖w‖ ≤ D.R_cap → -(1 / 4 : ℝ) < τ → τ ≤ 0 →
      (τ ∉ Set.Icc a b ∨ R < ‖w‖) →
      D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, τ))) ∉
        D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a b))) := by
    intro R a b w τ hR hRle ha hb hw hτlo hτhi hcond hmem
    rcases hmem with ⟨y₂, hy₂, hEq⟩
    have hy₁_tgt := (D.hγq_tgt_of_band D.hRcap_pos le_rfl hτlo hτhi _
      ⟨_, ⟨⟨w, τ⟩, ⟨by rwa [Metric.mem_closedBall, dist_zero_right], ⟨le_rfl, le_rfl⟩⟩, rfl⟩, rfl⟩).2
    have hy₂_tgt := (D.hγq_tgt_of_band hR hRle ha hb y₂ hy₂).2
    have hy_eq := D.φ_q'.symm.injOn hy₂_tgt hy₁_tgt hEq
    rcases hy₂ with ⟨_, ⟨⟨w₂, τ₂⟩, ⟨hw₂, hτ₂⟩, rfl⟩, rfl⟩
    have hpair : joinLastEuc 4 (w₂, τ₂) = joinLastEuc 4 (w, τ) := by
      have h1 := congrArg (γqMapInv k s_q) hy_eq
      rw [γqMapInv_γqMap k hsq, γqMapInv_γqMap k hsq] at h1; exact h1
    have hp := (joinLastEuc 4).injective hpair
    have hw_eq : w₂ = w := congrArg Prod.fst hp
    have hτ_eq : τ₂ = τ := congrArg Prod.snd hp
    rcases hcond with hnotT | hgtW
    · exact hnotT (hτ_eq ▸ hτ₂)
    · rw [Metric.mem_closedBall, dist_zero_right, hw_eq] at hw₂; linarith only [hw₂, hgtW]
  -- Helper: from `(w, -2/100)` forward to `(w, 0)`!
  have hfrom_2 : ∀ w : Euc4, ‖w‖ ≤ D.R_cap →
      ∃ t_f > 0, (∀ t ∈ Set.Icc (0 : ℝ) t_f, D.Φ_str t (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, -(2 / 100 : ℝ))))) ∈ W₀) ∧
        D.Φ_str t_f (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, -(2 / 100 : ℝ))))) = D.φ_q'.symm (insertCoord k (w, s_q)) := by
    intro w hw
    have hg := trace_gap_q'_5d hrq hsq hsq_lt hφq_W₀ D hw (by norm_num) (by norm_num : -(2 / 100 : ℝ) < 0) le_rfl ⟨le_rfl, by norm_num⟩
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
    refine ⟨2 / 100, by norm_num, fun t ht => ?_, ?_⟩
    · have h := (hg (t - 2 / 100) ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).2
      rwa [show t - 2 / 100 - -(2 / 100 : ℝ) = t by ring] at h
    · have h := (hg 0 ⟨by norm_num, le_rfl⟩).1
      rw [show (0 : ℝ) - -(2 / 100 : ℝ) = 2 / 100 by ring] at h
      rw [h]
      change D.φ_q'.symm (insertCoord k (expScale4 k (splitLastEuc 4 (joinLastEuc 4 (w, (0 : ℝ)))).2
        (splitLastEuc 4 (joinLastEuc 4 (w, (0 : ℝ)))).1,
        s_q * Real.exp (-2 * (splitLastEuc 4 (joinLastEuc 4 (w, (0 : ℝ)))).2))) = D.φ_q'.symm (insertCoord k (w, s_q))
      rw [splitLastEuc_joinLastEuc, expScale4_zero, mul_zero, Real.exp_zero, mul_one]
  -- Helper: chain forward from `(w, s₀)` in Band 4 (`s₀ ∈ [-4/100, -2/100]`)!
  have hfrom_B4 : ∀ (w : Euc4) (s₀ : ℝ), ‖w‖ ≤ D.R_cap → s₀ ∈ Set.Icc (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ)) →
      ∃ t_f > 0, (∀ t ∈ Set.Icc (0 : ℝ) t_f, D.Φ_str t (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, s₀)))) ∈ W₀) ∧
        D.Φ_str t_f (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, s₀)))) = D.φ_q'.symm (insertCoord k (w, s_q)) := by
    intro w s₀ hw hs₀
    obtain ⟨τ_a, τ_b, hτa_le, hτb_ge, hB4_W₀, _, hB4_end⟩ :=
      trace_band4_q'_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrq hsq hsq_lt hφq_W₀ D B hw hs₀
    obtain ⟨t₂, ht₂_pos, h2_W₀, h2_end⟩ := hfrom_2 w hw
    refine ⟨τ_b + t₂, by linarith only [hτb_ge, ht₂_pos], fun t ht => ?_, ?_⟩
    · by_cases c : t ≤ τ_b
      · exact hB4_W₀ t ⟨by linarith only [ht.1, hτa_le], c⟩
      · rw [show t = (t - τ_b) + τ_b by ring, ← D.hΦs_add, hB4_end]
        exact h2_W₀ (t - τ_b) ⟨by linarith only [c], by linarith only [ht.2]⟩
    · rw [add_comm, ← D.hΦs_add, hB4_end]; exact h2_end
  -- Helper: from `(w, -6/100)` forward across Gap 3→4 + Band 4 + Gap 4→5!
  have hfrom_6 : ∀ w : Euc4, ‖w‖ ≤ D.R_cap →
      ∃ t_f > 0, (∀ t ∈ Set.Icc (0 : ℝ) t_f, D.Φ_str t (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, -(6 / 100 : ℝ))))) ∈ W₀) ∧
        D.Φ_str t_f (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, -(6 / 100 : ℝ))))) = D.φ_q'.symm (insertCoord k (w, s_q)) := by
    intro w hw
    have hg := trace_gap_q'_5d hrq hsq hsq_lt hφq_W₀ D hw (by norm_num) (by norm_num : -(6 / 100 : ℝ) < -(4 / 100 : ℝ)) (by norm_num) ⟨le_rfl, by norm_num⟩
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
    obtain ⟨t₄, ht₄_pos, h4_W₀, h4_end⟩ := hfrom_B4 w (-(4 / 100 : ℝ)) hw ⟨le_rfl, by norm_num⟩
    have hstep : D.Φ_str (2 / 100 : ℝ) (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, -(6 / 100 : ℝ))))) =
        D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, -(4 / 100 : ℝ)))) := by
      have h := (hg (-(4 / 100 : ℝ)) ⟨by norm_num, le_rfl⟩).1
      rwa [show -(4 / 100 : ℝ) - -(6 / 100 : ℝ) = 2 / 100 by ring] at h
    refine ⟨2 / 100 + t₄, by linarith only [ht₄_pos], fun t ht => ?_, ?_⟩
    · by_cases c : t ≤ 2 / 100
      · have h := (hg (t - 6 / 100) ⟨by linarith only [ht.1], by linarith only [c]⟩).2
        rwa [show t - 6 / 100 - -(6 / 100 : ℝ) = t by ring] at h
      · rw [show t = (t - 2 / 100) + 2 / 100 by ring, ← D.hΦs_add, hstep]
        exact h4_W₀ (t - 2 / 100) ⟨by linarith only [c], by linarith only [ht.2]⟩
    · rw [add_comm, ← D.hΦs_add, hstep]; exact h4_end
  -- Helper: from `(w, s₀)` in Band 3 (`s₀ ∈ [-8/100, -6/100]`)!
  have hfrom_B3 : ∀ (w : Euc4) (s₀ : ℝ), ‖w‖ ≤ D.R_cap → s₀ ∈ Set.Icc (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ)) →
      ∃ (t_f : ℝ) (w_end : Euc4), 0 < t_f ∧ ‖w_end‖ ≤ D.R_cap ∧
        (∀ t ∈ Set.Icc (0 : ℝ) t_f, D.Φ_str t (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, s₀)))) ∈ W₀) ∧
        D.Φ_str t_f (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, s₀)))) = D.φ_q'.symm (insertCoord k (w_end, s_q)) := by
    intro w s₀ hw hs₀
    obtain ⟨γ₃, _, hγ₃_cap, _, _, _, hB3_tr⟩ :=
      trace_twist_band_q'_5d hrq hsq hsq_lt hφq_W₀ D D.hR₃_pos D.hR₃_lt (by norm_num) (by norm_num : -(8 / 100 : ℝ) < -(6 / 100 : ℝ)) (by norm_num)
        B.hV₃_props.1 B.hV₃_props.2.2.1 D.hXstr_3
        (fun u hu τ hτ hm => by
          rcases hm with (m1 | m2) | m4
          · rw [D.hK₁_eq'] at m1; exact hdisj_time_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) (hu.trans D.hR₃_lt.le) (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.1, h.2]) m1
          · rw [D.hK₂_eq] at m2; exact hdisj_time_band D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) (hu.trans D.hR₃_lt.le) (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.1, h.2]) m2
          · rw [D.hK₄_eq] at m4; exact hdisj_time_band (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) (hu.trans D.hR₃_lt.le) (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m4)
        (fun u hugt hucap τ hτ hm => by
          rw [D.hKstr_eq] at hm; rcases hm with ((m1 | m2) | m3) | m4
          · rw [D.hK₁_eq'] at m1; exact hdisj_time_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) hucap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.1, h.2]) m1
          · rw [D.hK₂_eq] at m2; exact hdisj_time_band D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) hucap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.1, h.2]) m2
          · rw [D.hK₃_eq] at m3; exact hdisj_time_band D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) hucap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inr hugt) m3
          · rw [D.hK₄_eq] at m4; exact hdisj_time_band (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) hucap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m4)
        D.hX₃_ic hw hs₀
    let w_end := γ₃ 1
    have hwend_cap : ‖w_end‖ ≤ D.R_cap := hγ₃_cap 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨t₆, ht₆_pos, h6_W₀, h6_end⟩ := hfrom_6 w_end hwend_cap
    have hstep : D.Φ_str (-(6 / 100 : ℝ) - s₀) (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, s₀)))) =
        D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_end, -(6 / 100 : ℝ)))) := by
      have h := (hB3_tr (-(6 / 100 : ℝ)) ⟨by norm_num, le_rfl⟩).1
      rwa [div_self (by norm_num)] at h
    refine ⟨(-(6 / 100 : ℝ) - s₀) + t₆, w_end, by linarith only [hs₀.2, ht₆_pos], hwend_cap, fun t ht => ?_, ?_⟩
    · by_cases c : t ≤ -(6 / 100 : ℝ) - s₀
      · have h := (hB3_tr (t + s₀) ⟨by linarith only [hs₀.1, ht.1], by linarith only [c]⟩).2
        rwa [show t + s₀ - s₀ = t by ring] at h
      · rw [show t = (t - (-(6 / 100 : ℝ) - s₀)) + (-(6 / 100 : ℝ) - s₀) by ring, ← D.hΦs_add, hstep]
        exact h6_W₀ (t - (-(6 / 100 : ℝ) - s₀)) ⟨by linarith only [c], by linarith only [ht.2]⟩
    · rw [add_comm, ← D.hΦs_add, hstep]; exact h6_end
  -- Helper: from `(w, -10/100)` forward across Gap 2→3 + Band 3..5!
  have hfrom_10 : ∀ w : Euc4, ‖w‖ ≤ D.R_cap →
      ∃ (t_f : ℝ) (w_end : Euc4), 0 < t_f ∧ ‖w_end‖ ≤ D.R_cap ∧
        (∀ t ∈ Set.Icc (0 : ℝ) t_f, D.Φ_str t (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, -(10 / 100 : ℝ))))) ∈ W₀) ∧
        D.Φ_str t_f (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, -(10 / 100 : ℝ))))) = D.φ_q'.symm (insertCoord k (w_end, s_q)) := by
    intro w hw
    have hg := trace_gap_q'_5d hrq hsq hsq_lt hφq_W₀ D hw (by norm_num) (by norm_num : -(10 / 100 : ℝ) < -(8 / 100 : ℝ)) (by norm_num) ⟨le_rfl, by norm_num⟩
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
    obtain ⟨t₈, w_end, ht₈_pos, hwend_cap, h8_W₀, h8_end⟩ := hfrom_B3 w (-(8 / 100 : ℝ)) hw ⟨le_rfl, by norm_num⟩
    have hstep : D.Φ_str (2 / 100 : ℝ) (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, -(10 / 100 : ℝ))))) =
        D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, -(8 / 100 : ℝ)))) := by
      have h := (hg (-(8 / 100 : ℝ)) ⟨by norm_num, le_rfl⟩).1
      rwa [show -(8 / 100 : ℝ) - -(10 / 100 : ℝ) = 2 / 100 by ring] at h
    refine ⟨2 / 100 + t₈, w_end, by linarith only [ht₈_pos], hwend_cap, fun t ht => ?_, ?_⟩
    · by_cases c : t ≤ 2 / 100
      · have h := (hg (t - 10 / 100) ⟨by linarith only [ht.1], by linarith only [c]⟩).2
        rwa [show t - 10 / 100 - -(10 / 100 : ℝ) = t by ring] at h
      · rw [show t = (t - 2 / 100) + 2 / 100 by ring, ← D.hΦs_add, hstep]
        exact h8_W₀ (t - 2 / 100) ⟨by linarith only [c], by linarith only [ht.2]⟩
    · rw [add_comm, ← D.hΦs_add, hstep]; exact h8_end
  -- Helper: from `(w, s₀)` in Band 2 (`s₀ ∈ [-12/100, -10/100]`)!
  have hfrom_B2 : ∀ (w : Euc4) (s₀ : ℝ), ‖w‖ ≤ D.R_cap → s₀ ∈ Set.Icc (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ)) →
      ∃ (t_f : ℝ) (w_end : Euc4), 0 < t_f ∧ ‖w_end‖ ≤ D.R_cap ∧
        (∀ t ∈ Set.Icc (0 : ℝ) t_f, D.Φ_str t (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, s₀)))) ∈ W₀) ∧
        D.Φ_str t_f (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, s₀)))) = D.φ_q'.symm (insertCoord k (w_end, s_q)) := by
    intro w s₀ hw hs₀
    obtain ⟨γ₂, _, hγ₂_cap, _, _, _, hB2_tr⟩ :=
      trace_twist_band_q'_5d hrq hsq hsq_lt hφq_W₀ D D.hR₂_pos D.hR₂_lt (by norm_num) (by norm_num : -(12 / 100 : ℝ) < -(10 / 100 : ℝ)) (by norm_num)
        B.hV₂_props.1 B.hV₂_props.2.2.1 D.hXstr_2
        (fun u hu τ hτ hm => by
          rcases hm with (m1 | m3) | m4
          · rw [D.hK₁_eq'] at m1; exact hdisj_time_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) (hu.trans D.hR₂_lt.le) (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.1, h.2]) m1
          · rw [D.hK₃_eq] at m3; exact hdisj_time_band D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) (hu.trans D.hR₂_lt.le) (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m3
          · rw [D.hK₄_eq] at m4; exact hdisj_time_band (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) (hu.trans D.hR₂_lt.le) (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m4)
        (fun u hugt hucap τ hτ hm => by
          rw [D.hKstr_eq] at hm; rcases hm with ((m1 | m2) | m3) | m4
          · rw [D.hK₁_eq'] at m1; exact hdisj_time_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) hucap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.1, h.2]) m1
          · rw [D.hK₂_eq] at m2; exact hdisj_time_band D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) hucap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inr hugt) m2
          · rw [D.hK₃_eq] at m3; exact hdisj_time_band D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) hucap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m3
          · rw [D.hK₄_eq] at m4; exact hdisj_time_band (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) hucap (by linarith only [hτ.1]) (by linarith only [hτ.2]) (Or.inl fun h => by linarith only [hτ.2, h.1]) m4)
        D.hX₂_ic hw hs₀
    obtain ⟨t₁₀, w_end, ht₁₀_pos, hwend_cap, h10_W₀, h10_end⟩ := hfrom_10 (γ₂ 1) (hγ₂_cap 1 ⟨zero_le_one, le_rfl⟩)
    have hstep : D.Φ_str (-(10 / 100 : ℝ) - s₀) (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, s₀)))) =
        D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (γ₂ 1, -(10 / 100 : ℝ)))) := by
      have h := (hB2_tr (-(10 / 100 : ℝ)) ⟨by norm_num, le_rfl⟩).1
      rwa [div_self (by norm_num)] at h
    refine ⟨(-(10 / 100 : ℝ) - s₀) + t₁₀, w_end, by linarith only [hs₀.2, ht₁₀_pos], hwend_cap, fun t ht => ?_, ?_⟩
    · by_cases c : t ≤ -(10 / 100 : ℝ) - s₀
      · have h := (hB2_tr (t + s₀) ⟨by linarith only [hs₀.1, ht.1], by linarith only [c]⟩).2
        rwa [show t + s₀ - s₀ = t by ring] at h
      · rw [show t = (t - (-(10 / 100 : ℝ) - s₀)) + (-(10 / 100 : ℝ) - s₀) by ring, ← D.hΦs_add, hstep]
        exact h10_W₀ (t - (-(10 / 100 : ℝ) - s₀)) ⟨by linarith only [c], by linarith only [ht.2]⟩
    · rw [add_comm, ← D.hΦs_add, hstep]; exact h10_end
  -- Dispatch on which of `K₁, K₂, K₃, K₄` contains `x`!
  rw [D.hKstr_eq] at hx
  rcases hx with ((m1 | m2) | m3) | m4
  · rw [D.hK₁_eq] at m1
    rcases m1 with ⟨_, ⟨_, ⟨⟨w, s₀⟩, ⟨hw, hs₀⟩, rfl⟩, rfl⟩, rfl⟩
    have hw_le : ‖w‖ ≤ D.R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hu₀ : (s₀ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith only [hs₀.1]) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith only [hs₀.2])⟩
    obtain ⟨γ₁, hγ₁_s₀, hγ₁_cont, hγ₁_bd, hγ₁_d⟩ :=
      exists_time_dep_flow_euc4 D.hR₁_pos B.hV₁_props.1 B.hV₁_props.2.2.1 hu₀ hw_le
    let c₁ : ℝ → M := fun τ => φ_q.symm (γqMap k s_q (joinLastEuc 4 (γ₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ))), τ)))
    have hsc : ∀ τ ∈ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)),
        (τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun τ hτ =>
      ⟨div_nonneg (by linarith only [hτ.1]) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith only [hτ.2])⟩
    have hc₁_eq' : ∀ τ, c₁ τ = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (S4 (γ₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ)))), τ))) := fun τ => by
      dsimp [c₁]; rw [D.hφq'_symm, ← signFlip5_γqMap k D.su D.sv s_q _ τ, S5.symm_apply_apply]
    have hc₁_W₀ : ∀ τ ∈ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)), c₁ τ ∈ W₀ := fun τ hτ => by
      rw [hc₁_eq' τ]
      exact (mem_W0_of_γq_q' hrq hφq_W₀ D (by rw [hS4_norm]; exact (hγ₁_bd _ (hsc τ hτ)).trans D.hR₁_lt.le)
        (by linarith only [hτ.1]) (by linarith only [hτ.2])).1
    have hc₁_cont : ContinuousOn c₁ (Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))) := by
      have hy : ContinuousOn (fun τ => γqMap k s_q (joinLastEuc 4 (γ₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ))), τ)))
          (Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))) :=
        (contDiff_γqMap k s_q).continuous.comp_continuousOn ((joinLastEuc 4).continuous.comp_continuousOn
          ((hγ₁_cont.comp ((continuous_id.sub continuous_const).div_const _).continuousOn hsc).prodMk continuousOn_id))
      exact φ_q.continuousOn_symm.comp hy fun τ hτ => by
        have hb := (D.hγq_tgt_of_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) _
          ⟨_, ⟨⟨γ₁ _, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hγ₁_bd _ (hsc τ hτ), hτ⟩, rfl⟩, rfl⟩).1
        exact hcb_q (Metric.closedBall_subset_closedBall (by linarith only [hrq]) (Metric.ball_subset_closedBall hb))
    have hX₁_ic := D.hX₁_ic γ₁ hγ₁_d hγ₁_bd
    have hc₁_ic : D.X_str_cut.IsIntegralCurve c₁ (Set.Ioo (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))) := by
      refine ⟨hX₁_ic.1, fun τ hτ e he hmem => ?_⟩
      have h1 := hX₁_ic.2 τ hτ e he hmem
      have hk₁ : c₁ τ ∈ D.K₁ := by
        rw [D.hK₁_eq]
        exact ⟨_, ⟨_, ⟨⟨γ₁ _, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hγ₁_bd _ (hsc τ ⟨hτ.1.le, hτ.2.le⟩), ⟨hτ.1.le, hτ.2.le⟩⟩, rfl⟩, rfl⟩, rfl⟩
      have hcv : chartVec e D.X_str_cut.toFun (e (c₁ τ)) = chartVec e D.X₁.toFun (e (c₁ τ)) := by
        dsimp only [chartVec]
        rw [e.left_inv hmem, D.hXstrcut_eq _ (hc₁_W₀ τ ⟨hτ.1.le, hτ.2.le⟩), D.hXstr_1 _ fun hm => by
          rcases hm with (m2 | m3) | m4
          · exact Set.disjoint_left.mp D.h12 hk₁ m2
          · exact Set.disjoint_left.mp D.h13 hk₁ m3
          · exact Set.disjoint_left.mp D.h14 hk₁ m4]
      rwa [← hcv] at h1
    have hflow := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
      (by norm_num : -(16 / 100 : ℝ) < -(14 / 100 : ℝ)) hc₁_cont hc₁_ic (t_start := 0) (x := c₁ (-(16 / 100 : ℝ))) (by rw [D.hΦs0])
    have hs₀_eq : D.Φ_str (s₀ - -(16 / 100 : ℝ)) (c₁ (-(16 / 100 : ℝ))) = φ_q.symm (γqMap k s_q (joinLastEuc 4 (w, s₀))) := by
      have := hflow s₀ hs₀; rw [zero_add] at this; rw [this]; dsimp [c₁]; rw [hγ₁_s₀]
    have h14_step : D.Φ_str (-(14 / 100 : ℝ) - s₀) (φ_q.symm (γqMap k s_q (joinLastEuc 4 (w, s₀)))) =
        D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (S4 (γ₁ 1), -(14 / 100 : ℝ)))) := by
      rw [← hs₀_eq, D.hΦs_add, show -(14 / 100 : ℝ) - s₀ + (s₀ - -(16 / 100 : ℝ)) = -(14 / 100 : ℝ) - -(16 / 100 : ℝ) by ring]
      have := hflow (-(14 / 100 : ℝ)) ⟨by norm_num, le_rfl⟩; rw [zero_add] at this; rw [this, hc₁_eq', div_self (by norm_num)]
    have hS4γ₁_cap : ‖S4 (γ₁ 1)‖ ≤ D.R_cap := by rw [hS4_norm]; exact (hγ₁_bd 1 ⟨zero_le_one, le_rfl⟩).trans D.hR₁_lt.le
    have hg12 := trace_gap_q'_5d hrq hsq hsq_lt hφq_W₀ D hS4γ₁_cap (by norm_num) (by norm_num : -(14 / 100 : ℝ) < -(12 / 100 : ℝ)) (by norm_num) ⟨le_rfl, by norm_num⟩
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
    obtain ⟨t₁₂, w_end, ht₁₂_pos, hwend_cap, h12_W₀, h12_end⟩ := hfrom_B2 (S4 (γ₁ 1)) (-(12 / 100 : ℝ)) hS4γ₁_cap ⟨le_rfl, by norm_num⟩
    have h12_step : D.Φ_str (-(12 / 100 : ℝ) - s₀) (φ_q.symm (γqMap k s_q (joinLastEuc 4 (w, s₀)))) =
        D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (S4 (γ₁ 1), -(12 / 100 : ℝ)))) := by
      rw [show -(12 / 100 : ℝ) - s₀ = (-(12 / 100 : ℝ) - -(14 / 100 : ℝ)) + (-(14 / 100 : ℝ) - s₀) by ring,
        ← D.hΦs_add, h14_step]
      exact (hg12 (-(12 / 100 : ℝ)) ⟨by norm_num, le_rfl⟩).1
    refine ⟨(-(12 / 100 : ℝ) - s₀) + t₁₂, w_end, by linarith only [hs₀.2, ht₁₂_pos], hwend_cap, fun t ht => ?_, ?_⟩
    · by_cases c1 : t ≤ -(14 / 100 : ℝ) - s₀
      · rw [← hs₀_eq, D.hΦs_add, show t + (s₀ - -(16 / 100 : ℝ)) = (t + s₀) - -(16 / 100 : ℝ) by ring]
        have := hflow (t + s₀) ⟨by linarith only [hs₀.1, ht.1], by linarith only [c1]⟩
        rw [zero_add] at this; rw [this]; exact hc₁_W₀ _ ⟨by linarith only [hs₀.1, ht.1], by linarith only [c1]⟩
      · by_cases c2 : t ≤ -(12 / 100 : ℝ) - s₀
        · rw [show t = ((t + s₀) - -(14 / 100 : ℝ)) + (-(14 / 100 : ℝ) - s₀) by ring, ← D.hΦs_add, h14_step]
          exact (hg12 (t + s₀) ⟨by linarith only [c1], by linarith only [c2]⟩).2
        · rw [show t = (t - (-(12 / 100 : ℝ) - s₀)) + (-(12 / 100 : ℝ) - s₀) by ring, ← D.hΦs_add, h12_step]
          exact h12_W₀ (t - (-(12 / 100 : ℝ) - s₀)) ⟨by linarith only [c2], by linarith only [ht.2]⟩
    · rw [add_comm, ← D.hΦs_add, h12_step]; exact h12_end
  · rw [D.hK₂_eq] at m2
    rcases m2 with ⟨_, ⟨_, ⟨⟨w, s₀⟩, ⟨hw, hs₀⟩, rfl⟩, rfl⟩, rfl⟩
    exact hfrom_B2 w s₀ ((by simpa [Metric.mem_closedBall, dist_zero_right] using hw : ‖w‖ ≤ D.R₂).trans D.hR₂_lt.le) hs₀
  · rw [D.hK₃_eq] at m3
    rcases m3 with ⟨_, ⟨_, ⟨⟨w, s₀⟩, ⟨hw, hs₀⟩, rfl⟩, rfl⟩, rfl⟩
    exact hfrom_B3 w s₀ ((by simpa [Metric.mem_closedBall, dist_zero_right] using hw : ‖w‖ ≤ D.R₃).trans D.hR₃_lt.le) hs₀
  · rw [D.hK₄_eq] at m4
    rcases m4 with ⟨_, ⟨_, ⟨⟨w, s₀⟩, ⟨hw, hs₀⟩, rfl⟩, rfl⟩, rfl⟩
    have hw_cap : ‖w‖ ≤ D.R_cap := (by simpa [Metric.mem_closedBall, dist_zero_right] using hw : ‖w‖ ≤ 2 * D.r_eq0).trans D.hreq0_cap
    obtain ⟨t_f, ht_pos, hW₀, hend⟩ := hfrom_B4 w s₀ hw_cap hs₀
    exact ⟨t_f, w, ht_pos, hw_cap, hW₀, hend⟩

end Part3FourBandTrace

end Poincare4DModern.Outer
