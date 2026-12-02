import Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancelFull5D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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

private lemma mfderiv_model_eq_fderiv {E F : Type*}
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

private lemma lieDeriv_chart_src {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (X : SmoothVectorField 5 M) {f : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f)
    {e : OpenPartialHomeomorph M Euc5}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {x : M} (hx : x ∈ e.source) :
    X.lieDeriv f x = fderiv ℝ (f ∘ e.symm) (e x) (chartVec e X.toFun (e x)) := by
  have h := X.lieDeriv_chart hf he (e.map_source hx)
  rwa [e.left_inv hx] at h

private lemma morseQuad_eq_sum_ite (m n : ℕ) (x : Euc n) :
    morseQuad m n x = ∑ i : Fin n, if i.1 < m then -(x i) ^ 2 else (x i) ^ 2 := by
  unfold morseQuad
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.1 < m
  · have hnot : ¬ (m ≤ i.1) := not_le.mpr h
    simp [h, hnot]
  · have hge : m ≤ i.1 := not_lt.mp h
    simp [h, hge]

private lemma insertCoord_apply_ne (k : Fin 5) {i : Fin 5} (hik : i ≠ k) {s : ℝ} :
    insertCoord k (0, s) i = 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
  rw [insertCoord_apply_succAbove]; rfl

private lemma γqMap_joinLastEuc (k : Fin 5) (s_q : ℝ) (w : Euc4) (τ : ℝ) :
    γqMap k s_q (joinLastEuc 4 (w, τ)) = insertCoord k (expScale4 k τ w, s_q * Real.exp (-2 * τ)) := by
  unfold γqMap; rw [splitLastEuc_joinLastEuc]

private lemma norm_sq_add_projU4_projV4 (k : Fin 5) (w : Euc4) :
    ‖w‖ ^ 2 = ‖projU4 k w‖ ^ 2 + ‖projV4 k w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [projU4_apply, projV4_apply]
  by_cases h : i.1 < k.1 <;> simp [h]

private lemma is_const_Icc_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma eventually_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' x : ℝ}
    (hd : HasDerivAt f f' x) (hf' : f' < 0) : ∀ᶠ t in 𝓝[>] x, f t < f x := by
  have h1 : Filter.Tendsto (slope f x) (𝓝[>] x) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono x fun _ h => ne_of_gt h)
  filter_upwards [h1.eventually (Iio_mem_nhds hf'), self_mem_nhdsWithin] with t ht hgt
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul] at ht
  linarith

private lemma eventually_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' x : ℝ}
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
          (hch_cont.mono fun τ hτ => ⟨hτa_le.trans hτ.1, hτ.2⟩)
          (hY_ic hτa_le le_rfl)
          (t_start := 0) (x := x) (by rw [hΦY0, hh0]; exact (hΦX0 x).symm)
        intro τ hτ; have := hflow τ hτ; rwa [zero_add, sub_zero] at this
    have hneg : ∀ τ ∈ Set.Icc τ_a (0 : ℝ), Φ_Y τ x = c (h τ) := by
      rcases eq_or_lt_of_le hτa_le with h0 | hlt
      · intro τ hτ; have ht0 : τ = 0 := le_antisymm hτ.2 (h0.symm ▸ hτ.1)
        rw [ht0, hΦY0, hh0]; exact (hΦX0 x).symm
      · have hflow := flow_eq_of_isIntegralCurve_Icc hΦY0 hΦY_add hΦY_sm hΦY_curve hlt
          (hch_cont.mono fun τ hτ => ⟨hτ.1, hτ.2.trans hτb_ge⟩)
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
          (by rw [Set.disjoint_singleton_left]; intro hm; linarith only [htI.1, hm.2, hb])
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
          hφq_ma hcb_q (by dsimp [w_0]; rw [← hP₀_eq]; linarith only [hP₀_sm, hsq, hsq_lt, hrq])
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
          have hcv : chartVec e X_cut₀.toFun (e _) = chartVec e X.toFun (e _) := by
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

/-! ## Part 4 — Local Milnor Cancellation (`exists_local_milnor_cancellation_5d`) -/

section Part4LocalMilnorCancel

/-- Exact integral curve of `morseGrad2 m` inside a Morse chart `φ` (`closedBall 0 r`), with
coordinatewise exponential law `y_i(t) = e^{-2t} y_i(0)` for `i < m` and `e^{+2t} y_i(0)` for `i ≥ m`. -/
private lemma flow_morseGrad2_chart_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X X_cut : SmoothVectorField 5 M} {W₀ : Set M}
    (hXcut_eq : ∀ x ∈ W₀, X_cut.toFun x = X.toFun x)
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_sm : Continuous (Function.uncurry Φ))
    (hΦ_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {m : ℕ} {r : ℝ} (hr : 0 < r)
    {φ : OpenPartialHomeomorph M Euc5}
    (hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb : Metric.closedBall (0 : Euc5) r ⊆ φ.target)
    (hφ_W₀ : φ.symm '' Metric.closedBall (0 : Euc5) r ⊆ W₀)
    (hφ_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r, chartVec φ X.toFun y = morseGrad2 m y)
    {y₀ : Euc5} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hstay : ∀ t ∈ Set.Icc a b,
      (WithLp.toLp 2 fun i : Fin 5 => if i.1 < m then Real.exp (-2 * t) * y₀ i else Real.exp (2 * t) * y₀ i : Euc5)
        ∈ Metric.closedBall (0 : Euc5) r) :
    ∀ t ∈ Set.Icc a b,
      Φ t (φ.symm y₀) = φ.symm (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < m then Real.exp (-2 * t) * y₀ i else Real.exp (2 * t) * y₀ i) ∧
      Φ t (φ.symm y₀) ∈ W₀ := by
  let g : ℝ → Euc5 := fun t =>
    WithLp.toLp 2 fun i : Fin 5 => if i.1 < m then Real.exp (-2 * t) * y₀ i else Real.exp (2 * t) * y₀ i
  have hg0 : g 0 = y₀ := by ext i; dsimp [g]; split_ifs <;> simp
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (morseGrad2 m (g t)) t := fun t => by
    have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 5 =>
        if i.1 < m then Real.exp (-2 * s) * y₀ i else Real.exp (2 * s) * y₀ i)
        (fun i : Fin 5 => if i.1 < m then -2 * (Real.exp (-2 * t) * y₀ i) else 2 * (Real.exp (2 * t) * y₀ i)) t := by
      rw [hasDerivAt_pi]; intro i
      by_cases hi : i.1 < m
      · simp only [hi, ↓reduceIte]
        have h1 := (((hasDerivAt_id t).const_mul (-2)).exp).mul_const (y₀ i)
        exact h1.congr_deriv (by dsimp only [id]; ring)
      · simp only [hi, ↓reduceIte]
        have h1 := (((hasDerivAt_id t).const_mul 2).exp).mul_const (y₀ i)
        exact h1.congr_deriv (by dsimp only [id]; ring)
    have hcomp := (EuclideanSpace.equiv (Fin 5) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi
    have hv_eq : ((EuclideanSpace.equiv (Fin 5) ℝ).symm
        (fun i : Fin 5 => if i.1 < m then -2 * (Real.exp (-2 * t) * y₀ i) else 2 * (Real.exp (2 * t) * y₀ i))) =
        morseGrad2 m (g t) := by
      ext i
      change (if i.1 < m then -2 * (Real.exp (-2 * t) * y₀ i) else 2 * (Real.exp (2 * t) * y₀ i)) =
        (if i.1 < m then -2 * (g t i) else 2 * (g t i))
      dsimp [g]; split_ifs <;> rfl
    exact hcomp.congr_deriv hv_eq
  have hc_cont : ContinuousOn (fun t => φ.symm (g t)) (Set.Icc a b) :=
    φ.continuousOn_symm.comp (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
      fun t ht => hcb (hstay t ht)
  have hc_ic : ∀ {u v : ℝ}, a ≤ u → v ≤ b → X_cut.IsIntegralCurve (fun t => φ.symm (g t)) (Set.Ioo u v) := by
    intro u v hu hv
    refine ⟨hc_cont.mono fun t ht => ⟨hu.trans ht.1.le, ht.2.le.trans hv⟩, fun t ht e he hmem => ?_⟩
    have htI : t ∈ Set.Icc a b := ⟨hu.trans ht.1.le, ht.2.le.trans hv⟩
    have hgt_cb : g t ∈ Metric.closedBall (0 : Euc5) r := hstay t htI
    have hgt_tgt : g t ∈ φ.target := hcb hgt_cb
    have hW : φ.symm (g t) ∈ W₀ := hφ_W₀ ⟨g t, hgt_cb, rfl⟩
    have hφ_cd : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target := contMDiffOn_symm_of_mem_maximalAtlas hφ_ma
    have he_cd : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e e.source := contMDiffOn_of_mem_maximalAtlas he
    have htrans_cd : ContDiffAt ℝ ∞ (e ∘ φ.symm) (g t) :=
      ((he_cd.contMDiffAt (e.open_source.mem_nhds hmem)).comp (g t) (hφ_cd.contMDiffAt (φ.open_target.mem_nhds hgt_tgt))).contDiffAt
    have hfd := (htrans_cd.differentiableAt (by simp)).hasFDerivAt
    have hd_comp := hfd.comp_hasDerivAt t (hg_deriv t)
    have hvec : fderiv ℝ (e ∘ φ.symm) (g t) (morseGrad2 m (g t)) = chartVec e X_cut.toFun (e (φ.symm (g t))) := by
      rw [← hφ_X (g t) hgt_cb]
      dsimp only [chartVec]
      rw [e.left_inv hmem, hXcut_eq _ hW]
      have h1 := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) (g t)
        (f := φ.symm) (g := e)
        ((he_cd.contMDiffAt (e.open_source.mem_nhds hmem)).mdifferentiableAt (by simp))
        ((hφ_cd.contMDiffAt (φ.open_target.mem_nhds hgt_tgt)).mdifferentiableAt (by simp))
      have hmf_eq : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ φ.symm) (g t) = fderiv ℝ (e ∘ φ.symm) (g t) :=
        mfderiv_model_eq_fderiv _ _
      rw [← hmf_eq, h1]
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (φ.symm (g t))
        (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm (g t)
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm (g t)) (X.toFun (φ.symm (g t))))) = _
      have hinv : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm (g t)
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm (g t)) (X.toFun (φ.symm (g t)))) = X.toFun (φ.symm (g t)) := by
        have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) (φ.symm (g t))
          (f := φ) (g := φ.symm)
          (by rw [φ.right_inv hgt_tgt]; exact (hφ_cd.contMDiffAt (φ.open_target.mem_nhds hgt_tgt)).mdifferentiableAt (by simp))
          (((contMDiffOn_of_mem_maximalAtlas hφ_ma).contMDiffAt (φ.open_source.mem_nhds (φ.map_target hgt_tgt))).mdifferentiableAt (by simp))
        rw [φ.right_inv hgt_tgt] at hcomp2
        have hev_id : (φ.symm ∘ φ) =ᶠ[𝓝 (φ.symm (g t))] id :=
          Filter.eventually_of_mem (φ.open_source.mem_nhds (φ.map_target hgt_tgt)) fun z hz => φ.left_inv hz
        have hid : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ.symm ∘ φ) (φ.symm (g t)) = ContinuousLinearMap.id ℝ _ := by
          rw [hev_id.mfderiv_eq, mfderiv_id]
        rw [hid] at hcomp2
        exact (congrArg (fun L => L (X.toFun (φ.symm (g t)))) hcomp2).symm
      rw [hinv]
    exact hd_comp.congr_deriv hvec
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) b, Φ t (φ.symm y₀) = φ.symm (g t) := by
    rcases eq_or_lt_of_le hb with h0 | hlt
    · intro t ht; have : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1; rw [this, hΦ0, hg0]
    · have hf := flow_eq_of_isIntegralCurve_Icc hΦ0 hΦ_add hΦ_sm hΦ_curve hlt
        (hc_cont.mono fun t ht => ⟨ha.trans ht.1, ht.2⟩) (hc_ic ha le_rfl)
        (t_start := 0) (x := φ.symm y₀) (by rw [hΦ0, hg0])
      intro t ht; have := hf t ht; rwa [zero_add, sub_zero] at this
  have hneg : ∀ t ∈ Set.Icc a (0 : ℝ), Φ t (φ.symm y₀) = φ.symm (g t) := by
    rcases eq_or_lt_of_le ha with h0 | hlt
    · intro t ht; have : t = 0 := le_antisymm ht.2 (h0.symm ▸ ht.1); rw [this, hΦ0, hg0]
    · have hf := flow_eq_of_isIntegralCurve_Icc hΦ0 hΦ_add hΦ_sm hΦ_curve hlt
        (hc_cont.mono fun t ht => ⟨ht.1, ht.2.trans hb⟩) (hc_ic le_rfl hb) (t_start := 0) (x := φ.symm (g a)) (by rw [hΦ0])
      have h0eq : Φ (-a) (φ.symm (g a)) = φ.symm y₀ := by
        have := hf 0 ⟨hlt.le, le_rfl⟩; rw [zero_add, zero_sub, hg0] at this; exact this
      have hga : Φ a (φ.symm y₀) = φ.symm (g a) := by rw [← h0eq, hΦ_add, add_neg_cancel, hΦ0]
      intro t ht
      calc Φ t (φ.symm y₀) = Φ ((t - a) + a) (φ.symm y₀) := by congr 1; ring
        _ = Φ (t - a) (Φ a (φ.symm y₀)) := (hΦ_add _ _ _).symm
        _ = Φ (t - a) (φ.symm (g a)) := by rw [hga]
        _ = φ.symm (g t) := by have := hf t ht; rwa [zero_add] at this
  intro t ht
  have hEq : Φ t (φ.symm y₀) = φ.symm (g t) := by
    rcases le_total t 0 with hle | hge
    · exact hneg t ⟨ht.1, hle⟩
    · exact hpos t ⟨hge, ht.2⟩
  exact ⟨hEq, hEq ▸ hφ_W₀ ⟨g t, hstay t ht, rfl⟩⟩

/-- Install `modelCancelVF k δ_box ρ` inside the Möbius chart `ψ_ch`, producing a global smooth
vector field `X_cancel` agreeing with `X_str` outside the compact cancellation box `K_box`. -/
private lemma install_modelCancelVF_in_chart_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X_str : SmoothVectorField 5 M} {k : Fin 5} {R_ch δ_x δ_box ρ : ℝ}
    (hRch : 0 < R_ch) (hδbox : 0 < δ_box) (hδle : δ_box ≤ δ_x)
    (hρ : 0 < ρ) (hρ_lt : 2 * ρ < R_ch)
    {ψ_ch : OpenPartialHomeomorph M Euc5}
    (hψ_ma : ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hψ_tgt : ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x})
    (hψ_X : ∀ y ∈ ψ_ch.target, chartVec ψ_ch X_str.toFun y = modelMorseVF k y) :
    ∃ (X_cancel : SmoothVectorField 5 M) (K_box : Set M),
      K_box = ψ_ch.symm '' {y : Euc5 | cancelUSq k y ≤ ρ ^ 2 ∧ cancelVSq k y ≤ ρ ^ 2 ∧ |y k| ≤ 1 + 2 * δ_box / 3} ∧
      IsCompact K_box ∧
      K_box ⊆ ψ_ch.source ∧
      (∀ x ∉ K_box, X_cancel.toFun x = X_str.toFun x) ∧
      (∀ y ∈ ψ_ch.target, chartVec ψ_ch X_cancel.toFun y = modelCancelVF k δ_box ρ y) := by
  let B_ρ : Set Euc5 := {y : Euc5 | cancelUSq k y ≤ ρ ^ 2 ∧ cancelVSq k y ≤ ρ ^ 2 ∧ |y k| ≤ 1 + 2 * δ_box / 3}
  have hBρ_sub : B_ρ ⊆ ψ_ch.target := fun y hy => by
    rw [hψ_tgt]
    have hnorm_sq : ‖dropCoord k y‖ ^ 2 = cancelUSq k y + cancelVSq k y := by
      have h1 : ‖dropCoord k y‖ ^ 2 = ‖projU4 k (dropCoord k y)‖ ^ 2 + ‖projV4 k (dropCoord k y)‖ ^ 2 :=
        norm_sq_add_projU4_projV4 k (dropCoord k y)
      rw [h1]
      have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
      have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
      rw [hu, hv]
    refine ⟨?_, by linarith only [hy.2.2, hδbox, hδle]⟩
    have hsq : ‖dropCoord k y‖ ^ 2 < R_ch ^ 2 := by nlinarith only [hnorm_sq, hy.1, hy.2.1, hρ, hρ_lt, hRch]
    nlinarith only [hsq, norm_nonneg (dropCoord k y), hRch]
  have hBρ_cpt : IsCompact B_ρ := by
    have hcl : IsClosed B_ρ :=
      (isClosed_le (contDiff_cancelUSq k).continuous continuous_const).inter
        ((isClosed_le (contDiff_cancelVSq k).continuous continuous_const).inter
          (isClosed_le (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const))
    have hbdd : B_ρ ⊆ Metric.closedBall (0 : Euc5) (2 * ρ + (1 + 2 * δ_box / 3)) := fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right, ← insertCoord_dropCoord k y]
      have hnorm_sq : ‖dropCoord k y‖ ^ 2 ≤ 2 * ρ ^ 2 := by
        have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
        have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by
          simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
        have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by
          simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
        nlinarith only [h1, hu, hv, hy.1, hy.2.1]
      have hdn : ‖dropCoord k y‖ ≤ 2 * ρ := by nlinarith only [hnorm_sq, norm_nonneg (dropCoord k y), hρ]
      exact (norm_insertCoord_le k _ _).trans (by linarith only [hdn, hy.2.2])
    exact (isCompact_closedBall _ _).of_isClosed_subset hcl hbdd
  let K_box : Set M := ψ_ch.symm '' B_ρ
  have hKbox_cpt : IsCompact K_box := hBρ_cpt.image_of_continuousOn (ψ_ch.continuousOn_symm.mono hBρ_sub)
  have hKbox_src : K_box ⊆ ψ_ch.source := fun _ ⟨y, hy, hEq⟩ => hEq ▸ ψ_ch.map_target (hBρ_sub hy)
  let ΔV : Euc5 → Euc5 := fun y => modelCancelVF k δ_box ρ y - modelMorseVF k y
  have hΔV_sm : ContDiff ℝ ∞ ΔV := (contDiff_modelCancelVF k δ_box ρ).sub (contDiff_modelMorseVF k)
  have hΔV_out : ∀ y ∉ B_ρ, ΔV y = 0 := fun y hy => by
    dsimp [ΔV]
    have hout : ρ ^ 2 ≤ cancelUSq k y ∨ ρ ^ 2 ≤ cancelVSq k y ∨ 1 + 2 * δ_box / 3 ≤ |y k| := by
      by_contra h; push Not at h; exact hy ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    rw [modelCancelVF_eq_modelMorseVF_outside hδbox hρ hout, sub_self]
  -- Smooth cutoff `χ_euc = 1` on `B_ρ`, `0` outside a compact subset of `ψ_ch.target`!
  let B_big : Set Euc5 := {y : Euc5 | cancelUSq k y ≤ (5 * ρ / 4) ^ 2 ∧ cancelVSq k y ≤ (5 * ρ / 4) ^ 2 ∧ |y k| ≤ 1 + 3 * δ_box / 4}
  have hBbig_sub : B_big ⊆ ψ_ch.target := fun y hy => by
    rw [hψ_tgt]
    have hnorm_sq : ‖dropCoord k y‖ ^ 2 = cancelUSq k y + cancelVSq k y := by
      have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
      have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
      have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
      linarith only [h1, hu, hv]
    refine ⟨?_, by linarith only [hy.2.2, hδbox, hδle]⟩
    have hsq : ‖dropCoord k y‖ ^ 2 < R_ch ^ 2 := by nlinarith only [hnorm_sq, hy.1, hy.2.1, hρ, hρ_lt, hRch]
    nlinarith only [hsq, norm_nonneg (dropCoord k y), hRch]
  have hBbig_cpt : IsCompact B_big := by
    have hcl : IsClosed B_big :=
      (isClosed_le (contDiff_cancelUSq k).continuous continuous_const).inter
        ((isClosed_le (contDiff_cancelVSq k).continuous continuous_const).inter
          (isClosed_le (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const))
    have hbdd : B_big ⊆ Metric.closedBall (0 : Euc5) (2 * (5 * ρ / 4) + (1 + 3 * δ_box / 4)) := fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right, ← insertCoord_dropCoord k y]
      have hnorm_sq : ‖dropCoord k y‖ ^ 2 ≤ 2 * (5 * ρ / 4) ^ 2 := by
        have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
        have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by
          simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
        have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by
          simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
        nlinarith only [h1, hu, hv, hy.1, hy.2.1]
      have hdn : ‖dropCoord k y‖ ≤ 2 * (5 * ρ / 4) := by nlinarith only [hnorm_sq, norm_nonneg (dropCoord k y), hρ]
      exact (norm_insertCoord_le k _ _).trans (by linarith only [hdn, hy.2.2])
    exact (isCompact_closedBall _ _).of_isClosed_subset hcl hbdd
  let χ_euc : Euc5 → ℝ := fun y =>
    cancelBoxCut (ρ ^ 2) ((5 * ρ / 4) ^ 2) (cancelUSq k y) *
    cancelBoxCut (ρ ^ 2) ((5 * ρ / 4) ^ 2) (cancelVSq k y) *
    cancelBoxCut ((1 + 2 * δ_box / 3) ^ 2) ((1 + 3 * δ_box / 4) ^ 2) ((y k) ^ 2)
  have hχeuc_sm : ContDiff ℝ ∞ χ_euc :=
    (((contDiff_cancelBoxCut _ _).comp (contDiff_cancelUSq k)).mul
      ((contDiff_cancelBoxCut _ _).comp (contDiff_cancelVSq k))).mul
      ((contDiff_cancelBoxCut _ _).comp ((EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).contDiff.pow 2))
  let χ_M : M → ℝ := fun x => if x ∈ ψ_ch.source then χ_euc (ψ_ch x) else 0
  let K_big : Set M := ψ_ch.symm '' B_big
  have hKbig_cpt : IsCompact K_big := hBbig_cpt.image_of_continuousOn (ψ_ch.continuousOn_symm.mono hBbig_sub)
  have hKbig_src : K_big ⊆ ψ_ch.source := fun _ ⟨y, hy, hEq⟩ => hEq ▸ ψ_ch.map_target (hBbig_sub hy)
  have hχM_out : ∀ x ∉ K_big, χ_M x = 0 := by
    intro x hx
    dsimp [χ_M]
    split_ifs with hxs
    · have hy_not : ψ_ch x ∉ B_big := fun hy => hx ⟨ψ_ch x, hy, ψ_ch.left_inv hxs⟩
      have hout : (5 * ρ / 4) ^ 2 ≤ cancelUSq k (ψ_ch x) ∨ (5 * ρ / 4) ^ 2 ≤ cancelVSq k (ψ_ch x) ∨
          1 + 3 * δ_box / 4 ≤ |ψ_ch x k| := by
        by_contra h; push Not at h; exact hy_not ⟨h.1.le, h.2.1.le, h.2.2.le⟩
      dsimp [χ_euc]
      rcases hout with hu | hv | hk
      · rw [cancelBoxCut_zero_of_ge (by nlinarith only [hρ]) hu]; simp
      · rw [cancelBoxCut_zero_of_ge (by nlinarith only [hρ]) hv]; simp
      · have hksq : (1 + 3 * δ_box / 4) ^ 2 ≤ (ψ_ch x k) ^ 2 := by
          rw [← sq_abs (ψ_ch x k)]; exact pow_le_pow_left₀ (by linarith only [hδbox]) hk 2
        rw [cancelBoxCut_zero_of_ge (by nlinarith only [hδbox]) hksq]; simp
    · rfl
  have hχM_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ χ_M := by
    intro x
    by_cases hxs : x ∈ ψ_ch.source
    · have hcd : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (χ_euc ∘ ψ_ch) x :=
        hχeuc_sm.contMDiff.contMDiffAt.comp x ((contMDiffOn_of_mem_maximalAtlas hψ_ma).contMDiffAt (ψ_ch.open_source.mem_nhds hxs))
      exact hcd.congr_of_eventuallyEq (Filter.eventually_of_mem (ψ_ch.open_source.mem_nhds hxs) fun z hz => by simp [χ_M, hz])
    · have hxnot : x ∉ K_big := fun hk => hxs (hKbig_src hk)
      exact contMDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKbig_cpt.isClosed.isOpen_compl.mem_nhds hxnot) fun z hz => hχM_out z hz)
  have hψ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ψ_ch ψ_ch.source := contMDiffOn_of_mem_maximalAtlas hψ_ma
  have hψs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ψ_ch.symm ψ_ch.target := contMDiffOn_symm_of_mem_maximalAtlas hψ_ma
  let X_push : SmoothVectorField 5 M :=
    SmoothVectorField.pushforwardChart ψ_ch hψ_sm hψs_sm ΔV hΔV_sm χ_M hχM_sm K_big hKbig_cpt.isClosed hKbig_src hχM_out
  let X_cancel : SmoothVectorField 5 M := X_str.add X_push
  refine ⟨X_cancel, K_box, rfl, hKbox_cpt, hKbox_src, fun x hx => ?_, fun y hy => ?_⟩
  · change X_str.toFun x + X_push.toFun x = X_str.toFun x
    have h0 : X_push.toFun x = 0 := by
      by_cases hxs : x ∈ ψ_ch.source
      · have hy_not : ψ_ch x ∉ B_ρ := fun hy => hx ⟨ψ_ch x, hy, ψ_ch.left_inv hxs⟩
        have hzero_cast : ∀ {w₁ w₂ : M} (h : w₁ = w₂),
            (h ▸ (0 : TangentSpace (𝓘(ℝ, Euc5)) w₁)) = (0 : TangentSpace (𝓘(ℝ, Euc5)) w₂) := by
          intro w₁ w₂ h; subst h; rfl
        unfold X_push SmoothVectorField.pushforwardChart
        dsimp only
        simp only [hxs, ↓reduceDIte, hΔV_out _ hy_not]
        rw [map_zero, hzero_cast, smul_zero]
      · exact SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ (fun hk => hxs (hKbig_src hk))
    rw [h0, add_zero]
  · have hxs : ψ_ch.symm y ∈ ψ_ch.source := ψ_ch.map_target hy
    change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm y) (X_str.toFun (ψ_ch.symm y) + X_push.toFun (ψ_ch.symm y)) = _
    rw [map_add]
    have h1 : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm y) (X_str.toFun (ψ_ch.symm y)) = modelMorseVF k y := hψ_X y hy
    have h2 : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm y) (X_push.toFun (ψ_ch.symm y)) = ΔV y := by
      have hraw : chartVec ψ_ch X_push.toFun y = χ_M (ψ_ch.symm y) • ΔV y := by
        have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc5)) w₁),
            mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch w₂ (h ▸ u) =
              mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch w₁ u := by
          intro w₁ w₂ h; subst h; intro u; rfl
        unfold X_push SmoothVectorField.pushforwardChart chartVec
        dsimp only
        simp only [hxs, ↓reduceDIte, map_smul]
        rw [hcast (ψ_ch.left_inv hxs), ψ_ch.right_inv hy]
        change χ_M (ψ_ch.symm y) • ((mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm y))
          ((mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch.symm y) (ΔV y)) : Euc5) = χ_M (ψ_ch.symm y) • ΔV y
        have hψ_d : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm y) :=
          (hψ_sm.contMDiffAt (ψ_ch.open_source.mem_nhds hxs)).mdifferentiableAt (by simp)
        have hψs_d : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch.symm y :=
          (hψs_sm.contMDiffAt (ψ_ch.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
        have hcomp := mfderiv_comp y hψ_d hψs_d
        have hcomp_id : (ψ_ch ∘ ψ_ch.symm) =ᶠ[𝓝 y] id :=
          Filter.eventually_of_mem (ψ_ch.open_target.mem_nhds hy) fun z hz => ψ_ch.right_inv hz
        have hmid : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (ψ_ch ∘ ψ_ch.symm) y = ContinuousLinearMap.id ℝ Euc5 := by
          rw [hcomp_id.mfderiv_eq]; exact mfderiv_id
        have hval : (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm y))
            ((mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch.symm y) (ΔV y)) = ΔV y :=
          congrArg (fun L => L (ΔV y)) (hcomp.symm.trans hmid)
        rw [hval]
      change chartVec ψ_ch X_push.toFun y = ΔV y
      rw [hraw]
      by_cases hyB : y ∈ B_ρ
      · have hχ1 : χ_M (ψ_ch.symm y) = 1 := by
          dsimp [χ_M, χ_euc]; simp only [hxs, ↓reduceIte, ψ_ch.right_inv hy]
          rw [cancelBoxCut_one_of_le (by nlinarith only [hρ]) hyB.1,
            cancelBoxCut_one_of_le (by nlinarith only [hρ]) hyB.2.1,
            cancelBoxCut_one_of_le (by nlinarith only [hδbox]) (by rw [← sq_abs (y k)]; exact pow_le_pow_left₀ (abs_nonneg _) hyB.2.2 2)]
          ring
        rw [hχ1, one_smul]
      · rw [hΔV_out y hyB, smul_zero]
    rw [h1, h2]; dsimp [ΔV]; abel

/-- **Exit Theorem for `B_mod = {cancelUSq ≤ (5ρ/4)², cancelVSq ≤ (5ρ/4)², |y k| ≤ 1 + 3 δ_box / 4}`**:
Every trajectory of `modelCancelVF k δ_box ρ` starting inside `B_mod` exits `B_mod` in finite
forward time through `{cancelVSq = (5ρ/4)²} ∪ {y k = -(1 + 3 δ_box / 4)}`, and exits `B_mod`
in finite backward time through `{cancelUSq = (5ρ/4)²} ∪ {y k = +(1 + 3 δ_box / 4)}`! -/
private lemma modelCancelVF_box_mod_exit_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X_cancel X_cut : SmoothVectorField 5 M} {W₀ : Set M}
    (hXcut_eq : ∀ x ∈ W₀, X_cut.toFun x = X_cancel.toFun x)
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦ_sm : Continuous (Function.uncurry Φ))
    (hΦ_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {k : Fin 5} {R_ch δ_x δ_box ρ : ℝ}
    (hRch : 0 < R_ch) (hδbox : 0 < δ_box) (hδle : δ_box ≤ δ_x)
    (hρ : 0 < ρ) (hρ_lt : 2 * ρ < R_ch)
    {ψ_ch : OpenPartialHomeomorph M Euc5}
    (hψ_ma : ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hψ_tgt : ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x})
    (hψ_W₀ : ψ_ch.source ⊆ W₀)
    (hψ_X : ∀ y ∈ ψ_ch.target, chartVec ψ_ch X_cancel.toFun y = modelCancelVF k δ_box ρ y)
    {y₀ : Euc5}
    (hy₀ : cancelUSq k y₀ ≤ (5 * ρ / 4) ^ 2 ∧ cancelVSq k y₀ ≤ (5 * ρ / 4) ^ 2 ∧ |y₀ k| ≤ 1 + 3 * δ_box / 4) :
    let B_mod : Set Euc5 := {y : Euc5 | cancelUSq k y ≤ (5 * ρ / 4) ^ 2 ∧ cancelVSq k y ≤ (5 * ρ / 4) ^ 2 ∧ |y k| ≤ 1 + 3 * δ_box / 4}
    (∃ t₁ ≥ 0, (∀ s ∈ Set.Icc (0 : ℝ) t₁, Φ s (ψ_ch.symm y₀) ∈ ψ_ch.symm '' B_mod) ∧
      ∃ y₁ ∈ B_mod, Φ t₁ (ψ_ch.symm y₀) = ψ_ch.symm y₁ ∧
        (cancelVSq k y₁ = (5 * ρ / 4) ^ 2 ∨ y₁ k = -(1 + 3 * δ_box / 4))) ∧
    (∃ t₀ ≤ 0, (∀ s ∈ Set.Icc t₀ (0 : ℝ), Φ s (ψ_ch.symm y₀) ∈ ψ_ch.symm '' B_mod) ∧
      ∃ y_in ∈ B_mod, Φ t₀ (ψ_ch.symm y₀) = ψ_ch.symm y_in ∧
        (cancelUSq k y_in = (5 * ρ / 4) ^ 2 ∨ y_in k = 1 + 3 * δ_box / 4)) := by
  intro B_mod
  have hBmod_sub : B_mod ⊆ ψ_ch.target := fun y hy => by
    rw [hψ_tgt]
    have hnorm_sq : ‖dropCoord k y‖ ^ 2 = cancelUSq k y + cancelVSq k y := by
      have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
      have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
      have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
      linarith only [h1, hu, hv]
    refine ⟨?_, by linarith only [hy.2.2, hδbox, hδle]⟩
    have hsq : ‖dropCoord k y‖ ^ 2 < R_ch ^ 2 := by nlinarith only [hnorm_sq, hy.1, hy.2.1, hρ, hρ_lt, hRch]
    nlinarith only [hsq, norm_nonneg (dropCoord k y), hRch]
  have hBmod_cl : IsClosed B_mod :=
    (isClosed_le (contDiff_cancelUSq k).continuous continuous_const).inter
      ((isClosed_le (contDiff_cancelVSq k).continuous continuous_const).inter
        (isClosed_le (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const))
  have hBmod_cpt : IsCompact B_mod := by
    have hbdd : B_mod ⊆ Metric.closedBall (0 : Euc5) (2 * (5 * ρ / 4) + (1 + 3 * δ_box / 4)) := fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right, ← insertCoord_dropCoord k y]
      have hnorm_sq : ‖dropCoord k y‖ ^ 2 ≤ 2 * (5 * ρ / 4) ^ 2 := by
        have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
        have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by
          simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
        have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by
          simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
        nlinarith only [h1, hu, hv, hy.1, hy.2.1]
      have hdn : ‖dropCoord k y‖ ≤ 2 * (5 * ρ / 4) := by nlinarith only [hnorm_sq, norm_nonneg (dropCoord k y), hρ]
      exact (norm_insertCoord_le k _ _).trans (by linarith only [hdn, hy.2.2])
    exact (isCompact_closedBall _ _).of_isClosed_subset hBmod_cl hbdd
  let K_mod : Set M := ψ_ch.symm '' B_mod
  have hKmod_cl : IsClosed K_mod := (hBmod_cpt.image_of_continuousOn (ψ_ch.continuousOn_symm.mono hBmod_sub)).isClosed
  have hKmod_src : K_mod ⊆ ψ_ch.source := fun _ ⟨y, hy, hEq⟩ => hEq ▸ ψ_ch.map_target (hBmod_sub hy)
  let x₀ : M := ψ_ch.symm y₀
  let c : ℝ → M := fun s => Φ s x₀
  have hc_cont : Continuous c := hΦ_sm.comp (continuous_id.prodMk continuous_const)
  -- Helper: on any interval `[a, b]` where `c(s) ∈ K_mod`, `γ := ψ_ch ∘ c` solves `γ' = modelCancelVF k δ_box ρ (γ)`!
  have hderiv_on : ∀ {a b : ℝ}, (∀ s ∈ Set.Icc a b, c s ∈ K_mod) →
      (∀ s ∈ Set.Icc a b, ψ_ch (c s) ∈ B_mod ∧ c s = ψ_ch.symm (ψ_ch (c s))) ∧
      (∀ s ∈ Set.Icc a b, HasDerivAt (fun t => ψ_ch (c t)) (modelCancelVF k δ_box ρ (ψ_ch (c s))) s) := by
    intro a b hstay
    have hmem : ∀ s ∈ Set.Icc a b, ψ_ch (c s) ∈ B_mod ∧ c s = ψ_ch.symm (ψ_ch (c s)) := fun s hs => by
      rcases hstay s hs with ⟨y, hy, hEq⟩
      have hsrc : c s ∈ ψ_ch.source := hEq ▸ ψ_ch.map_target (hBmod_sub hy)
      rw [← hEq, ψ_ch.right_inv (hBmod_sub hy)]; exact ⟨hy, rfl⟩
    refine ⟨hmem, fun s hs => ?_⟩
    have hsrc : c s ∈ ψ_ch.source := hKmod_src (hstay s hs)
    have hd := (hΦ_curve x₀).2 s trivial ψ_ch hψ_ma hsrc
    have hcv : chartVec ψ_ch X_cut.toFun (ψ_ch (c s)) = modelCancelVF k δ_box ρ (ψ_ch (c s)) := by
      rw [← hψ_X (ψ_ch (c s)) (hBmod_sub (hmem s hs).1)]
      dsimp only [chartVec]; rw [ψ_ch.left_inv hsrc, hXcut_eq _ (hψ_W₀ hsrc)]
    rwa [hcv] at hd
  -- Key residence bound on `B_mod`: NO trajectory can stay inside `K_mod` for length `> T_max`!
  let T_res : ℝ := Real.log 4 / 2 + (2 + 4 * δ_box / 3) / min 1 (2 * δ_box / 3)
  let T_uv : ℝ := Real.log (25 / 16 : ℝ) / 4 + 1
  let T_max : ℝ := 2 * T_uv + T_res + 2
  have hTuv_pos : 0 < T_uv := by dsimp [T_uv]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 25 / 16)]
  have hTres_pos : 0 < T_res := by dsimp [T_res]; positivity
  have hTmax_pos : 0 < T_max := by dsimp [T_max]; linarith only [hTuv_pos, hTres_pos]
  have hno_long_stay : ∀ a b : ℝ, b - a > T_max → ¬ (∀ s ∈ Set.Icc a b, c s ∈ K_mod) := by
    intro a b hlen hstay
    obtain ⟨hmem, hd⟩ := hderiv_on hstay
    let γ : ℝ → Euc5 := fun t => ψ_ch (c t)
    have hab : a ≤ b := by linarith only [hlen, hTmax_pos]
    -- On `[a + T_uv, b - T_uv]`, BOTH `cancelUSq ≤ ρ²` AND `cancelVSq ≤ ρ²`!
    let a₁ : ℝ := a + T_uv
    let b₁ : ℝ := b - T_uv
    have ha1_lt_b1 : a₁ + T_res + 2 < b₁ := by dsimp [a₁, b₁, T_max] at hlen ⊢; linarith only [hlen]
    have huv_in : ∀ s ∈ Set.Icc a₁ b₁, cancelUSq k (γ s) ≤ ρ ^ 2 ∧ cancelVSq k (γ s) ≤ ρ ^ 2 := by
      intro s hs
      have hsI : s ∈ Set.Icc a b := ⟨by dsimp [a₁] at hs; linarith only [hs.1, hTuv_pos],
        by dsimp [b₁] at hs; linarith only [hs.2, hTuv_pos]⟩
      have hU := (modelCancelVF_uv_exp_laws hab hd ⟨le_rfl, hab⟩ hsI).1
      have hV := (modelCancelVF_uv_exp_laws hab hd ⟨hab, le_rfl⟩ hsI).2
      have he_u : Real.exp (-4 * (s - a)) ≤ 16 / 25 := by
        have h1 : -4 * (s - a) ≤ -Real.log (25 / 16 : ℝ) := by dsimp [a₁, T_uv] at hs; linarith only [hs.1]
        calc Real.exp (-4 * (s - a)) ≤ Real.exp (-Real.log (25 / 16 : ℝ)) := Real.exp_le_exp.mpr h1
          _ = (Real.exp (Real.log (25 / 16 : ℝ)))⁻¹ := Real.exp_neg _
          _ = 16 / 25 := by rw [Real.exp_log (by norm_num)]; norm_num
      have he_v : Real.exp (4 * (s - b)) ≤ 16 / 25 := by
        have h1 : 4 * (s - b) ≤ -Real.log (25 / 16 : ℝ) := by dsimp [b₁, T_uv] at hs; linarith only [hs.2]
        calc Real.exp (4 * (s - b)) ≤ Real.exp (-Real.log (25 / 16 : ℝ)) := Real.exp_le_exp.mpr h1
          _ = (Real.exp (Real.log (25 / 16 : ℝ)))⁻¹ := Real.exp_neg _
          _ = 16 / 25 := by rw [Real.exp_log (by norm_num)]; norm_num
      constructor
      · rw [hU]; calc Real.exp (-4 * (s - a)) * cancelUSq k (γ a) ≤ (16 / 25) * (5 * ρ / 4) ^ 2 :=
              mul_le_mul he_u (hmem a ⟨le_rfl, hab⟩).1.1 (cancelUSq_nonneg _ _) (by norm_num)
          _ = ρ ^ 2 := by ring
      · rw [hV]; calc Real.exp (4 * (s - b)) * cancelVSq k (γ b) ≤ (16 / 25) * (5 * ρ / 4) ^ 2 :=
              mul_le_mul he_v (hmem b ⟨hab, le_rfl⟩).1.2.1 (cancelVSq_nonneg _ _) (by norm_num)
          _ = ρ ^ 2 := by ring
    -- Whenever `|γ s k| ≥ 1 + 2 δ_box / 3`, `(γ · k)' ≤ -4 δ_box / 3`!
    have hxk_d : ∀ s ∈ Set.Icc a b, HasDerivAt (fun t => γ t k) (modelCancelVF k δ_box ρ (γ s) k) s := fun s hs =>
      (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hd s hs)
    have hxk_neg_outer : ∀ s ∈ Set.Icc a b, 1 + 2 * δ_box / 3 ≤ |γ s k| → modelCancelVF k δ_box ρ (γ s) k ≤ -(4 * δ_box / 3) := by
      intro s _ hx
      rw [modelCancelVF_eq_modelMorseVF_outside hδbox hρ (Or.inr (Or.inr hx))]
      have hlt : ¬ (k.1 < k.1) := lt_irrefl _
      change (if k.1 < k.1 then -2 * γ s k else if k = k then 1 - (γ s k) ^ 2 else 2 * γ s k) ≤ -(4 * δ_box / 3)
      simp only [hlt, ↓reduceIte]
      have hsq : (1 + 2 * δ_box / 3) ^ 2 ≤ (γ s k) ^ 2 := by
        rw [← sq_abs (γ s k)]; exact pow_le_pow_left₀ (by linarith only [hδbox]) hx 2
      nlinarith only [hsq, hδbox]
    -- Show `|γ s k| ≤ 1 + 2 δ_box / 3` on `[a₁ + 1, b₁ - 1]` (otherwise `γ · k` drops out of `[-1-3δ/4, 1+3δ/4]` in time `< 1`!)
    have hγk_cont : ContinuousOn (fun t => γ t k) (Set.Icc a b) := fun s hs =>
      (hxk_d s hs).continuousAt.continuousWithinAt
    have hcore_xk : ∀ s ∈ Set.Icc (a₁ + 1) (b₁ - 1), |γ s k| ≤ 1 + 2 * δ_box / 3 := by
      intro s hs
      have hs_ab : s ∈ Set.Icc a b := ⟨by dsimp [a₁] at hs; linarith only [hs.1, hTuv_pos],
        by dsimp [b₁] at hs; linarith only [hs.2, hTuv_pos]⟩
      rw [abs_le]; constructor
      · by_contra hlt; push Not at hlt
        have hs1_ab : Set.Icc s (s + 1) ⊆ Set.Icc a b := fun u hu =>
          ⟨hs_ab.1.trans hu.1, by dsimp [b₁] at hs; linarith only [hu.2, hs.2, hTuv_pos]⟩
        have hdrop : ∀ t ∈ Set.Icc s (s + 1), γ t k < -(1 + 2 * δ_box / 3) := by
          intro t ht
          by_contra hge; push Not at hge
          let S : Set ℝ := Set.Icc s t ∩ (fun u => γ u k) ⁻¹' Set.Ici (-(1 + 2 * δ_box / 3))
          have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hge⟩
          have hS_bdd : BddBelow S := ⟨s, fun u hu => hu.1.1⟩
          have hS_cl : IsClosed S :=
            (hγk_cont.mono (fun u hu => hs1_ab ⟨hu.1, hu.2.trans ht.2⟩)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
          let u₀ : ℝ := sInf S
          have hu₀_mem : u₀ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
          have hu₀_ge : -(1 + 2 * δ_box / 3) ≤ γ u₀ k := hu₀_mem.2
          have hs_lt_u₀ : s < u₀ := lt_of_le_of_ne hu₀_mem.1.1 fun hEq => by linarith only [hEq ▸ hu₀_ge, hlt]
          have hneg_Ioo : ∀ u ∈ Set.Ioo s u₀, γ u k < -(1 + 2 * δ_box / 3) := fun u hu => by
            by_contra hge'; push Not at hge'
            exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hu.1.le, hu.2.le.trans hu₀_mem.1.2⟩, hge'⟩) hu.2
          obtain ⟨m, hm, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => γ u k)
            (fun u => modelCancelVF k δ_box ρ (γ u) k) hs_lt_u₀
            (hγk_cont.mono fun u hu => hs1_ab ⟨hu.1, hu.2.trans (hu₀_mem.1.2.trans ht.2)⟩)
            (fun u hu => hxk_d u (hs1_ab ⟨hu.1.le, hu.2.le.trans (hu₀_mem.1.2.trans ht.2)⟩))
          have hm_neg := hxk_neg_outer m (hs1_ab ⟨hm.1.le, hm.2.le.trans (hu₀_mem.1.2.trans ht.2)⟩)
            (by rw [abs_of_neg (by linarith only [hneg_Ioo m hm, hδbox])]; linarith only [hneg_Ioo m hm])
          have hdiff : γ u₀ k - γ s k ≤ -(4 * δ_box / 3) * (u₀ - s) := by
            rw [hslope, div_le_iff₀ (sub_pos.mpr hs_lt_u₀)] at hm_neg; exact hm_neg
          have hpos_mul : 0 < (4 * δ_box / 3) * (u₀ - s) := mul_pos (by linarith only [hδbox]) (sub_pos.mpr hs_lt_u₀)
          linarith only [hdiff, hpos_mul, hlt, hu₀_ge]
        obtain ⟨m, hm, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => γ u k)
          (fun u => modelCancelVF k δ_box ρ (γ u) k) (by linarith : s < s + 1)
          (hγk_cont.mono hs1_ab) (fun u hu => hxk_d u (hs1_ab ⟨hu.1.le, hu.2.le⟩))
        have hm_neg := hxk_neg_outer m (hs1_ab ⟨hm.1.le, hm.2.le⟩)
          (by rw [abs_of_neg (by linarith only [hdrop m ⟨hm.1.le, hm.2.le⟩, hδbox])]; linarith only [hdrop m ⟨hm.1.le, hm.2.le⟩])
        rw [hslope, show s + 1 - s = 1 by ring, div_one] at hm_neg
        have hbd := (abs_le.mp (hmem (s + 1) (hs1_ab ⟨by linarith, le_rfl⟩)).1.2.2).1
        linarith only [hm_neg, hlt, hbd, hδbox]
      · by_contra hgt; push Not at hgt
        have hs1_ab : Set.Icc (s - 1) s ⊆ Set.Icc a b := fun u hu =>
          ⟨by dsimp [a₁] at hs; linarith only [hu.1, hs.1, hTuv_pos], hu.2.trans hs_ab.2⟩
        have hhigh : ∀ t ∈ Set.Icc (s - 1) s, 1 + 2 * δ_box / 3 < γ t k := by
          intro t ht
          by_contra hle; push Not at hle
          let S : Set ℝ := Set.Icc t s ∩ (fun u => γ u k) ⁻¹' Set.Iic (1 + 2 * δ_box / 3)
          have hS_ne : S.Nonempty := ⟨t, ⟨le_rfl, ht.2⟩, hle⟩
          have hS_bdd : BddAbove S := ⟨s, fun u hu => hu.1.2⟩
          have hS_cl : IsClosed S :=
            (hγk_cont.mono (fun u hu => hs1_ab ⟨ht.1.trans hu.1, hu.2⟩)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          let u₀ : ℝ := sSup S
          have hu₀_mem : u₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
          have hu₀_le : γ u₀ k ≤ 1 + 2 * δ_box / 3 := hu₀_mem.2
          have hu₀_lt_s : u₀ < s := lt_of_le_of_ne hu₀_mem.1.2 fun hEq => by linarith only [hEq ▸ hu₀_le, hgt]
          have hpos_Ioo : ∀ u ∈ Set.Ioo u₀ s, 1 + 2 * δ_box / 3 < γ u k := fun u hu => by
            by_contra hle'; push Not at hle'
            exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨hu₀_mem.1.1.trans hu.1.le, hu.2.le⟩, hle'⟩) hu.1
          obtain ⟨m, hm, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => γ u k)
            (fun u => modelCancelVF k δ_box ρ (γ u) k) hu₀_lt_s
            (hγk_cont.mono fun u hu => hs1_ab ⟨ht.1.trans (hu₀_mem.1.1.trans hu.1), hu.2⟩)
            (fun u hu => hxk_d u (hs1_ab ⟨ht.1.trans (hu₀_mem.1.1.trans hu.1.le), hu.2.le⟩))
          have hm_neg := hxk_neg_outer m (hs1_ab ⟨ht.1.trans (hu₀_mem.1.1.trans hm.1.le), hm.2.le⟩)
            (by rw [abs_of_pos (by linarith only [hpos_Ioo m hm, hδbox])]; linarith only [hpos_Ioo m hm])
          have hdiff : γ s k - γ u₀ k ≤ -(4 * δ_box / 3) * (s - u₀) := by
            rw [hslope, div_le_iff₀ (sub_pos.mpr hu₀_lt_s)] at hm_neg; exact hm_neg
          have hpos_mul : 0 < (4 * δ_box / 3) * (s - u₀) := mul_pos (by linarith only [hδbox]) (sub_pos.mpr hu₀_lt_s)
          linarith only [hdiff, hpos_mul, hgt, hu₀_le]
        obtain ⟨m, hm, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => γ u k)
          (fun u => modelCancelVF k δ_box ρ (γ u) k) (by linarith : s - 1 < s)
          (hγk_cont.mono hs1_ab) (fun u hu => hxk_d u (hs1_ab ⟨hu.1.le, hu.2.le⟩))
        have hm_neg := hxk_neg_outer m (hs1_ab ⟨hm.1.le, hm.2.le⟩)
          (by rw [abs_of_pos (by linarith only [hhigh m ⟨hm.1.le, hm.2.le⟩, hδbox])]; linarith only [hhigh m ⟨hm.1.le, hm.2.le⟩])
        rw [hslope, show s - (s - 1) = 1 by ring, div_one] at hm_neg
        have hbd := (abs_le.mp (hmem (s - 1) (hs1_ab ⟨le_rfl, by linarith⟩)).1.2.2).2
        linarith only [hm_neg, hgt, hbd, hδbox]
    -- Now on `[a₁ + 1, b₁ - 1]`, `γ` stays inside `B_ρ` for length `b₁ - a₁ - 2 > T_res` — contradicting `modelCancelVF_box_residence_bound`!
    have hbound := modelCancelVF_box_residence_bound hδbox hρ (a := a₁ + 1) (b := b₁ - 1) (by linarith only [ha1_lt_b1, hTres_pos])
      (fun s hs => hd s ⟨by dsimp [a₁] at hs; linarith only [hs.1, hTuv_pos], by dsimp [b₁] at hs; linarith only [hs.2, hTuv_pos]⟩)
      (fun s hs => ⟨(huv_in s ⟨by linarith only [hs.1], by linarith only [hs.2]⟩).1,
        (huv_in s ⟨by linarith only [hs.1], by linarith only [hs.2]⟩).2, hcore_xk s hs⟩)
    dsimp only [T_res] at ha1_lt_b1
    linarith only [ha1_lt_b1, hbound]
  -- Forward and backward exit times via `sInf {t ≥ 0 | c t ∉ K_mod}` and `sSup {t ≤ 0 | c t ∉ K_mod}`!
  have hc0_in : c 0 ∈ K_mod := ⟨y₀, hy₀, by dsimp [c, x₀]; rw [hΦ0]⟩
  constructor
  · -- **Forward exit**:
    let S_fwd : Set ℝ := {t ∈ Set.Icc (0 : ℝ) (T_max + 1) | c t ∉ K_mod}
    have hSfwd_ne : S_fwd.Nonempty := by
      by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE
      exact hno_long_stay 0 (T_max + 1) (by linarith) fun s hs => by
        by_contra hnot; exact Set.eq_empty_iff_forall_notMem.mp hE s ⟨hs, hnot⟩
    have hSfwd_bdd : BddBelow S_fwd := ⟨0, fun t ht => ht.1.1⟩
    let t₁ : ℝ := sInf S_fwd
    have ht1_nn : 0 ≤ t₁ := le_csInf hSfwd_ne fun t ht => ht.1.1
    have ht1_stay : ∀ s ∈ Set.Icc (0 : ℝ) t₁, c s ∈ K_mod := by
      intro s hs
      by_cases hlt : s < t₁
      · by_contra hnot
        have hs_le : s ≤ T_max + 1 := by
          obtain ⟨t_w, ht_w⟩ := hSfwd_ne
          exact hlt.le.trans ((csInf_le hSfwd_bdd ht_w).trans ht_w.1.2)
        exact not_lt_of_ge (csInf_le hSfwd_bdd ⟨⟨hs.1, hs_le⟩, hnot⟩) hlt
      · have hs_eq : s = t₁ := le_antisymm hs.2 (not_lt.mp hlt)
        subst hs_eq
        by_contra hnot
        by_cases ht0 : t₁ = 0
        · exact hnot (ht0 ▸ hc0_in)
        · have ht_pos : 0 < t₁ := lt_of_le_of_ne ht1_nn (Ne.symm ht0)
          obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hKmod_cl.isOpen_compl.preimage hc_cont) t₁ hnot
          let s' : ℝ := max 0 (t₁ - δ / 2)
          have hs'_lt : s' < t₁ := max_lt ht_pos (by linarith only [hδ_pos])
          have hs'_ball : s' ∈ Metric.ball t₁ δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by have : t₁ - δ / 2 ≤ s' := le_max_right _ _; linarith only [this, hδ_pos],
                   by linarith only [hs'_lt, hδ_pos]⟩
          have hs'_le : s' ≤ T_max + 1 := by
            obtain ⟨t_w, ht_w⟩ := hSfwd_ne
            exact hs'_lt.le.trans ((csInf_le hSfwd_bdd ht_w).trans ht_w.1.2)
          exact not_lt_of_ge (csInf_le hSfwd_bdd ⟨⟨le_max_left _ _, hs'_le⟩, hδ_sub hs'_ball⟩) hs'_lt
    obtain ⟨hmem, _⟩ := hderiv_on ht1_stay
    let y₁ : Euc5 := ψ_ch (c t₁)
    have hy₁_B : y₁ ∈ B_mod := (hmem t₁ ⟨ht1_nn, le_rfl⟩).1
    refine ⟨t₁, ht1_nn, ht1_stay, y₁, hy₁_B, (hmem t₁ ⟨ht1_nn, le_rfl⟩).2, ?_⟩
    by_contra hneither; push Not at hneither
    have hv_lt : cancelVSq k y₁ < (5 * ρ / 4) ^ 2 := lt_of_le_of_ne hy₁_B.2.1 hneither.1
    have hxk_gt : -(1 + 3 * δ_box / 4) < y₁ k := lt_of_le_of_ne (abs_le.mp hy₁_B.2.2).1 (Ne.symm hneither.2)
    have hsrc1 : c t₁ ∈ ψ_ch.source := hKmod_src (ht1_stay t₁ ⟨ht1_nn, le_rfl⟩)
    obtain ⟨ε₁, hε1_pos, hε1_src⟩ := Metric.isOpen_iff.mp (ψ_ch.open_source.preimage hc_cont) t₁ hsrc1
    let γ : ℝ → Euc5 := fun t => ψ_ch (c t)
    have hγ_d : ∀ t ∈ Metric.ball t₁ ε₁, HasDerivAt γ (modelCancelVF k δ_box ρ (γ t)) t := fun t ht => by
      have hsrc : c t ∈ ψ_ch.source := hε1_src ht
      have hd := (hΦ_curve x₀).2 t trivial ψ_ch hψ_ma hsrc
      have hcv : chartVec ψ_ch X_cut.toFun (γ t) = modelCancelVF k δ_box ρ (γ t) := by
        rw [← hψ_X (γ t) (ψ_ch.map_source hsrc)]
        dsimp only [chartVec, γ]; rw [ψ_ch.left_inv hsrc, hXcut_eq _ (hψ_W₀ hsrc)]
      rwa [hcv] at hd
    have hγ_cont : ContinuousAt γ t₁ := (hγ_d t₁ (Metric.mem_ball_self hε1_pos)).continuousAt
    have hV_ev : ∀ᶠ t in 𝓝 t₁, cancelVSq k (γ t) < (5 * ρ / 4) ^ 2 :=
      ((contDiff_cancelVSq k).continuous.continuousAt.comp hγ_cont).preimage_mem_nhds (isOpen_Iio.mem_nhds hv_lt)
    have hlo_ev : ∀ᶠ t in 𝓝 t₁, -(1 + 3 * δ_box / 4) < γ t k :=
      ((EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous.continuousAt.comp hγ_cont).preimage_mem_nhds (isOpen_Ioi.mem_nhds hxk_gt)
    have hhi_ev : ∀ᶠ t in 𝓝[≥] t₁, γ t k ≤ 1 + 3 * δ_box / 4 := by
      by_cases hlt : y₁ k < 1 + 3 * δ_box / 4
      · have h1 : ∀ᶠ t in 𝓝 t₁, γ t k < 1 + 3 * δ_box / 4 :=
          ((EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous.continuousAt.comp hγ_cont).preimage_mem_nhds
            (isOpen_Iio.mem_nhds hlt)
        exact nhdsWithin_le_nhds (h1.mono fun _ h => h.le)
      · have heq : y₁ k = 1 + 3 * δ_box / 4 := le_antisymm (abs_le.mp hy₁_B.2.2).2 (not_lt.mp hlt)
        have hdk : HasDerivAt (fun t => γ t k) (modelCancelVF k δ_box ρ y₁ k) t₁ :=
          (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₁ (hγ_d t₁ (Metric.mem_ball_self hε1_pos))
        have hd_neg : modelCancelVF k δ_box ρ y₁ k < 0 := by
          have hout : 1 + 2 * δ_box / 3 ≤ |y₁ k| := by rw [heq, abs_of_pos (by linarith only [hδbox])]; linarith only [hδbox]
          rw [modelCancelVF_eq_modelMorseVF_outside hδbox hρ (Or.inr (Or.inr hout))]
          have hlt' : ¬ (k.1 < k.1) := lt_irrefl _
          change (if k.1 < k.1 then -2 * y₁ k else if k = k then 1 - (y₁ k) ^ 2 else 2 * y₁ k) < 0
          simp only [hlt', ↓reduceIte, heq]; nlinarith only [hδbox]
        have hlt_right : ∀ᶠ t in 𝓝[>] t₁, γ t k < γ t₁ k := eventually_lt_of_hasDerivAt_neg hdk hd_neg
        rw [eventually_nhdsWithin_iff] at hlt_right ⊢
        filter_upwards [hlt_right] with t ht hge
        change t₁ ≤ t at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact heq.le
        · exact (ht hgt).le.trans heq.le
    have hall : ∀ᶠ t in 𝓝[≥] t₁, t ∈ Metric.ball t₁ ε₁ ∧ cancelVSq k (γ t) < (5 * ρ / 4) ^ 2 ∧
        -(1 + 3 * δ_box / 4) < γ t k ∧ γ t k ≤ 1 + 3 * δ_box / 4 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₁ hε1_pos),
        nhdsWithin_le_nhds hV_ev, nhdsWithin_le_nhds hlo_ev, hhi_ev] with t a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hall)
    -- Show EVERY `t ∈ [t₁, t₁ + δ/2]` lies in `K_mod`, contradicting `t₁ = sInf S_fwd`!
    have hstay_more : ∀ t ∈ Set.Icc t₁ (t₁ + δ / 2), c t ∈ K_mod := by
      intro t ht
      have ht_ball : ∀ s ∈ Set.Icc t₁ t, s ∈ Metric.ball t₁ ε₁ := fun s hs =>
        (hδ_prop (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith only [hs.2, ht.2, hδ_pos]) hs.1).1
      have hU := (modelCancelVF_uv_exp_laws ht.1 (fun s hs => hγ_d s (ht_ball s hs)) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩).1
      have hU_le : cancelUSq k (γ t) ≤ (5 * ρ / 4) ^ 2 := by
        rw [hU]
        have he1 : Real.exp (-4 * (t - t₁)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht.1])
        exact (mul_le_mul_of_nonneg_right he1 (cancelUSq_nonneg _ _)).trans (by rw [one_mul]; exact hy₁_B.1)
      have hp := hδ_prop (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith only [ht.2, hδ_pos]) ht.1
      have hγ_B : γ t ∈ B_mod := ⟨hU_le, hp.2.1.le, abs_le.mpr ⟨hp.2.2.1.le, hp.2.2.2⟩⟩
      exact ⟨γ t, hγ_B, ψ_ch.left_inv (hε1_src hp.1)⟩
    obtain ⟨t_out, ht_out_mem, ht_out_lt⟩ := Real.lt_sInf_add_pos hSfwd_ne (half_pos hδ_pos)
    exact ht_out_mem.2 (hstay_more t_out ⟨csInf_le hSfwd_bdd ht_out_mem, ht_out_lt.le⟩)
  · -- **Backward exit** (exact dual via `t₀ := sSup {t ∈ Icc (-(T_max + 1)) 0 | c t ∉ K_mod}`):
    let S_bwd : Set ℝ := {t ∈ Set.Icc (-(T_max + 1)) (0 : ℝ) | c t ∉ K_mod}
    have hSbwd_ne : S_bwd.Nonempty := by
      by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE
      exact hno_long_stay (-(T_max + 1)) 0 (by linarith) fun s hs => by
        by_contra hnot; exact Set.eq_empty_iff_forall_notMem.mp hE s ⟨hs, hnot⟩
    have hSbwd_bdd : BddAbove S_bwd := ⟨0, fun t ht => ht.1.2⟩
    let t₀ : ℝ := sSup S_bwd
    have ht0_np : t₀ ≤ 0 := csSup_le hSbwd_ne fun t ht => ht.1.2
    have ht0_stay : ∀ s ∈ Set.Icc t₀ (0 : ℝ), c s ∈ K_mod := by
      intro s hs
      by_cases hgt : t₀ < s
      · by_contra hnot
        have hs_ge : -(T_max + 1) ≤ s := by
          obtain ⟨t_w, ht_w⟩ := hSbwd_ne
          exact ht_w.1.1.trans ((le_csSup hSbwd_bdd ht_w).trans hgt.le)
        exact not_lt_of_ge (le_csSup hSbwd_bdd ⟨⟨hs_ge, hs.2⟩, hnot⟩) hgt
      · have hs_eq : s = t₀ := le_antisymm (not_lt.mp hgt) hs.1
        subst hs_eq
        by_contra hnot
        by_cases ht0 : t₀ = 0
        · exact hnot (ht0 ▸ hc0_in)
        · have ht_neg : t₀ < 0 := lt_of_le_of_ne ht0_np ht0
          obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hKmod_cl.isOpen_compl.preimage hc_cont) t₀ hnot
          let s' : ℝ := min 0 (t₀ + δ / 2)
          have hs'_gt : t₀ < s' := lt_min ht_neg (by linarith only [hδ_pos])
          have hs'_ball : s' ∈ Metric.ball t₀ δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith only [hs'_gt, hδ_pos],
                   by have : s' ≤ t₀ + δ / 2 := min_le_right _ _; linarith only [this, hδ_pos]⟩
          have hs'_ge : -(T_max + 1) ≤ s' := by
            obtain ⟨t_w, ht_w⟩ := hSbwd_ne
            exact ht_w.1.1.trans ((le_csSup hSbwd_bdd ht_w).trans hs'_gt.le)
          exact not_lt_of_ge (le_csSup hSbwd_bdd ⟨⟨hs'_ge, min_le_left _ _⟩, hδ_sub hs'_ball⟩) hs'_gt
    obtain ⟨hmem, _⟩ := hderiv_on ht0_stay
    let y_in : Euc5 := ψ_ch (c t₀)
    have hyin_B : y_in ∈ B_mod := (hmem t₀ ⟨le_rfl, ht0_np⟩).1
    refine ⟨t₀, ht0_np, ht0_stay, y_in, hyin_B, (hmem t₀ ⟨le_rfl, ht0_np⟩).2, ?_⟩
    by_contra hneither; push Not at hneither
    have hu_lt : cancelUSq k y_in < (5 * ρ / 4) ^ 2 := lt_of_le_of_ne hyin_B.1 hneither.1
    have hxk_lt : y_in k < 1 + 3 * δ_box / 4 := lt_of_le_of_ne (abs_le.mp hyin_B.2.2).2 hneither.2
    have hsrc0 : c t₀ ∈ ψ_ch.source := hKmod_src (ht0_stay t₀ ⟨le_rfl, ht0_np⟩)
    obtain ⟨ε₀, hε0_pos, hε0_src⟩ := Metric.isOpen_iff.mp (ψ_ch.open_source.preimage hc_cont) t₀ hsrc0
    let γ : ℝ → Euc5 := fun t => ψ_ch (c t)
    have hγ_d : ∀ t ∈ Metric.ball t₀ ε₀, HasDerivAt γ (modelCancelVF k δ_box ρ (γ t)) t := fun t ht => by
      have hsrc : c t ∈ ψ_ch.source := hε0_src ht
      have hd := (hΦ_curve x₀).2 t trivial ψ_ch hψ_ma hsrc
      have hcv : chartVec ψ_ch X_cut.toFun (γ t) = modelCancelVF k δ_box ρ (γ t) := by
        rw [← hψ_X (γ t) (ψ_ch.map_source hsrc)]
        dsimp only [chartVec, γ]; rw [ψ_ch.left_inv hsrc, hXcut_eq _ (hψ_W₀ hsrc)]
      rwa [hcv] at hd
    have hγ_cont : ContinuousAt γ t₀ := (hγ_d t₀ (Metric.mem_ball_self hε0_pos)).continuousAt
    have hU_ev : ∀ᶠ t in 𝓝 t₀, cancelUSq k (γ t) < (5 * ρ / 4) ^ 2 :=
      ((contDiff_cancelUSq k).continuous.continuousAt.comp hγ_cont).preimage_mem_nhds (isOpen_Iio.mem_nhds hu_lt)
    have hhi_ev : ∀ᶠ t in 𝓝 t₀, γ t k < 1 + 3 * δ_box / 4 :=
      ((EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous.continuousAt.comp hγ_cont).preimage_mem_nhds (isOpen_Iio.mem_nhds hxk_lt)
    have hlo_ev : ∀ᶠ t in 𝓝[≤] t₀, -(1 + 3 * δ_box / 4) ≤ γ t k := by
      by_cases hgt : -(1 + 3 * δ_box / 4) < y_in k
      · have h1 : ∀ᶠ t in 𝓝 t₀, -(1 + 3 * δ_box / 4) < γ t k :=
          ((EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous.continuousAt.comp hγ_cont).preimage_mem_nhds
            (isOpen_Ioi.mem_nhds hgt)
        exact nhdsWithin_le_nhds (h1.mono fun _ h => h.le)
      · have heq : y_in k = -(1 + 3 * δ_box / 4) := le_antisymm (not_lt.mp hgt) (abs_le.mp hyin_B.2.2).1
        have hdk : HasDerivAt (fun t => γ t k) (modelCancelVF k δ_box ρ y_in k) t₀ :=
          (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₀ (hγ_d t₀ (Metric.mem_ball_self hε0_pos))
        have hd_neg : modelCancelVF k δ_box ρ y_in k < 0 := by
          have hout : 1 + 2 * δ_box / 3 ≤ |y_in k| := by rw [heq, abs_neg, abs_of_pos (by linarith only [hδbox])]; linarith only [hδbox]
          rw [modelCancelVF_eq_modelMorseVF_outside hδbox hρ (Or.inr (Or.inr hout))]
          have hlt' : ¬ (k.1 < k.1) := lt_irrefl _
          change (if k.1 < k.1 then -2 * y_in k else if k = k then 1 - (y_in k) ^ 2 else 2 * y_in k) < 0
          simp only [hlt', ↓reduceIte, heq]; nlinarith only [hδbox]
        have hgt_left : ∀ᶠ t in 𝓝[<] t₀, γ t₀ k < γ t k := eventually_gt_of_hasDerivAt_neg hdk hd_neg
        rw [eventually_nhdsWithin_iff] at hgt_left ⊢
        filter_upwards [hgt_left] with t ht hle
        change t ≤ t₀ at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact heq.ge
        · exact heq.ge.trans (ht hlt).le
    have hall : ∀ᶠ t in 𝓝[≤] t₀, t ∈ Metric.ball t₀ ε₀ ∧ cancelUSq k (γ t) < (5 * ρ / 4) ^ 2 ∧
        -(1 + 3 * δ_box / 4) ≤ γ t k ∧ γ t k < 1 + 3 * δ_box / 4 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hε0_pos),
        nhdsWithin_le_nhds hU_ev, hlo_ev, nhdsWithin_le_nhds hhi_ev] with t a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hall)
    have hstay_more : ∀ t ∈ Set.Icc (t₀ - δ / 2) t₀, c t ∈ K_mod := by
      intro t ht
      have ht_ball : ∀ s ∈ Set.Icc t t₀, s ∈ Metric.ball t₀ ε₀ := fun s hs =>
        (hδ_prop (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]; linarith only [hs.1, ht.1, hδ_pos]) hs.2).1
      have hV := (modelCancelVF_uv_exp_laws ht.2 (fun s hs => hγ_d s (ht_ball s hs)) ⟨ht.2, le_rfl⟩ ⟨le_rfl, ht.2⟩).2
      have hV_le : cancelVSq k (γ t) ≤ (5 * ρ / 4) ^ 2 := by
        rw [hV]
        have he1 : Real.exp (4 * (t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht.2])
        exact (mul_le_mul_of_nonneg_right he1 (cancelVSq_nonneg _ _)).trans (by rw [one_mul]; exact hyin_B.2.1)
      have hp := hδ_prop (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith only [ht.1, hδ_pos]) ht.2
      have hγ_B : γ t ∈ B_mod := ⟨hp.2.1.le, hV_le, abs_le.mpr ⟨hp.2.2.1, hp.2.2.2.le⟩⟩
      exact ⟨γ t, hγ_B, ψ_ch.left_inv (hε0_src hp.1)⟩
    obtain ⟨t_out, ht_out_mem, ht_out_gt⟩ := exists_lt_of_lt_csSup hSbwd_ne (by linarith only [hδ_pos] : t₀ - δ / 2 < sSup S_bwd)
    exact ht_out_mem.2 (hstay_more t_out ⟨ht_out_gt.le, le_csSup hSbwd_bdd ht_out_mem⟩)

/-- **Zero-Free Cobordism Height Reconstruction from Transiting `X_cancel` (`exists_cancel_height_from_transiting_5d`)**:
Given `X_cancel` with `0 < X_cancel.lieDeriv F` on `W₀ \ K_box`, compact `K_box ⊆ interior K_mod`,
compact `K_mod ⊆ W₀ ∩ {a + 2η < F < b - 2η}`, and a global flow `Φ_cancel` of `X_cancel_cut`
whose trajectories through EVERY `x ∈ K_mod` transit inside `W₀` from `{F < a}` to `{F > b}`,
produces `F_new` agreeing with `F` outside a compact `K_sat ⊆ W₀ ∩ {a + η/2 ≤ F ≤ b - η/2}`
such that `0 < X_cancel.lieDeriv F_new x` for EVERY `x ∈ W₀`! -/
private lemma exists_cancel_height_from_transiting_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {a b η : ℝ} (hη : 0 < η) (hba : 4 * η < b - a)
    {W₀ K_box K_mod : Set M} (hW₀_open : IsOpen W₀)
    (hKbox_cpt : IsCompact K_box) (hKmod_cpt : IsCompact K_mod)
    (hKbox_int : K_box ⊆ interior K_mod) (hKmod_W₀ : K_mod ⊆ W₀)
    (hKmod_ht : ∀ x ∈ K_mod, a + 2 * η < F x ∧ F x < b - 2 * η)
    {X_cancel X_cancel_cut : SmoothVectorField 5 M}
    (hXcut_eq : ∀ x ∈ W₀, X_cancel_cut.toFun x = X_cancel.toFun x)
    (hXcancel_pos : ∀ x ∈ W₀, x ∉ K_box → 0 < X_cancel.lieDeriv F x)
    {Φ_cancel : ℝ → M → M}
    (hΦc0 : ∀ x, Φ_cancel 0 x = x)
    (hΦc_sm : Continuous (Function.uncurry Φ_cancel))
    (hΦc_curve : ∀ x, X_cancel_cut.IsIntegralCurve (fun t => Φ_cancel t x) Set.univ)
    (hKmod_transit : ∀ x ∈ K_mod, ∃ t_a t_b : ℝ, t_a < 0 ∧ 0 < t_b ∧
      F (Φ_cancel t_a x) < a ∧ b < F (Φ_cancel t_b x) ∧
      ∀ s ∈ Set.Icc t_a t_b, Φ_cancel s x ∈ W₀) :
    ∃ (F_new : M → ℝ) (K_sat : Set M),
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      IsCompact K_sat ∧
      K_sat ⊆ W₀ ∧
      K_sat ⊆ {x : M | a + η / 2 ≤ F x ∧ F x ≤ b - η / 2} ∧
      (∀ x ∉ K_sat, F_new x = F x) ∧
      (∀ x ∈ W₀, 0 < X_cancel.lieDeriv F_new x) := by
  classical
  -- Step 1: Smooth bump `χ_box = 1` on open `W_box ⊇ K_box`, `0` outside compact `K_χ ⊆ interior K_mod`.
  obtain ⟨χ_box, W_box, K_χ, hWbox_open, hKbox_Wbox, _, _, hKχ_sub, hχ_sm, hχ_Icc, hχ_one, hχ_van⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hKbox_cpt isOpen_interior hKbox_int
  let denom : M → ℝ := fun x => χ_box x + (1 - χ_box x) * X_cancel.lieDeriv F x
  have hlie_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (X_cancel.lieDeriv F) :=
    X_cancel.contMDiff_lieDeriv hF
  have hdenom_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ denom :=
    hχ_sm.add ((contMDiff_const.sub hχ_sm).mul hlie_sm)
  have hdenom_pos : ∀ x ∈ W₀, 0 < denom x := by
    intro x hxW
    by_cases hxB : x ∈ K_box
    · dsimp [denom]; rw [hχ_one x (hKbox_Wbox hxB)]; norm_num
    · have hpos := hXcancel_pos x hxW hxB
      have hI := hχ_Icc x
      dsimp [denom]
      by_cases hχ0 : χ_box x = 0
      · rw [hχ0]; linarith
      · have hχp : 0 < χ_box x := lt_of_le_of_ne hI.1 (Ne.symm hχ0)
        have h2 : 0 ≤ (1 - χ_box x) * X_cancel.lieDeriv F x := mul_nonneg (by linarith [hI.2]) hpos.le
        linarith
  have hdenom_out : ∀ x ∉ K_mod, denom x = X_cancel.lieDeriv F x := by
    intro x hx
    have hxχ : x ∉ K_χ := fun h => hx (interior_subset (hKχ_sub h))
    dsimp [denom]; rw [hχ_van x hxχ]; ring
  -- Step 2: Compact envelope `K_trajs ⊆ W₀` containing `K_mod` and a finite subcover of transit orbits!
  have hloc_traj : ∀ x ∈ K_mod, ∃ (V C : Set M) (t_a t_b : ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ C ∧ IsCompact C ∧ t_a < 0 ∧ 0 < t_b ∧
      (∀ z ∈ C, F (Φ_cancel t_a z) < a ∧ b < F (Φ_cancel t_b z) ∧
        ∀ s ∈ Set.Icc t_a t_b, Φ_cancel s z ∈ W₀) := by
    intro x hx
    obtain ⟨t_a, t_b, hta, htb, hFa, hFb, hW⟩ := hKmod_transit x hx
    have hO_prod : IsOpen ((Function.uncurry Φ_cancel) ⁻¹' W₀) := hW₀_open.preimage hΦc_sm
    have hIcc_in : Set.Icc t_a t_b ×ˢ ({x} : Set M) ⊆ (Function.uncurry Φ_cancel) ⁻¹' W₀ := by
      rintro ⟨s, z⟩ ⟨hs, hz⟩; rw [Set.mem_singleton_iff] at hz; subst hz; exact hW s hs
    obtain ⟨U_t, U₁, _, hU₁_open, hI_Ut, hx_U₁, hU₁_sub⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hO_prod hIcc_in
    have hxU : x ∈ U₁ := hx_U₁ rfl
    have hOa : IsOpen {z : M | F (Φ_cancel t_a z) < a} :=
      isOpen_Iio.preimage (hF.continuous.comp (hΦc_sm.comp (continuous_const.prodMk continuous_id)))
    have hOb : IsOpen {z : M | b < F (Φ_cancel t_b z)} :=
      isOpen_Ioi.preimage (hF.continuous.comp (hΦc_sm.comp (continuous_const.prodMk continuous_id)))
    let U₂ : Set M := U₁ ∩ {z | F (Φ_cancel t_a z) < a} ∩ {z | b < F (Φ_cancel t_b z)}
    have hU₂_open : IsOpen U₂ := (hU₁_open.inter hOa).inter hOb
    have hx_U₂ : x ∈ U₂ := ⟨⟨hxU, hFa⟩, hFb⟩
    let e := chartAt Euc5 x
    have hx_src : x ∈ e.source := mem_chart_source Euc5 x
    have hO_e : IsOpen (e.target ∩ e.symm ⁻¹' U₂) := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU₂_open
    have hex_in : e x ∈ e.target ∩ e.symm ⁻¹' U₂ := ⟨e.map_source hx_src, by change e.symm (e x) ∈ U₂; rw [e.left_inv hx_src]; exact hx_U₂⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hO_e (e x) hex_in
    let V : Set M := e.symm '' Metric.ball (e x) (r / 2)
    let C : Set M := e.symm '' Metric.closedBall (e x) (r / 2)
    have hcb_tgt : Metric.closedBall (e x) (r / 2) ⊆ e.target := fun y hy => (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).1
    have hV_open : IsOpen V := by
      have hEq : V = e.source ∩ e ⁻¹' Metric.ball (e x) (r / 2) := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩
          have hyt := hcb_tgt (Metric.ball_subset_closedBall hy)
          exact ⟨e.map_target hyt, by change e (e.symm y) ∈ Metric.ball (e x) (r / 2); rwa [e.right_inv hyt]⟩
        · rintro ⟨hz, hze⟩; exact ⟨e z, hze, e.left_inv hz⟩
      rw [hEq]; exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hC_cpt : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hcb_tgt)
    have hC_U₂ : C ⊆ U₂ := by rintro _ ⟨y, hy, rfl⟩; exact (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).2
    refine ⟨V, C, t_a, t_b, hV_open, ⟨e x, Metric.mem_ball_self (half_pos hr_pos), e.left_inv hx_src⟩,
      Set.image_mono Metric.ball_subset_closedBall, hC_cpt, hta, htb, fun z hz => ?_⟩
    have hz₂ := hC_U₂ hz
    exact ⟨hz₂.1.2, hz₂.2, fun s hs => hU₁_sub (show (s, z) ∈ U_t ×ˢ U₁ from ⟨hI_Ut hs, hz₂.1.1⟩)⟩
  choose V_x C_x ta_x tb_x hV_open hx_V hV_C hC_cpt hta_neg htb_pos hC_prop using
    fun x : K_mod => hloc_traj x.1 x.2
  obtain ⟨S_fin, hS_cov⟩ := hKmod_cpt.elim_finite_subcover (fun x : K_mod => V_x x) hV_open
    fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hx_V ⟨z, hz⟩⟩
  let K_trajs : Set M := K_mod ∪ ⋃ x ∈ S_fin, Function.uncurry Φ_cancel '' (Set.Icc (ta_x x) (tb_x x) ×ˢ C_x x)
  have hKtrajs_cpt : IsCompact K_trajs := by
    refine hKmod_cpt.union (S_fin.isCompact_biUnion fun x _ => ?_)
    exact (isCompact_Icc.prod (hC_cpt x)).image hΦc_sm
  have hKtrajs_W₀ : K_trajs ⊆ W₀ := by
    rintro z (hz | hz)
    · exact hKmod_W₀ hz
    · rcases Set.mem_iUnion₂.mp hz with ⟨x, _, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩⟩
      exact (hC_prop x w hw).2.2 s hs
  -- Step 3: Smooth cutoff `φ_env = 1` on open `U_env ⊇ K_trajs`, `0` outside compact `K_env ⊆ W₀`!
  obtain ⟨φ_env, U_env, K_env, hUenv_open, hKtrajs_Uenv, _, hKenv_cpt, hKenv_W₀, hφenv_sm, _, hφenv_one, hφenv_van⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hKtrajs_cpt hW₀_open hKtrajs_W₀
  let α₁ : M → ℝ := fun x => if x ∈ W₀ then φ_env x / denom x else 0
  have hα₁_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ α₁ := by
    intro x
    by_cases hxW : x ∈ W₀
    · have hcd : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z => φ_env z / denom z) x :=
        ((contDiffAt_fst.div contDiffAt_snd (hdenom_pos x hxW).ne').contMDiffAt).comp x
          (hφenv_sm.contMDiffAt.prodMk hdenom_sm.contMDiffAt)
      exact hcd.congr_of_eventuallyEq (Filter.eventually_of_mem (hW₀_open.mem_nhds hxW) fun z hz => by simp [α₁, hz])
    · have hxK : x ∉ K_env := fun h => hxW (hKenv_W₀ h)
      exact contMDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKenv_cpt.isClosed.isOpen_compl.mem_nhds hxK) fun z hz => by
          dsimp [α₁]; split_ifs with h
          · rw [hφenv_van z hz, zero_div]
          · rfl)
  let X₁ : SmoothVectorField 5 M := X_cancel.smul α₁ hα₁_sm
  have hX₁_van : ∀ x ∉ K_env, X₁.toFun x = 0 := fun x hx => by
    change α₁ x • X_cancel.toFun x = 0
    have h0 : α₁ x = 0 := by
      dsimp [α₁]
      split_ifs with h
      · rw [hφenv_van x hx, zero_div]
      · rfl
    rw [h0, zero_smul]
  obtain ⟨Φ₁, hΦ₁0, hΦ₁_add, _, hΦ₁_sm, hΦ₁_curve, _⟩ :=
    SmoothVectorField.exists_global_smooth_flow_compact_support X₁ hKenv_cpt hX₁_van
  have hX₁_on_Uenv : ∀ x ∈ U_env, X₁.toFun x = (denom x)⁻¹ • X_cancel.toFun x := fun x hx => by
    have hxW : x ∈ W₀ := hKenv_W₀ (by
      by_contra hnot; have h1 := hφenv_one x hx; have h0 := hφenv_van x hnot; linarith)
    change α₁ x • X_cancel.toFun x = _
    dsimp [α₁]; simp only [hxW, ↓reduceIte, hφenv_one x hx, one_div]
  have hX₁_norm : ∀ x ∈ U_env, x ∉ K_mod → X₁.lieDeriv F x = 1 := fun x hxU hxnot => by
    have hxW : x ∈ W₀ := hKenv_W₀ (by
      by_contra hnot; have h1 := hφenv_one x hxU; have h0 := hφenv_van x hnot; linarith)
    have hxB : x ∉ K_box := fun hb => hxnot (interior_subset (hKbox_int hb))
    dsimp only [X₁]; rw [SmoothVectorField.lieDeriv_smul]
    dsimp [α₁]; simp only [hxW, ↓reduceIte, hφenv_one x hxU, hdenom_out x hxnot]
    exact div_mul_cancel₀ 1 (hXcancel_pos x hxW hxB).ne'
  have hΦ₁_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun s => g (Φ₁ s x)) (X₁.lieDeriv g (Φ₁ t x)) t := fun g hg t x => by
    let e := chartAt Euc5 (Φ₁ t x)
    have he_ma := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (Φ₁ t x)
    have hsrc : Φ₁ t x ∈ e.source := mem_chart_source Euc5 (Φ₁ t x)
    have hd_c := (hΦ₁_curve x).2 t trivial e he_ma hsrc
    have hg_cd : ContDiffAt ℝ ∞ (g ∘ e.symm) (e (Φ₁ t x)) :=
      (hg.contMDiffAt.comp _ ((contMDiffOn_symm_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_target.mem_nhds (e.map_source hsrc)))).contDiffAt
    have hd_comp := (hg_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd_c
    have hev : (fun s => (g ∘ e.symm) (e (Φ₁ s x))) =ᶠ[𝓝 t] fun s => g (Φ₁ s x) :=
      Filter.eventually_of_mem ((e.open_source.preimage (hΦ₁_sm.continuous.comp (continuous_id.prodMk continuous_const))).mem_nhds hsrc)
        fun s hs => congrArg g (e.left_inv hs)
    have hd' := hd_comp.congr_of_eventuallyEq hev.symm
    have hlie : fderiv ℝ (g ∘ e.symm) (e (Φ₁ t x)) (chartVec e X₁.toFun (e (Φ₁ t x))) = X₁.lieDeriv g (Φ₁ t x) :=
      (lieDeriv_chart_src X₁ hg he_ma hsrc).symm
    exact hd'.congr_deriv hlie
  -- Step 4: Self-contained open transit region `W_reg ⊆ U_env`!
  let W_reg : Set M := {x ∈ U_env | ∃ t_a t_b : ℝ, t_a < 0 ∧ 0 < t_b ∧
    F (Φ₁ t_a x) < a ∧ b < F (Φ₁ t_b x) ∧ ∀ s ∈ Set.Icc t_a t_b, Φ₁ s x ∈ U_env}
  have hWreg_open : IsOpen W_reg := by
    rw [isOpen_iff_mem_nhds]; rintro x ⟨hxU, t_a, t_b, hta, htb, hFa, hFb, hstay⟩
    have hO_prod : IsOpen ((Function.uncurry Φ₁) ⁻¹' U_env) := hUenv_open.preimage hΦ₁_sm.continuous
    obtain ⟨U_t, U₁, _, hU₁_open, hI_Ut, hx₁, hU₁_sub⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO_prod
      (by rintro ⟨s, z⟩ ⟨hs, hz⟩; rw [Set.mem_singleton_iff] at hz; subst hz; exact hstay s hs)
    have hOa : IsOpen {z : M | F (Φ₁ t_a z) < a} :=
      isOpen_Iio.preimage (hF.continuous.comp (hΦ₁_sm.continuous.comp (continuous_const.prodMk continuous_id)))
    have hOb : IsOpen {z : M | b < F (Φ₁ t_b z)} :=
      isOpen_Ioi.preimage (hF.continuous.comp (hΦ₁_sm.continuous.comp (continuous_const.prodMk continuous_id)))
    exact Filter.mem_of_superset (((hUenv_open.inter hU₁_open).inter (hOa.inter hOb)).mem_nhds ⟨⟨hxU, hx₁ rfl⟩, hFa, hFb⟩)
      fun z ⟨⟨hzU, hz₁⟩, hza, hzb⟩ => ⟨hzU, t_a, t_b, hta, htb, hza, hzb, fun s hs => hU₁_sub (show (s, z) ∈ U_t ×ˢ U₁ from ⟨hI_Ut hs, hz₁⟩)⟩
  have hWreg_Uenv : W_reg ⊆ U_env := fun _ hx => hx.1
  have hUenv_W₀ : U_env ⊆ W₀ := fun x hx => hKenv_W₀ (by
    by_contra hnot; have h1 := hφenv_one x hx; have h0 := hφenv_van x hnot; linarith)
  have hKmod_Wreg : K_mod ⊆ W_reg := by
    intro x hx
    have hxU : x ∈ U_env := hKtrajs_Uenv (Or.inl hx)
    obtain ⟨x₀, hx₀S, hxV⟩ := Set.mem_iUnion₂.mp (hS_cov hx)
    have hxC : x ∈ C_x x₀ := hV_C x₀ hxV
    have hstay_c : ∀ s ∈ Set.Icc (ta_x x₀) (tb_x x₀), Φ_cancel s x ∈ U_env := fun s hs =>
      hKtrajs_Uenv (Or.inr (Set.mem_iUnion₂.mpr ⟨x₀, hx₀S, ⟨⟨s, x⟩, ⟨hs, hxC⟩, rfl⟩⟩))
    obtain ⟨τ_a, τ_b, h, _, _, hτa, hτb, _, hha, _, hhb, hhI, hΦeq⟩ :=
      exists_reparam_integral_curve_pos_scale hUenv_open (fun z hz => hXcut_eq z (hUenv_W₀ hz)) (fun _ _ => rfl)
        (fun z hz => (hdenom_sm.continuous.continuousAt.inv₀ (hdenom_pos z (hUenv_W₀ hz)).ne').continuousWithinAt)
        (fun z hz => inv_pos.mpr (hdenom_pos z (hUenv_W₀ hz)))
        hX₁_on_Uenv hΦc0 hΦc_sm hΦc_curve hΦ₁0 hΦ₁_add hΦ₁_sm.continuous hΦ₁_curve
        (hta_neg x₀).le (htb_pos x₀).le hstay_c
    refine ⟨hxU, τ_a, τ_b, hτa (hta_neg x₀), hτb (htb_pos x₀), ?_, ?_, fun s hs => ?_⟩
    · rw [hΦeq τ_a ⟨le_rfl, (hτa (hta_neg x₀)).le.trans (hτb (htb_pos x₀)).le⟩, hha]; exact (hC_prop x₀ x hxC).1
    · rw [hΦeq τ_b ⟨(hτa (hta_neg x₀)).le.trans (hτb (htb_pos x₀)).le, le_rfl⟩, hhb]; exact (hC_prop x₀ x hxC).2.1
    · rw [hΦeq s hs]; exact hstay_c (h s) (hhI s hs)
  -- Helper: EVERY `x ∈ W_reg` with `a < F x < b` has an exact `[t_a', t_b']` transit in `W_reg ∩ {a ≤ F ≤ b}`!
  have hWreg_exact_transit : ∀ x ∈ W_reg, a < F x → F x < b →
      ∃ t_a' t_b' : ℝ, t_a' < 0 ∧ 0 < t_b' ∧ F (Φ₁ t_a' x) = a ∧ F (Φ₁ t_b' x) = b ∧
        ∀ s ∈ Set.Icc t_a' t_b', Φ₁ s x ∈ W_reg ∧ a ≤ F (Φ₁ s x) ∧ F (Φ₁ s x) ≤ b := by
    rintro x ⟨_, t_a, t_b, hta, htb, hFa, hFb, hstay⟩ hFgt hFlt
    let g : ℝ → ℝ := fun s => F (Φ₁ s x)
    have hg_cont : Continuous g := hF.continuous.comp (hΦ₁_sm.continuous.comp (continuous_id.prodMk continuous_const))
    have hg_d : ∀ s, HasDerivAt g (X₁.lieDeriv F (Φ₁ s x)) s := fun s => hΦ₁_deriv F hF s x
    have hg0 : g 0 = F x := by dsimp [g]; rw [hΦ₁0]
    let S_a : Set ℝ := Set.Icc t_a 0 ∩ g ⁻¹' Set.Iic a
    have hSa_ne : S_a.Nonempty := ⟨t_a, ⟨le_rfl, hta.le⟩, hFa.le⟩
    have hSa_bdd : BddAbove S_a := ⟨0, fun s hs => hs.1.2⟩
    have hSa_cl : IsClosed S_a := isClosed_Icc.inter (isClosed_Iic.preimage hg_cont)
    let t_a' : ℝ := sSup S_a
    have hta'_mem : t_a' ∈ S_a := hSa_cl.csSup_mem hSa_ne hSa_bdd
    have hta'_gt : t_a < t_a' := lt_of_le_of_ne (le_csSup hSa_bdd ⟨⟨le_rfl, hta.le⟩, hFa.le⟩) fun hEq => by
      have : ∀ᶠ s in 𝓝 t_a, g s < a := hg_cont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hFa)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp this
      let s' : ℝ := min 0 (t_a + δ / 2)
      have hs'_gt : t_a < s' := lt_min hta (by linarith)
      have hs'_in : s' ∈ S_a := ⟨⟨hs'_gt.le, min_le_left _ _⟩,
        (hδ_sub (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs'_gt.le)]; have : s' ≤ t_a + δ / 2 := min_le_right _ _; linarith)).le⟩
      exact not_lt_of_ge (hEq ▸ le_csSup hSa_bdd hs'_in) hs'_gt
    have hta'_lt : t_a' < 0 := lt_of_le_of_ne hta'_mem.1.2 fun hEq => by
      have h0 : g t_a' ≤ a := hta'_mem.2; rw [hEq, hg0] at h0; linarith
    have hta'_eq : g t_a' = a := le_antisymm hta'_mem.2 (by
      by_contra hlt; push Not at hlt
      have hev : ∀ᶠ s in 𝓝 t_a', g s < a := hg_cont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
      let s' : ℝ := min 0 (t_a' + δ / 2)
      have hs'_gt : t_a' < s' := lt_min hta'_lt (by linarith)
      have hs'_in : s' ∈ S_a := ⟨⟨hta'_mem.1.1.trans hs'_gt.le, min_le_left _ _⟩,
        (hδ_sub (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs'_gt.le)]; have : s' ≤ t_a' + δ / 2 := min_le_right _ _; linarith)).le⟩
      exact not_lt_of_ge (le_csSup hSa_bdd hs'_in) hs'_gt)
    let S_b : Set ℝ := Set.Icc 0 t_b ∩ g ⁻¹' Set.Ici b
    have hSb_ne : S_b.Nonempty := ⟨t_b, ⟨htb.le, le_rfl⟩, hFb.le⟩
    have hSb_bdd : BddBelow S_b := ⟨0, fun s hs => hs.1.1⟩
    have hSb_cl : IsClosed S_b := isClosed_Icc.inter (isClosed_Ici.preimage hg_cont)
    let t_b' : ℝ := sInf S_b
    have htb'_mem : t_b' ∈ S_b := hSb_cl.csInf_mem hSb_ne hSb_bdd
    have htb'_lt : t_b' < t_b := lt_of_le_of_ne (csInf_le hSb_bdd ⟨⟨htb.le, le_rfl⟩, hFb.le⟩) fun hEq => by
      have hev : ∀ᶠ s in 𝓝 t_b, b < g s := hg_cont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hFb)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
      let s' : ℝ := max 0 (t_b - δ / 2)
      have hs'_lt : s' < t_b := max_lt htb (by linarith)
      have hs'_in : s' ∈ S_b := ⟨⟨le_max_left _ _, hs'_lt.le⟩,
        (hδ_sub (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs'_lt.le)]; have : t_b - δ / 2 ≤ s' := le_max_right _ _; linarith)).le⟩
      exact not_lt_of_ge (hEq ▸ csInf_le hSb_bdd hs'_in) hs'_lt
    have htb'_gt : 0 < t_b' := lt_of_le_of_ne htb'_mem.1.1 fun hEq => by
      have h0 : b ≤ g t_b' := htb'_mem.2; rw [← hEq, hg0] at h0; linarith
    have htb'_eq : g t_b' = b := le_antisymm (by
      by_contra hgt; push Not at hgt
      have hev : ∀ᶠ s in 𝓝 t_b', b < g s := hg_cont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
      let s' : ℝ := max 0 (t_b' - δ / 2)
      have hs'_lt : s' < t_b' := max_lt htb'_gt (by linarith)
      have hs'_in : s' ∈ S_b := ⟨⟨le_max_left _ _, hs'_lt.le.trans htb'_mem.1.2⟩,
        (hδ_sub (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs'_lt.le)]; have : t_b' - δ / 2 ≤ s' := le_max_right _ _; linarith)).le⟩
      exact not_lt_of_ge (csInf_le hSb_bdd hs'_in) hs'_lt) htb'_mem.2
    -- Prove `a ≤ g s ≤ b` on ALL of `[t_a', t_b']` via interior-extremum check (`X₁.lieDeriv F = 1` outside `K_mod`)!
    have hge_a : ∀ s ∈ Set.Icc t_a' t_b', a ≤ g s := by
      intro s hs
      by_cases hle0 : s ≤ 0
      · rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · exact hta'_eq.ge
        · by_contra hlt; push Not at hlt
          exact not_lt_of_ge (le_csSup hSa_bdd ⟨⟨hta'_gt.le.trans hgt.le, hle0⟩, hlt.le⟩) hgt
      · obtain ⟨s_min, hsmin_I, hsmin_le⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, htb'_gt.le⟩⟩ hg_cont.continuousOn
        have hmin_ge : a ≤ g s_min := by
          by_contra hlt; push Not at hlt
          have hs_ne0 : s_min ≠ 0 := fun h0 => by rw [h0, hg0] at hlt; linarith
          have hs_neb : s_min ≠ t_b' := fun hb => by rw [hb, htb'_eq] at hlt; linarith
          have hs_Ioo : s_min ∈ Set.Ioo 0 t_b' := ⟨lt_of_le_of_ne hsmin_I.1 (Ne.symm hs_ne0), lt_of_le_of_ne hsmin_I.2 hs_neb⟩
          have hd0 : X₁.lieDeriv F (Φ₁ s_min x) = 0 :=
            (hsmin_le.isLocalMin (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)).hasDerivAt_eq_zero (hg_d s_min)
          have hnotK : Φ₁ s_min x ∉ K_mod := fun hk => by have := (hKmod_ht _ hk).1; linarith
          have hd1 := hX₁_norm (Φ₁ s_min x) (hstay s_min ⟨hta.le.trans hsmin_I.1, hsmin_I.2.trans htb'_lt.le⟩) hnotK
          linarith
        exact hmin_ge.trans (hsmin_le ⟨(not_le.mp hle0).le, hs.2⟩)
    have hle_b : ∀ s ∈ Set.Icc t_a' t_b', g s ≤ b := by
      intro s hs
      by_cases hge0 : 0 ≤ s
      · rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact htb'_eq.le
        · by_contra hgt; push Not at hgt
          exact not_lt_of_ge (csInf_le hSb_bdd ⟨⟨hge0, hlt.le.trans htb'_lt.le⟩, hgt.le⟩) hlt
      · obtain ⟨s_max, hsmax_I, hsmax_ge⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨hta'_lt.le, le_rfl⟩⟩ hg_cont.continuousOn
        have hmax_le : g s_max ≤ b := by
          by_contra hgt; push Not at hgt
          have hs_ne0 : s_max ≠ 0 := fun h0 => by rw [h0, hg0] at hgt; linarith
          have hs_nea : s_max ≠ t_a' := fun ha => by rw [ha, hta'_eq] at hgt; linarith
          have hs_Ioo : s_max ∈ Set.Ioo t_a' 0 := ⟨lt_of_le_of_ne hsmax_I.1 (Ne.symm hs_nea), lt_of_le_of_ne hsmax_I.2 hs_ne0⟩
          have hd0 : X₁.lieDeriv F (Φ₁ s_max x) = 0 :=
            (hsmax_ge.isLocalMax (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)).hasDerivAt_eq_zero (hg_d s_max)
          have hnotK : Φ₁ s_max x ∉ K_mod := fun hk => by have := (hKmod_ht _ hk).2; linarith
          have hd1 := hX₁_norm (Φ₁ s_max x) (hstay s_max ⟨hta'_gt.le.trans hsmax_I.1, hsmax_I.2.trans htb.le⟩) hnotK
          linarith
        exact (hsmax_ge ⟨hs.1, (not_le.mp hge0).le⟩).trans hmax_le
    refine ⟨t_a', t_b', hta'_lt, htb'_gt, hta'_eq, htb'_eq, fun s hs => ⟨?_, hge_a s hs, hle_b s hs⟩⟩
    exact ⟨hstay s ⟨hta'_gt.le.trans hs.1, hs.2.trans htb'_lt.le⟩,
      t_a - s, t_b - s, by linarith only [hta'_gt, hs.1], by linarith only [htb'_lt, hs.2],
      by rwa [hΦ₁_add, sub_add_cancel], by rwa [hΦ₁_add, sub_add_cancel],
      fun u hu => by rw [hΦ₁_add]; exact hstay (u + s) ⟨by linarith only [hu.1], by linarith only [hu.2]⟩⟩
  -- Step 5: Invoke `CancelModel5D.exists_zeroFree_height_of_transiting_vf_5d`!
  obtain ⟨F_new, K_sat, hFnew_sm, hKsat_cpt, hKsat_Wreg, hKsat_ht, hFnew_out, hFnew_pos⟩ :=
    exists_zeroFree_height_of_transiting_vf_5d hF hη hba hWreg_open hKmod_cpt hKmod_Wreg hKmod_ht
      hΦ₁0 hΦ₁_add hΦ₁_sm hΦ₁_deriv (fun x hx => hX₁_norm x (hWreg_Uenv hx))
      (fun x hx => hWreg_exact_transit x (hKmod_Wreg hx) (by linarith [(hKmod_ht x hx).1, hη]) (by linarith [(hKmod_ht x hx).2, hη]))
  refine ⟨F_new, K_sat, hFnew_sm, hKsat_cpt, hKsat_Wreg.trans (hWreg_Uenv.trans hUenv_W₀), hKsat_ht, hFnew_out, fun x hxW => ?_⟩
  by_cases hx_tr : x ∈ K_sat ∨ x ∈ K_mod
  · have hx_Wreg : x ∈ W_reg := hx_tr.elim (fun h => hKsat_Wreg h) (fun h => hKmod_Wreg h)
    have hF_bd : a < F x ∧ F x < b := hx_tr.elim
      (fun h => ⟨by linarith [(hKsat_ht h).1, hη], by linarith [(hKsat_ht h).2, hη]⟩)
      (fun h => ⟨by linarith [(hKmod_ht x h).1, hη], by linarith [(hKmod_ht x h).2, hη]⟩)
    obtain ⟨t_a', t_b', hta', htb', hFa', hFb', hstay'⟩ := hWreg_exact_transit x hx_Wreg hF_bd.1 hF_bd.2
    have hpos1 : 0 < X₁.lieDeriv F_new x :=
      (hFnew_pos x ⟨t_a', t_b', hta'.le, htb'.le, hFa', hFb', hstay'⟩).1
    have hEq1 : X₁.lieDeriv F_new x = (denom x)⁻¹ * X_cancel.lieDeriv F_new x := by
      dsimp only [X₁]; rw [SmoothVectorField.lieDeriv_smul]
      dsimp [α₁]; simp only [hxW, ↓reduceIte, hφenv_one x (hWreg_Uenv hx_Wreg), one_div]
    rw [hEq1] at hpos1
    exact pos_of_mul_pos_right hpos1 (inv_nonneg.mpr (hdenom_pos x hxW).le)
  · push Not at hx_tr
    have hlie_eq : X_cancel.lieDeriv F_new x = X_cancel.lieDeriv F x := by
      let e := chartAt Euc5 x
      have he_ma := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x
      have hsrc := mem_chart_source Euc5 x
      rw [lieDeriv_chart_src X_cancel hFnew_sm he_ma hsrc, lieDeriv_chart_src X_cancel hF he_ma hsrc]
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' (K_satᶜ)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hKsat_cpt.isClosed.isOpen_compl
      have hev : (F_new ∘ e.symm) =ᶠ[𝓝 (e x)] (F ∘ e.symm) :=
        Filter.eventually_of_mem (hO.mem_nhds ⟨e.map_source hsrc, by change e.symm (e x) ∉ K_sat; rw [e.left_inv hsrc]; exact hx_tr.1⟩)
          fun y hy => hFnew_out (e.symm y) hy.2
      rw [hev.fderiv_eq]
    rw [hlie_eq]
    exact hXcancel_pos x hxW fun hb => hx_tr.2 (interior_subset (hKbox_int hb))

/-- Monotonicity of `F` along an integral curve staying in `W₀` where `0 ≤ X.lieDeriv F`, plus
flow equivalence `Φ_A = Φ_B` along any `[a, b]` staying in `W₀ \ K_diff` where `X_A = X_B`. -/
private lemma flow_mono_F_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut : SmoothVectorField 5 M} {W₀ : Set M}
    (hXcut_eq : ∀ x ∈ W₀, X_cut.toFun x = X.toFun x)
    (hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x)
    {Φ : ℝ → M → M}
    (hΦ_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {x : M} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (hstay : ∀ t ∈ Set.Icc t₁ t₂, Φ t x ∈ W₀) :
    F (Φ t₁ x) ≤ F (Φ t₂ x) := by
  have hderiv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt (fun s => F (Φ s x)) (X.lieDeriv F (Φ t x)) t := fun t ht => by
    let e := chartAt Euc5 (Φ t x)
    have he_ma := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (Φ t x)
    have hsrc : Φ t x ∈ e.source := mem_chart_source Euc5 (Φ t x)
    have hd_c := (hΦ_curve x).2 t trivial e he_ma hsrc
    have hg_cd : ContDiffAt ℝ ∞ (F ∘ e.symm) (e (Φ t x)) :=
      (hF.contMDiffAt.comp _ ((contMDiffOn_symm_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_target.mem_nhds (e.map_source hsrc)))).contDiffAt
    have hd_comp := (hg_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd_c
    have hev : (fun s => (F ∘ e.symm) (e (Φ s x))) =ᶠ[𝓝 t] fun s => F (Φ s x) :=
      Filter.eventually_of_mem ((e.open_source.preimage (continuousOn_univ.mp (hΦ_curve x).1)).mem_nhds hsrc)
        fun s hs => congrArg F (e.left_inv hs)
    have hd' := hd_comp.congr_of_eventuallyEq hev.symm
    have hcv : chartVec e X_cut.toFun (e (Φ t x)) = chartVec e X.toFun (e (Φ t x)) := by
      dsimp only [chartVec]; rw [e.left_inv hsrc, hXcut_eq _ (hstay t ht)]
    exact hd'.congr_deriv (by rw [hcv, ← lieDeriv_chart_src X hF he_ma hsrc])
  have hmono : MonotoneOn (fun s => F (Φ s x)) (Set.Icc t₁ t₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hderiv t (interior_subset ht)).deriv]; exact hX_nn _ (hstay t (interior_subset ht)))
  exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- Flow equality along `[a, b]` when `Φ_A t x ∈ W₀ \ K` for all `t ∈ (a, b)` and `X_B = X_A` on `W₀ \ K`. -/
private lemma flow_eq_of_avoid_Ioo_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X_A X_B : SmoothVectorField 5 M} {W₀ K : Set M}
    (hEq_vf : ∀ x ∈ W₀, x ∉ K → X_B.toFun x = X_A.toFun x)
    {Φ_A Φ_B : ℝ → M → M}
    (hΦB0 : ∀ x, Φ_B 0 x = x) (hΦB_add : ∀ s t x, Φ_B s (Φ_B t x) = Φ_B (s + t) x)
    (hΦA_sm : Continuous (Function.uncurry Φ_A)) (hΦB_sm : Continuous (Function.uncurry Φ_B))
    (hΦA_curve : ∀ x, X_A.IsIntegralCurve (fun t => Φ_A t x) Set.univ)
    (hΦB_curve : ∀ x, X_B.IsIntegralCurve (fun t => Φ_B t x) Set.univ)
    {x : M} {a b : ℝ} (hab : a ≤ b) (h0a : a ≤ 0) (h0b : 0 ≤ b)
    (hΦA0 : Φ_A 0 x = x)
    (havoid : ∀ t ∈ Set.Ioo a b, Φ_A t x ∈ W₀ ∧ Φ_A t x ∉ K) :
    ∀ t ∈ Set.Icc a b, Φ_B t x = Φ_A t x := by
  have hc_cont : Continuous (fun t => Φ_A t x) := hΦA_sm.comp (continuous_id.prodMk continuous_const)
  have hc_ic : X_B.IsIntegralCurve (fun t => Φ_A t x) (Set.Ioo a b) := by
    refine ⟨hc_cont.continuousOn, fun t ht e he hsrc => ?_⟩
    have hd := (hΦA_curve x).2 t trivial e he hsrc
    have hcv : chartVec e X_B.toFun (e (Φ_A t x)) = chartVec e X_A.toFun (e (Φ_A t x)) := by
      dsimp only [chartVec]; rw [e.left_inv hsrc, hEq_vf _ (havoid t ht).1 (havoid t ht).2]
    rwa [← hcv] at hd
  rcases eq_or_lt_of_le hab with rfl | hlt
  · intro t ht; have : t = 0 := le_antisymm (ht.2.trans (le_antisymm h0a h0b).le) ((le_antisymm h0a h0b).ge.trans ht.1)
    subst this; rw [hΦB0, hΦA0]
  · have hflow := flow_eq_of_isIntegralCurve_Icc hΦB0 hΦB_add hΦB_sm hΦB_curve hlt
      hc_cont.continuousOn hc_ic (t_start := 0) (x := Φ_A a x) (by rw [hΦB0])
    have h0eq : Φ_B (-a) (Φ_A a x) = x := by
      have := hflow 0 ⟨h0a, h0b⟩; rwa [zero_add, zero_sub, hΦA0] at this
    have hBa : Φ_B a x = Φ_A a x := by
      calc Φ_B a x = Φ_B a (Φ_B (-a) (Φ_A a x)) := by rw [h0eq]
        _ = Φ_A a x := by rw [hΦB_add, add_neg_cancel, hΦB0]
    intro t ht
    calc Φ_B t x = Φ_B ((t - a) + a) x := by congr 1; ring
      _ = Φ_B (t - a) (Φ_B a x) := (hΦB_add _ _ _).symm
      _ = Φ_B (t - a) (Φ_A a x) := by rw [hBa]
      _ = Φ_A t x := by have := hflow t ht; rwa [zero_add] at this

/-- **Forward Transit of `W^u_X(p) \ ({p} ∪ γ₀)` under `D.Φ_str` (`transit_forward_Wu_p_5d`)**:
Every point `z = φ_p.symm y` on the local unstable manifold of `p` away from `p` and the positive
connecting ray `γ₀` flows forward under `D.Φ_str` inside `W₀` to `{F > b}`! -/
private lemma transit_forward_Wu_p_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M} (hW₀_open : IsOpen W₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x) (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {a b r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2) (hFqb : F q + r_q ^ 2 < b)
    (hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x ∈ W₀, x ≠ p → x ≠ q → 0 < X.lieDeriv F x)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y)
    (hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad (k.1 + 1) 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    (B : FourBandBackData D)
    (hγ₀_str : D.Φ_str (-D.T_base) (D.φ_q'.symm (insertCoord k (0, s_q))) = φ_p.symm (insertCoord k (0, s_p)))
    (hSu_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      projU4 k (dropCoord k y) = 0 → ¬ (dropCoord k y = 0 ∧ 0 < y k) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_p.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_p.symm y)))
    (hU_uq_transit : ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * r_q / 8),
      ‖projV4 k (dropCoord k y)‖ = 3 * r_q / 4 →
      ‖projU4 k (dropCoord k y)‖ ≤ D.R_cap → |y k| ≤ s_q →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (D.φ_q'.symm y) ∈ W₀) ∧ b < F (Φ₀ T (D.φ_q'.symm y)))
    {y : Euc5} (hy_cb : y ∈ Metric.closedBall (0 : Euc5) (3 * r_p / 4))
    (hy_u : projU4 k (dropCoord k y) = 0) (hy_ne : y ≠ 0)
    (hy_notγ : ¬ (dropCoord k y = 0 ∧ 0 < y k)) :
    ∃ T_f > 0, (∀ t ∈ Set.Icc (0 : ℝ) T_f, D.Φ_str t (φ_p.symm y) ∈ W₀) ∧
      b < F (D.Φ_str T_f (φ_p.symm y)) := by
  classical
  have hXstr_nn : ∀ x ∈ W₀, 0 ≤ D.X_str.lieDeriv F x := fun x hxW => by
    rcases eq_or_lt_of_le (hX_nn x hxW) with h0 | hpos
    · rw [D.hXstr_zero x h0.symm]
    · exact (D.hXstr_pos x hpos).le
  have hφp_Xstr : ∀ z ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p D.X_str.toFun z = morseGrad2 k.1 z := by
    intro z hz
    have hnotK : φ_p.symm z ∉ D.K_str := fun hk =>
      Set.disjoint_left.mp hφpq_disj ⟨z, hz, rfl⟩
        (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) (D.hKstr_ball hk))
    have hEq : chartVec φ_p D.X_str.toFun z = chartVec φ_p X.toFun z := by
      dsimp only [chartVec]; rw [D.hXstr_out _ hnotK]
    rw [hEq, hφp_X z hz]
  -- Coordinatewise helper: `projU4 k (dropCoord k y) = 0` means `y i = 0` for all `i < k`.
  have hy_lt0 : ∀ i : Fin 5, i.1 < k.1 → y i = 0 := fun i hi => by
    have h1 := congrArg (fun w : Euc4 => w ⟨i.1, by omega⟩) hy_u
    have h2 : projU4 k (dropCoord k y) ⟨i.1, by omega⟩ = y i := by
      rw [projU4_apply]
      have hlt : (⟨i.1, by omega⟩ : Fin 4).1 < k.1 := hi
      simp only [hlt, ↓reduceIte]
      have hsucc : k.succAbove ⟨i.1, by omega⟩ = i := by
        rw [Fin.succAbove_of_castSucc_lt k ⟨i.1, by omega⟩ (by exact hi)]; ext; rfl
      change y (k.succAbove ⟨i.1, by omega⟩) = y i
      rw [hsucc]
    rw [h2] at h1; exact h1
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hnorm_le : ‖y‖ ≤ 3 * r_p / 4 := by rwa [Metric.mem_closedBall, dist_zero_right] at hy_cb
  let t_rad : ℝ := (1 / 2 : ℝ) * Real.log ((3 * r_p / 4) / ‖y‖)
  have htrad_nn : 0 ≤ t_rad := mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hnorm_pos).mpr hnorm_le))
  have hflow_p : ∀ a_lo : ℝ, a_lo ≤ 0 → ∀ t ∈ Set.Icc a_lo t_rad,
      D.Φ_str t (φ_p.symm y) = φ_p.symm (Real.exp (2 * t) • y) ∧ D.Φ_str t (φ_p.symm y) ∈ W₀ := by
    intro a_lo ha_lo
    have hvec_eq : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 then Real.exp (-2 * t) * y i else Real.exp (2 * t) * y i : Euc5) = Real.exp (2 * t) • y := fun t => by
      ext i; by_cases hi : i.1 < k.1
      · simp [hi, hy_lt0 i hi]
      · simp [hi]
    have hstay : ∀ t ∈ Set.Icc a_lo t_rad, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 then Real.exp (-2 * t) * y i else Real.exp (2 * t) * y i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_p := fun t ht => by
      rw [hvec_eq t, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (2 * t) ≤ (3 * r_p / 4) / ‖y‖ := by
        calc Real.exp (2 * t) ≤ Real.exp (2 * t_rad) := Real.exp_le_exp.mpr (by linarith only [ht.2])
          _ = (3 * r_p / 4) / ‖y‖ := by
              rw [show 2 * t_rad = Real.log ((3 * r_p / 4) / ‖y‖) by dsimp [t_rad]; ring,
                Real.exp_log (div_pos (by positivity) hnorm_pos)]
      calc Real.exp (2 * t) * ‖y‖ ≤ ((3 * r_p / 4) / ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right hexp hnorm_pos.le
        _ = 3 * r_p / 4 := div_mul_cancel₀ _ hnorm_pos.ne'
        _ ≤ r_p := by linarith only [hrp]
    have hf := flow_morseGrad2_chart_5d D.hXstrcut_eq D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
      hrp hφp_ma hcb_p hφp_W₀ hφp_Xstr ha_lo htrad_nn hstay
    intro t ht; have hft := hf t ht; rwa [hvec_eq t] at hft
  let y_S : Euc5 := Real.exp (2 * t_rad) • y
  have hexp_rad : Real.exp (2 * t_rad) = (3 * r_p / 4) / ‖y‖ := by
    rw [show 2 * t_rad = Real.log ((3 * r_p / 4) / ‖y‖) by dsimp [t_rad]; ring,
      Real.exp_log (div_pos (by positivity) hnorm_pos)]
  have hyS_sph : y_S ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4) := by
    rw [Metric.mem_sphere, dist_zero_right]; dsimp [y_S]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_rad, div_mul_cancel₀ _ hnorm_pos.ne']
  have hyS_u : projU4 k (dropCoord k y_S) = 0 := by
    dsimp [y_S]; rw [map_smul, map_smul, hy_u, smul_zero]
  have hyS_notγ : ¬ (dropCoord k y_S = 0 ∧ 0 < y_S k) := by
    rintro ⟨hd, hk⟩
    apply hy_notγ
    have hpos_e : 0 < Real.exp (2 * t_rad) := Real.exp_pos _
    refine ⟨?_, ?_⟩
    · dsimp [y_S] at hd; rw [map_smul] at hd
      exact (smul_eq_zero.mp hd).resolve_left hpos_e.ne'
    · exact pos_of_mul_pos_right (by simpa [y_S] using hk) hpos_e.le
  have hyS_F : F (φ_p.symm y_S) = F p + (3 * r_p / 4) ^ 2 := by
    have hcbS : y_S ∈ Metric.closedBall (0 : Euc5) r_p := by
      rw [Metric.mem_closedBall, dist_zero_right, show ‖y_S‖ = 3 * r_p / 4 by simpa [Metric.mem_sphere, dist_zero_right] using hyS_sph]
      linarith only [hrp]
    rw [hφp_F y_S hcbS]
    have hmq : morseQuad k.1 5 y_S = ‖y_S‖ ^ 2 := by
      rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < k.1
      · have hySi : y_S i = 0 := by simp [y_S, hy_lt0 i hi]
        simp [hi, hySi]
      · simp [hi, Real.norm_eq_abs, sq_abs]
    rw [hmq, show ‖y_S‖ = 3 * r_p / 4 by simpa [Metric.mem_sphere, dist_zero_right] using hyS_sph]
  obtain ⟨T_S, hTS_pos, hTS_W₀, hTS_Fb⟩ := hSu_p_transit y_S hyS_sph hyS_u hyS_notγ
  let z_S : M := φ_p.symm y_S
  have hzS_eq : D.Φ_str t_rad (φ_p.symm y) = z_S := (hflow_p 0 le_rfl t_rad ⟨htrad_nn, le_rfl⟩).1
  let Hit : Set ℝ := {t ∈ Set.Icc (0 : ℝ) T_S | Φ₀ t z_S ∈ D.K_str}
  by_cases hHit : Hit.Nonempty
  · -- Hits `D.K_str` at first time `t_hit`!
    have hHit_cl : IsClosed Hit :=
      isClosed_Icc.inter (D.hKstr_cpt.isClosed.preimage (hΦ₀_sm.continuous.comp (continuous_id.prodMk continuous_const)))
    have hHit_bdd : BddBelow Hit := ⟨0, fun t ht => ht.1.1⟩
    let t_hit : ℝ := sInf Hit
    have hthit_mem : t_hit ∈ Hit := hHit_cl.csInf_mem hHit hHit_bdd
    have hthit_pos : 0 < t_hit := lt_of_le_of_ne hthit_mem.1.1 fun h0 => by
      have hzS_K : z_S ∈ D.K_str := by have := hthit_mem.2; rwa [← h0, hΦ₀0] at this
      have hzS_p : z_S ∈ φ_p.symm '' Metric.closedBall (0 : Euc5) r_p :=
        ⟨y_S, by rw [Metric.mem_closedBall, dist_zero_right, show ‖y_S‖ = 3 * r_p / 4 by simpa [Metric.mem_sphere, dist_zero_right] using hyS_sph]; linarith only [hrp], rfl⟩
      exact Set.disjoint_left.mp hφpq_disj hzS_p
        (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) (D.hKstr_ball hzS_K))
    have hseg_eq : ∀ t ∈ Set.Icc (0 : ℝ) t_hit, D.Φ_str t z_S = Φ₀ t z_S :=
      flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        hthit_pos.le le_rfl hthit_pos.le (hΦ₀0 z_S) fun t ht =>
        ⟨hTS_W₀ t ⟨ht.1.le, ht.2.le.trans hthit_mem.1.2⟩,
          fun hk => not_lt_of_ge (csInf_le hHit_bdd ⟨⟨ht.1.le, ht.2.le.trans hthit_mem.1.2⟩, hk⟩) ht.2⟩
    let x_hit : M := D.Φ_str t_hit z_S
    have hxhit_K : x_hit ∈ D.K_str := by dsimp [x_hit]; rw [hseg_eq t_hit ⟨hthit_pos.le, le_rfl⟩]; exact hthit_mem.2
    obtain ⟨t_f, w_end, htf_pos, hwend_cap, htf_W₀, htf_end⟩ :=
      trace_forward_Kstr_to_tau0_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
        hrq hsq hsq_lt hcb_q hφq_W₀ D B hxhit_K
    let x_end : M := D.φ_q'.symm (insertCoord k (w_end, s_q))
    have hstay_S_end : ∀ t ∈ Set.Icc (0 : ℝ) (t_hit + t_f), D.Φ_str t z_S ∈ W₀ := fun t ht => by
      by_cases c : t ≤ t_hit
      · rw [hseg_eq t ⟨ht.1, c⟩]; exact hTS_W₀ t ⟨ht.1, c.trans hthit_mem.1.2⟩
      · rw [show t = (t - t_hit) + t_hit by ring, ← D.hΦs_add]; exact htf_W₀ (t - t_hit) ⟨by linarith only [c], by linarith only [ht.2]⟩
    -- Prove `projV4 k w_end ≠ 0` by contradiction!
    have hwend_Vne : projV4 k w_end ≠ 0 := by
      intro hV0
      by_cases hw0 : w_end = 0
      · have hEq_p : D.Φ_str (t_hit + t_f - D.T_base) z_S = φ_p.symm (insertCoord k (0, s_p)) := by
          rw [show t_hit + t_f - D.T_base = -D.T_base + (t_hit + t_f) by ring, ← D.hΦs_add,
            show t_hit + t_f = t_f + t_hit by ring, ← D.hΦs_add]
          change D.Φ_str (-D.T_base) (D.Φ_str t_f x_hit) = _
          rw [htf_end, hw0]; exact hγ₀_str
        have hFsp : F (φ_p.symm (insertCoord k (0, s_p))) = F p + s_p ^ 2 := by
          have hcb : insertCoord k (0, s_p) ∈ Metric.closedBall (0 : Euc5) r_p := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (norm_insertCoord_le k 0 s_p).trans (by rw [norm_zero, zero_add, abs_of_pos hsp]; linarith only [hsp_lt, hrp])
          rw [hφp_F _ hcb]; rw [morseQuad_eq_sum_ite]
          rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
          simp [lt_irrefl, insertCoord_apply_same]
        by_cases hnn : 0 ≤ t_hit + t_f - D.T_base
        · have hle := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve hnn
            (fun t ht => hstay_S_end t ⟨ht.1, ht.2.trans (by linarith only [D.hTbase_pos])⟩)
          rw [D.hΦs0, hEq_p, hyS_F, hFsp] at hle; nlinarith only [hle, hsp, hsp_lt, hrp]
        · push Not at hnn
          have h1 : D.Φ_str (t_rad + (t_hit + t_f - D.T_base)) (φ_p.symm y) = φ_p.symm (Real.exp (2 * (t_rad + (t_hit + t_f - D.T_base))) • y) :=
            (hflow_p (min 0 (t_rad + (t_hit + t_f - D.T_base))) (min_le_left _ _) _ ⟨min_le_right _ _, by linarith only [hnn]⟩).1
          have h2 : D.Φ_str (t_rad + (t_hit + t_f - D.T_base)) (φ_p.symm y) = φ_p.symm (insertCoord k (0, s_p)) := by
            rw [add_comm, ← D.hΦs_add, hzS_eq]; exact hEq_p
          have hcb1 : Real.exp (2 * (t_rad + (t_hit + t_f - D.T_base))) • y ∈ Metric.closedBall (0 : Euc5) r_p := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have he : Real.exp (2 * (t_rad + (t_hit + t_f - D.T_base))) ≤ Real.exp (2 * t_rad) := Real.exp_le_exp.mpr (by linarith only [hnn])
            calc Real.exp (2 * (t_rad + (t_hit + t_f - D.T_base))) * ‖y‖ ≤ Real.exp (2 * t_rad) * ‖y‖ := mul_le_mul_of_nonneg_right he hnorm_pos.le
              _ = 3 * r_p / 4 := by rw [hexp_rad, div_mul_cancel₀ _ hnorm_pos.ne']
              _ ≤ r_p := by linarith only [hrp]
          have hcb2 : insertCoord k (0, s_p) ∈ Metric.closedBall (0 : Euc5) r_p := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (norm_insertCoord_le k 0 s_p).trans (by rw [norm_zero, zero_add, abs_of_pos hsp]; linarith only [hsp_lt, hrp])
          have hyEq := φ_p.symm.injOn (hcb_p hcb1) (hcb_p hcb2) (h1.symm.trans h2)
          apply hy_notγ
          have hpos_e : 0 < Real.exp (2 * (t_rad + (t_hit + t_f - D.T_base))) := Real.exp_pos _
          refine ⟨?_, ?_⟩
          · have hd := congrArg (dropCoord k) hyEq
            rw [map_smul, dropCoord_insertCoord] at hd
            exact (smul_eq_zero.mp hd).resolve_left hpos_e.ne'
          · have hk := congrArg (fun v : Euc5 => v k) hyEq
            rw [insertCoord_apply_same] at hk
            exact pos_of_mul_pos_right (by change Real.exp _ * y k = s_p at hk; linarith only [hk, hsp]) hpos_e.le
      · obtain ⟨T_b, hTb_pos, hTb_W₀, hcase⟩ :=
          trace_backward_Ws_q_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
            hrq hsq hsq_lt hφq_ma hcb_q hφq_W₀ hφq_X D B hwend_cap hV0 hw0
        let t_star : ℝ := t_hit + t_f - T_b
        have hEq_star : D.Φ_str t_star z_S = D.Φ_str (-T_b) x_end := by
          dsimp [t_star, x_end]; rw [← htf_end]; dsimp [x_hit]
          rw [D.hΦs_add, D.hΦs_add]; congr 1; ring
        rcases hcase with ⟨w_0, hw₀_cap, hw₀_V0, _, h18_eq⟩ | ⟨w_p, hwp_sm, hwp_Une, hwp_eq⟩
        · -- Case A: `y_18 ∈ W^s_X(q) \ γ₀` occurs strictly in `(0, t_hit)`!
          let y_18 : Euc5 := γqMap k s_q (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))
          have hy18_ball : y_18 ∈ Metric.ball (0 : Euc5) (r_q / 2) := by
            have h1 := (D.hγq_tgt_of_band D.hRcap_pos le_rfl (by norm_num) (by norm_num) (γqMap k s_q (joinLastEuc 4 (signFlip4 k D.su D.sv w_0, -(18 / 100 : ℝ))))
              ⟨_, ⟨⟨signFlip4 k D.su D.sv w_0, -(18 / 100 : ℝ)⟩, ⟨by
                have hcb : signFlip4 k D.su D.sv w_0 ∈ signFlip4 k D.su D.sv '' Metric.closedBall (0 : Euc4) D.R_cap :=
                  ⟨w_0, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩
                rwa [D.hS4_cb] at hcb, ⟨le_rfl, le_rfl⟩⟩, rfl⟩, rfl⟩).1
            rw [Metric.mem_ball, dist_zero_right] at h1 ⊢
            have hnorm_sf : ‖signFlip5 k D.su D.sv y_18‖ = ‖y_18‖ := by
              have hsq' : ‖signFlip5 k D.su D.sv y_18‖ ^ 2 = ‖y_18‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
                refine Finset.sum_congr rfl fun i _ => ?_
                change ‖if i.1 = 0 ∧ D.su ∧ 0 < k.1 then -y_18 i else if i.1 = 4 ∧ D.sv ∧ k.1 < 4 then -y_18 i else y_18 i‖ ^ 2 = ‖y_18 i‖ ^ 2
                split_ifs <;> simp
              nlinarith only [hsq', norm_nonneg (signFlip5 k D.su D.sv y_18), norm_nonneg y_18]
            rwa [← hnorm_sf, signFlip5_γqMap]
          have hFy18_gt : F z_S < F (φ_q.symm y_18) := by
            rw [hyS_F, hφq_F y_18 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hy18_ball))]
            have hmq : -(r_q / 2) ^ 2 ≤ morseQuad (k.1 + 1) 5 y_18 := by
              have hbn : ‖y_18‖ < r_q / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hy18_ball
              have h1 : -‖y_18‖ ^ 2 ≤ morseQuad (k.1 + 1) 5 y_18 := by
                rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib]
                refine Finset.sum_le_sum fun i _ => ?_
                rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> nlinarith only [sq_nonneg (y_18 i)]
              nlinarith only [h1, hbn, norm_nonneg y_18]
            nlinarith only [hmq, hFpq_lt, hrp, hrq]
          have hFy18_lt : F (φ_q.symm y_18) < F x_hit := by
            have hK_lo := B.hX₄_F_bounds.2.1 x_hit hxhit_K
            rw [hφq_F y_18 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hy18_ball))]
            have hmq_le : morseQuad (k.1 + 1) 5 y_18 ≤ -(s_q ^ 2 * Real.exp (72 / 100)) := by
              rw [morseQuad_eq_sum_ite]
              have hsplit : y_18 = insertCoord k (expScale4 k (-(18 / 100 : ℝ)) w_0, s_q * Real.exp (36 / 100 : ℝ)) := by
                dsimp [y_18]; rw [γqMap_joinLastEuc]; congr 1; congr 1; ring
              have hsum_le : ∑ i : Fin 5, (if i.1 < k.1 + 1 then -(y_18 i) ^ 2 else (y_18 i) ^ 2) ≤ -(y_18 k) ^ 2 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
                have hk_t : (if k.1 < k.1 + 1 then -(y_18 k) ^ 2 else (y_18 k) ^ 2) = -(y_18 k) ^ 2 := if_pos (Nat.lt_succ_self _)
                rw [hk_t]
                have hrest : ∑ i ∈ Finset.univ.erase k, (if i.1 < k.1 + 1 then -(y_18 i) ^ 2 else (y_18 i) ^ 2) ≤ 0 := by
                  refine Finset.sum_nonpos fun i hi => ?_
                  have hne : i ≠ k := (Finset.mem_erase.mp hi).1
                  by_cases hilt : i.1 < k.1 + 1
                  · simp [hilt, sq_nonneg]
                  · simp only [hilt, ↓reduceIte]
                    have hyi0 : y_18 i = 0 := by
                      rw [hsplit]
                      have hdrop := congrArg (fun v : Euc4 => projV4 k v) (dropCoord_insertCoord k (expScale4 k (-(18 / 100 : ℝ)) w_0) (s_q * Real.exp (36 / 100 : ℝ)))
                      -- `i > k` means `y_18 i` is a `V`-coordinate of `expScale4 ... w_0`, which vanishes since `projV4 k w_0 = 0`!
                      have hV_exp : projV4 k (expScale4 k (-(18 / 100 : ℝ)) w_0) = 0 := by
                        dsimp [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, hw₀_V0, smul_zero, smul_zero, add_zero]
                      have hj : ∃ j : Fin 4, k.succAbove j = i := Fin.exists_succAbove_eq hne
                      rcases hj with ⟨j, rfl⟩
                      have hge : k.1 ≤ j.1 := by
                        by_contra hlt; push Not at hlt
                        have := Fin.succAbove_of_castSucc_lt k j (by exact hlt)
                        have : (k.succAbove j).1 = j.1 := by rw [this]; rfl
                        omega
                      have hvj := congrArg (fun v : Euc4 => v j) hV_exp
                      have hprojj : projV4 k (expScale4 k (-(18 / 100 : ℝ)) w_0) j = expScale4 k (-(18 / 100 : ℝ)) w_0 j := by
                        rw [projV4_apply, if_neg (not_lt.mpr hge)]
                      rw [hprojj] at hvj
                      rw [insertCoord_apply_succAbove]; exact hvj
                    rw [hyi0]; norm_num
                linarith only [hrest]
              have hyk : (y_18 k) ^ 2 = s_q ^ 2 * Real.exp (72 / 100) := by
                rw [hsplit, insertCoord_apply_same, mul_pow, ← Real.exp_nat_mul]; congr 2; norm_num
              linarith only [hsum_le, hyk]
            linarith only [hK_lo, hmq_le, B.hRcap_bounds.2.1]
          have htstar_gt0 : 0 < t_star := by
            by_contra hle; push Not at hle
            have h1 : D.Φ_str t_star z_S = φ_p.symm (Real.exp (2 * (t_rad + t_star)) • y) := by
              rw [show t_star = (t_rad + t_star) + (-t_rad) by ring]
              calc D.Φ_str ((t_rad + t_star) + (-t_rad)) z_S = D.Φ_str (t_rad + t_star) (D.Φ_str (-t_rad) z_S) := (D.hΦs_add _ _ _).symm
                _ = D.Φ_str (t_rad + t_star) (φ_p.symm y) := by rw [← hzS_eq, D.hΦs_add, neg_add_cancel, D.hΦs0]
                _ = φ_p.symm (Real.exp (2 * (t_rad + t_star)) • y) :=
                    (hflow_p (min 0 (t_rad + t_star)) (min_le_left _ _) _ ⟨min_le_right _ _, by linarith only [hle]⟩).1
            have hcb1 : Real.exp (2 * (t_rad + t_star)) • y ∈ Metric.closedBall (0 : Euc5) r_p := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
              have he : Real.exp (2 * (t_rad + t_star)) ≤ Real.exp (2 * t_rad) := Real.exp_le_exp.mpr (by linarith only [hle])
              calc Real.exp (2 * (t_rad + t_star)) * ‖y‖ ≤ Real.exp (2 * t_rad) * ‖y‖ := mul_le_mul_of_nonneg_right he hnorm_pos.le
                _ = 3 * r_p / 4 := by rw [hexp_rad, div_mul_cancel₀ _ hnorm_pos.ne']
                _ ≤ r_p := by linarith only [hrp]
            have hcb2 : y_18 ∈ Metric.closedBall (0 : Euc5) r_q :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hy18_ball)
            exact Set.disjoint_left.mp hφpq_disj ⟨_, hcb1, h1.symm⟩ ⟨y_18, hcb2, (hEq_star.trans h18_eq).symm⟩
          have htstar_lt_hit : t_star < t_hit := by
            by_contra hge; push Not at hge
            have hle := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve hge
              (fun t ht => hstay_S_end t ⟨hthit_pos.le.trans ht.1, ht.2.trans (by dsimp [t_star]; linarith only [hTb_pos])⟩)
            rw [hEq_star, h18_eq] at hle; linarith only [hle, hFy18_lt]
          -- So `Φ₀ t_star z_S = φ_q.symm y_18`, which flows forward under `Φ₀` inside `φ_q` with `F ≤ F q < b`!
          have hΦ0_eq : Φ₀ t_star z_S = φ_q.symm y_18 := by
            rw [← hseg_eq t_star ⟨htstar_gt0.le, htstar_lt_hit.le⟩, hEq_star, h18_eq]
          have hrem_nn : 0 ≤ T_S - t_star := by linarith only [htstar_lt_hit, hthit_mem.1.2]
          have hy18_V0 : ∀ i : Fin 5, ¬ (i.1 < k.1 + 1) → y_18 i = 0 := fun i hi => by
            have hne : i ≠ k := fun h => hi (by subst h; exact Nat.lt_succ_self _)
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            have hge : k.1 ≤ j.1 := by
              by_contra hlt; push Not at hlt
              have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
              omega
            have hV_exp : projV4 k (expScale4 k (-(18 / 100 : ℝ)) w_0) = 0 := by
              dsimp [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, hw₀_V0, smul_zero, smul_zero, add_zero]
            have hvj := congrArg (fun v : Euc4 => v j) hV_exp
            have hprojj : projV4 k (expScale4 k (-(18 / 100 : ℝ)) w_0) j = expScale4 k (-(18 / 100 : ℝ)) w_0 j := by
              rw [projV4_apply, if_neg (not_lt.mpr hge)]
            rw [hprojj] at hvj
            have hsplit : y_18 = insertCoord k (expScale4 k (-(18 / 100 : ℝ)) w_0, s_q * Real.exp (36 / 100 : ℝ)) := by
              dsimp [y_18]; rw [γqMap_joinLastEuc]; congr 1; congr 1; ring
            rw [hsplit, insertCoord_apply_succAbove]; exact hvj
          have hvec_q : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
              if i.1 < k.1 + 1 then Real.exp (-2 * t) * y_18 i else Real.exp (2 * t) * y_18 i : Euc5) = Real.exp (-2 * t) • y_18 := fun t => by
            ext i; by_cases hi : i.1 < k.1 + 1
            · simp [hi]
            · simp [hi, hy18_V0 i hi]
          have hstay_q : ∀ t ∈ Set.Icc (0 : ℝ) (T_S - t_star), (WithLp.toLp 2 fun i : Fin 5 =>
              if i.1 < k.1 + 1 then Real.exp (-2 * t) * y_18 i else Real.exp (2 * t) * y_18 i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
            rw [hvec_q t, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have he1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht.1])
            have hbn : ‖y_18‖ < r_q / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hy18_ball
            calc Real.exp (-2 * t) * ‖y_18‖ ≤ 1 * ‖y_18‖ := mul_le_mul_of_nonneg_right he1 (norm_nonneg _)
              _ ≤ r_q := by linarith only [hbn, hrq]
          have hfq := (flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
            hrq hφq_ma hcb_q hφq_W₀ hφq_X le_rfl hrem_nn hstay_q (T_S - t_star) ⟨hrem_nn, le_rfl⟩).1
          rw [hvec_q] at hfq
          have hFTS : Φ₀ T_S z_S = φ_q.symm (Real.exp (-2 * (T_S - t_star)) • y_18) := by
            rw [show T_S = (T_S - t_star) + t_star by ring, ← hΦ₀_add, hΦ0_eq]; exact hfq
          rw [hFTS, hφq_F _ (by simpa [hvec_q] using hstay_q (T_S - t_star) ⟨hrem_nn, le_rfl⟩)] at hTS_Fb
          have hmq_np : morseQuad (k.1 + 1) 5 (Real.exp (-2 * (T_S - t_star)) • y_18) ≤ 0 := by
            rw [morseQuad_eq_sum_ite]; refine Finset.sum_nonpos fun i _ => ?_
            by_cases hi : i.1 < k.1 + 1
            · simp [hi, sq_nonneg]
            · simp [hi, hy18_V0 i hi]
          nlinarith only [hTS_Fb, hmq_np, hFqb, hrq]
        · -- Case B: `y_p = φ_p.symm (insertCoord k (w_p, s_p))` with `projU4 k w_p ≠ 0`!
          have hcb_wp : insertCoord k (w_p, s_p) ∈ Metric.closedBall (0 : Euc5) r_p := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (norm_insertCoord_le k w_p s_p).trans (by rw [abs_of_pos hsp]; linarith only [hwp_sm.1, hsp_lt, hrp])
          by_cases hnn : 0 ≤ t_star
          · have hle := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve hnn
              (fun t ht => hstay_S_end t ⟨ht.1, ht.2.trans (by dsimp [t_star]; linarith only [hTb_pos])⟩)
            rw [D.hΦs0, hEq_star, hwp_eq, hyS_F, hφp_F _ hcb_wp] at hle
            have hmq_le : morseQuad k.1 5 (insertCoord k (w_p, s_p)) ≤ ‖w_p‖ ^ 2 + s_p ^ 2 := by
              have h1 : morseQuad k.1 5 (insertCoord k (w_p, s_p)) ≤ ‖insertCoord k (w_p, s_p)‖ ^ 2 := by
                rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq]
                refine Finset.sum_le_sum fun i _ => ?_
                rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> nlinarith only [sq_nonneg (insertCoord k (w_p, s_p) i)]
              have hnsq : ‖insertCoord k (w_p, s_p)‖ ^ 2 = ‖w_p‖ ^ 2 + s_p ^ 2 := norm_sq_insertCoord k w_p s_p
              linarith only [h1, hnsq]
            nlinarith only [hle, hmq_le, hwp_sm.2, hsp, hsp_lt, hrp, norm_nonneg w_p]
          · push Not at hnn
            have h1 : D.Φ_str (t_rad + t_star) (φ_p.symm y) = φ_p.symm (Real.exp (2 * (t_rad + t_star)) • y) :=
              (hflow_p (min 0 (t_rad + t_star)) (min_le_left _ _) _ ⟨min_le_right _ _, by linarith only [hnn]⟩).1
            have h2 : D.Φ_str (t_rad + t_star) (φ_p.symm y) = φ_p.symm (insertCoord k (w_p, s_p)) := by
              rw [add_comm, ← D.hΦs_add, hzS_eq, hEq_star]; exact hwp_eq
            have hcb1 : Real.exp (2 * (t_rad + t_star)) • y ∈ Metric.closedBall (0 : Euc5) r_p := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
              have he : Real.exp (2 * (t_rad + t_star)) ≤ Real.exp (2 * t_rad) := Real.exp_le_exp.mpr (by linarith only [hnn])
              calc Real.exp (2 * (t_rad + t_star)) * ‖y‖ ≤ Real.exp (2 * t_rad) * ‖y‖ := mul_le_mul_of_nonneg_right he hnorm_pos.le
                _ = 3 * r_p / 4 := by rw [hexp_rad, div_mul_cancel₀ _ hnorm_pos.ne']
                _ ≤ r_p := by linarith only [hrp]
            have hyEq := φ_p.symm.injOn (hcb_p hcb1) (hcb_p hcb_wp) (h1.symm.trans h2)
            have hU := congrArg (fun v : Euc5 => projU4 k (dropCoord k v)) hyEq
            rw [map_smul, map_smul, hy_u, smul_zero, dropCoord_insertCoord] at hU
            exact hwp_Une hU.symm
    -- Now `projV4 k w_end ≠ 0`! Flow forward in `D.φ_q'` to `‖v‖ = 3 r_q / 4` (never re-entering `D.K_str`!) → `U_uq` → `{F > b}`!
    let v_end := projV4 k w_end
    have hv_pos : 0 < ‖v_end‖ := norm_pos_iff.mpr hwend_Vne
    have hv_le : ‖v_end‖ ≤ D.R_cap := (norm_projV4_le k w_end).trans hwend_cap
    let t_v : ℝ := (1 / 2 : ℝ) * Real.log ((3 * r_q / 4) / ‖v_end‖)
    have htv_pos : 0 < t_v := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hv_pos).mpr (by linarith only [hv_le, D.hRcap_rq, hrq])))
    have hexp_tv : Real.exp (2 * t_v) = (3 * r_q / 4) / ‖v_end‖ := by
      rw [show 2 * t_v = Real.log ((3 * r_q / 4) / ‖v_end‖) by dsimp [t_v]; ring,
        Real.exp_log (div_pos (by positivity) hv_pos)]
    let g_q : ℝ → Euc5 := fun t =>
      insertCoord k (expScale4 k t w_end, Real.exp (-2 * t) * s_q)
    have hgq_eq : ∀ t, g_q t = WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (w_end, s_q) i else Real.exp (2 * t) * insertCoord k (w_end, s_q) i := fun t => by
      ext i
      by_cases hik : i = k
      · subst hik; simp [g_q, insertCoord_apply_same, Nat.lt_succ_self]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        dsimp [g_q]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
        by_cases hlt : j.1 < k.1
        · have hj1 : (k.succAbove j).1 < k.1 + 1 := by
            rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; change j.1 < k.1 + 1; omega
          simp [hj1, expScale4, projU4, projV4, hlt, not_le.mpr hlt]
        · have hj1 : ¬ (k.succAbove j).1 < k.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1 + 1); omega
          simp [hj1, expScale4, projU4, projV4, hlt, not_lt.mp hlt]
    have hgq_cb : ∀ t ∈ Set.Icc (0 : ℝ) t_v, g_q t ∈ Metric.closedBall (0 : Euc5) (7 * r_q / 8) := fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp [g_q]
      have hu : ‖projU4 k (expScale4 k t w_end)‖ ≤ D.R_cap := by
        dsimp [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have he1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht.1])
        calc Real.exp (-2 * t) * ‖projU4 k w_end‖ ≤ 1 * D.R_cap := mul_le_mul he1 ((norm_projU4_le k w_end).trans hwend_cap) (norm_nonneg _) zero_le_one
          _ = D.R_cap := one_mul _
      have hv : ‖projV4 k (expScale4 k t w_end)‖ ≤ 3 * r_q / 4 := by
        dsimp [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have he : Real.exp (2 * t) ≤ (3 * r_q / 4) / ‖v_end‖ :=
          (Real.exp_le_exp.mpr (by linarith only [ht.2])).trans hexp_tv.le
        calc Real.exp (2 * t) * ‖v_end‖ ≤ ((3 * r_q / 4) / ‖v_end‖) * ‖v_end‖ := mul_le_mul_of_nonneg_right he hv_pos.le
          _ = 3 * r_q / 4 := div_mul_cancel₀ _ hv_pos.ne'
      have hw_norm : ‖expScale4 k t w_end‖ ≤ D.R_cap + 3 * r_q / 4 := by
        have hsq' := norm_sq_add_projU4_projV4 k (expScale4 k t w_end)
        nlinarith only [hsq', hu, hv, norm_nonneg (expScale4 k t w_end), norm_nonneg (projU4 k _), norm_nonneg (projV4 k _), D.hRcap_pos, hrq]
      have hzk : |Real.exp (-2 * t) * s_q| ≤ s_q := by
        rw [abs_of_pos (mul_pos (Real.exp_pos _) hsq)]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [ht.1])) hsq.le).trans (by rw [one_mul])
      have hsq_g : ‖insertCoord k (expScale4 k t w_end, Real.exp (-2 * t) * s_q)‖ ^ 2 ≤ (7 * r_q / 8) ^ 2 := by
        rw [norm_sq_insertCoord, norm_sq_add_projU4_projV4 k]
        have hu2 : ‖projU4 k (expScale4 k t w_end)‖ ^ 2 ≤ D.R_cap ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
        have hv2 : ‖projV4 k (expScale4 k t w_end)‖ ^ 2 ≤ (3 * r_q / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
        have hz2 : (Real.exp (-2 * t) * s_q) ^ 2 ≤ s_q ^ 2 := by rw [← sq_abs (Real.exp (-2 * t) * s_q)]; exact pow_le_pow_left₀ (abs_nonneg _) hzk 2
        nlinarith only [hu2, hv2, hz2, D.hRcap_pos, D.hRcap_rq, hsq, hsq_lt, hrq]
      nlinarith only [hsq_g, norm_nonneg (insertCoord k (expScale4 k t w_end, Real.exp (-2 * t) * s_q)), hrq]
    have hgq_notK : ∀ t ∈ Set.Ioo (0 : ℝ) t_v, D.φ_q'.symm (g_q t) ∉ D.K_str := by
      intro t ht hmem
      have hzk_lt : g_q t k < s_q := by
        dsimp [g_q]; rw [insertCoord_apply_same]
        have he1 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [ht.1])
        nlinarith only [he1, hsq]
      have hK_zk : ∀ z ∈ D.K_str, ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2), z = D.φ_q'.symm yK ∧ s_q < yK k := by
        intro z hz; rw [D.hKstr_eq] at hz
        have hband : ∀ {R a' b' : ℝ}, 0 < R → R ≤ D.R_cap → -(1 / 4 : ℝ) < a' → b' < 0 →
            z ∈ D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a' b'))) →
            ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2), z = D.φ_q'.symm yK ∧ s_q < yK k := by
          rintro R a' b' hR hRle ha' hb' ⟨yK, ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩, rfl⟩
          refine ⟨_, (D.hγq_tgt_of_band hR hRle ha' hb'.le _ ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩).1, rfl, ?_⟩
          rw [γqMap_joinLastEuc, insertCoord_apply_same]
          have he : 1 < Real.exp (-2 * τK) := Real.one_lt_exp_iff.mpr (by linarith only [hτK.2, hb'])
          nlinarith only [he, hsq]
        rcases hz with ((m1 | m2) | m3) | m4
        · rw [D.hK₁_eq'] at m1; exact hband D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) m1
        · rw [D.hK₂_eq] at m2; exact hband D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) m2
        · rw [D.hK₃_eq] at m3; exact hband D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) m3
        · rw [D.hK₄_eq] at m4; exact hband (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) m4
      obtain ⟨yK, hyK_ball, hzEq, hyK_gt⟩ := hK_zk _ hmem
      have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' (Metric.closedBall_subset_closedBall (by linarith only [hrq]) (hgq_cb t ⟨ht.1.le, ht.2.le⟩)))
        (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
      linarith only [congrArg (fun v : Euc5 => v k) hy_eq, hzk_lt, hyK_gt]
    have hΦ0_gq : ∀ t ∈ Set.Icc (0 : ℝ) t_v, Φ₀ t x_end = D.φ_q'.symm (g_q t) ∧ Φ₀ t x_end ∈ W₀ := fun t ht => by
      have hf := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
        hrq D.hφq'_ma D.hcb_q' (by rw [D.hφq'_img_cb r_q hrq]; exact hφq_W₀) D.hφq'_X le_rfl htv_pos.le
        (fun s hs => by rw [← hgq_eq s]; exact Metric.closedBall_subset_closedBall (by linarith only [hrq]) (hgq_cb s hs)) t ht
      simpa [hgq_eq t] using hf
    have hΦstr_gq : ∀ t ∈ Set.Icc (0 : ℝ) t_v, D.Φ_str t x_end = D.φ_q'.symm (g_q t) := fun t ht => by
      rw [flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        htv_pos.le le_rfl htv_pos.le (hΦ₀0 x_end) (fun s hs => ⟨(hΦ0_gq s ⟨hs.1.le, hs.2.le⟩).2, by rw [(hΦ0_gq s ⟨hs.1.le, hs.2.le⟩).1]; exact hgq_notK s hs⟩) t ht,
        (hΦ0_gq t ht).1]
    -- At `t_v`, `g_q t_v` satisfies `hU_uq_transit`!
    have hgv_V : ‖projV4 k (dropCoord k (g_q t_v))‖ = 3 * r_q / 4 := by
      dsimp [g_q]; rw [dropCoord_insertCoord]
      dsimp [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add,
        norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_tv, div_mul_cancel₀ _ hv_pos.ne']
    have hgv_U : ‖projU4 k (dropCoord k (g_q t_v))‖ ≤ D.R_cap := by
      dsimp [g_q]; rw [dropCoord_insertCoord]
      dsimp [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero,
        norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-2 * t_v) * ‖projU4 k w_end‖ ≤ 1 * D.R_cap :=
            mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [htv_pos])) ((norm_projU4_le k w_end).trans hwend_cap) (norm_nonneg _) zero_le_one
        _ = D.R_cap := one_mul _
    have hgv_k : |g_q t_v k| ≤ s_q := by
      dsimp [g_q]; rw [insertCoord_apply_same, abs_of_pos (mul_pos (Real.exp_pos _) hsq)]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [htv_pos])) hsq.le).trans (by rw [one_mul])
    obtain ⟨T_u, hTu_pos, hTu_W₀, hTu_Fb⟩ :=
      hU_uq_transit (g_q t_v) (hgq_cb t_v ⟨htv_pos.le, le_rfl⟩) hgv_V hgv_U hgv_k
    -- Since `F (D.φ_q'.symm (g_q t_v)) > max_{K_str} F`, `Φ₀` NEVER re-enters `D.K_str` on `[0, T_u]`!
    have hFg_gt_K : ∀ z ∈ D.K_str, F z < F (D.φ_q'.symm (g_q t_v)) := fun z hz => by
      have hK_hi := B.hX₄_F_bounds.2.2 z hz
      rw [D.hφq'_F (g_q t_v) (Metric.closedBall_subset_closedBall (by linarith only [hrq]) (hgq_cb t_v ⟨htv_pos.le, le_rfl⟩))]
      have hmq : (3 * r_q / 4) ^ 2 - D.R_cap ^ 2 - s_q ^ 2 ≤ morseQuad (k.1 + 1) 5 (g_q t_v) := by
        have h1 : morseQuad (k.1 + 1) 5 (g_q t_v) = ‖projV4 k (dropCoord k (g_q t_v))‖ ^ 2 - ‖projU4 k (dropCoord k (g_q t_v))‖ ^ 2 - (g_q t_v k) ^ 2 := by
          have h2 : morseQuad (k.1 + 1) 5 (g_q t_v) + 2 * (g_q t_v k) ^ 2 = morseQuad k.1 5 (g_q t_v) := by
            rw [morseQuad_eq_sum_ite]; rw [← Finset.sum_add_distrib]
            have := Finset.add_sum_erase Finset.univ (fun i : Fin 5 => (if i.1 < k.1 + 1 then -(g_q t_v i) ^ 2 else (g_q t_v i) ^ 2) - (if i.1 < k.1 then -(g_q t_v i) ^ 2 else (g_q t_v i) ^ 2)) (Finset.mem_univ k)
            have hdiff : ∑ i : Fin 5, ((if i.1 < k.1 + 1 then -(g_q t_v i) ^ 2 else (g_q t_v i) ^ 2) - (if i.1 < k.1 then -(g_q t_v i) ^ 2 else (g_q t_v i) ^ 2)) = -2 * (g_q t_v k) ^ 2 := by
              rw [Finset.sum_eq_single k (fun i _ hne => by
                have hiff : (i.1 < k.1 + 1) ↔ (i.1 < k.1) := by constructor <;> intro h <;> omega
                by_cases h : i.1 < k.1
                · simp [h, hiff.mpr h]
                · simp [h, mt hiff.mp h]) (by simp)]
              simp [Nat.lt_succ_self, lt_irrefl]; ring
            rw [Finset.sum_sub_distrib] at hdiff; linarith only [hdiff]
          have h3 : morseQuad k.1 5 (g_q t_v) = ‖projV4 k (dropCoord k (g_q t_v))‖ ^ 2 - ‖projU4 k (dropCoord k (g_q t_v))‖ ^ 2 + (g_q t_v k) ^ 2 := by
            have hu : ‖projU4 k (dropCoord k (g_q t_v))‖ ^ 2 = cancelUSq k (g_q t_v) := by
              simpa [insertCoord_dropCoord] using (cancelUSq_insertCoord k (dropCoord k (g_q t_v)) (g_q t_v k)).symm
            have hv : ‖projV4 k (dropCoord k (g_q t_v))‖ ^ 2 = cancelVSq k (g_q t_v) := by
              simpa [insertCoord_dropCoord] using (cancelVSq_insertCoord k (dropCoord k (g_q t_v)) (g_q t_v k)).symm
            rw [hu, hv, morseQuad_eq_sum_ite]; unfold cancelUSq cancelVSq
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
              ← Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin 5 => if i.1 < k.1 then (g_q t_v i) ^ 2 else 0) (Finset.mem_univ k),
              ← Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin 5 => if k.1 < i.1 then (g_q t_v i) ^ 2 else 0) (Finset.mem_univ k)]
            simp only [lt_irrefl, ↓reduceIte, zero_add]
            have hsum_eq : ∑ i ∈ Finset.univ.erase k, (if i.1 < k.1 then -(g_q t_v i) ^ 2 else (g_q t_v i) ^ 2) =
                ∑ i ∈ Finset.univ.erase k, (if k.1 < i.1 then (g_q t_v i) ^ 2 else 0) -
                ∑ i ∈ Finset.univ.erase k, (if i.1 < k.1 then (g_q t_v i) ^ 2 else 0) := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i.1 ≠ k.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
              by_cases hlt : i.1 < k.1
              · simp [hlt, not_lt.mpr hlt.le]
              · have hgt : k.1 < i.1 := by omega
                simp [hlt, hgt]
            linarith only [hsum_eq]
          linarith only [h2, h3]
        have hksq : (g_q t_v k) ^ 2 ≤ s_q ^ 2 := by rw [← sq_abs (g_q t_v k)]; exact pow_le_pow_left₀ (abs_nonneg _) hgv_k 2
        have husq : ‖projU4 k (dropCoord k (g_q t_v))‖ ^ 2 ≤ D.R_cap ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgv_U 2
        rw [h1, hgv_V]; linarith only [hksq, husq]
      nlinarith only [hK_hi, hmq, D.hRcap_rq, hsq_lt, hrq, D.hRcap_pos, hsq]
    have hΦstr_Tu : ∀ t ∈ Set.Icc (0 : ℝ) T_u, D.Φ_str t (D.φ_q'.symm (g_q t_v)) = Φ₀ t (D.φ_q'.symm (g_q t_v)) :=
      flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        hTu_pos.le le_rfl hTu_pos.le (hΦ₀0 _) fun t ht => ⟨hTu_W₀ t ⟨ht.1.le, ht.2.le⟩, fun hk => by
          have hle := flow_mono_F_5d hF hXcut₀_eq hX_nn hΦ₀_curve ht.1.le (fun s hs => hTu_W₀ s ⟨hs.1, hs.2.trans ht.2.le⟩)
          rw [hΦ₀0] at hle; linarith only [hle, hFg_gt_K _ hk]⟩
    -- Assemble total forward chain `t_rad + t_hit + t_f + t_v + T_u`!
    refine ⟨t_rad + t_hit + t_f + t_v + T_u, by linarith only [htrad_nn, hthit_pos, htf_pos, htv_pos, hTu_pos], fun t ht => ?_, ?_⟩
    · by_cases c1 : t ≤ t_rad
      · exact (hflow_p 0 le_rfl t ⟨ht.1, c1⟩).2
      · by_cases c2 : t ≤ t_rad + t_hit + t_f
        · rw [show t = (t - t_rad) + t_rad by ring, ← D.hΦs_add, hzS_eq]
          exact hstay_S_end (t - t_rad) ⟨by linarith only [c1], by linarith only [c2]⟩
        · have hstep1 : D.Φ_str (t_rad + t_hit + t_f) (φ_p.symm y) = x_end := by
            rw [show t_rad + t_hit + t_f = t_f + (t_hit + t_rad) by ring, ← D.hΦs_add, ← D.hΦs_add, hzS_eq]
            exact htf_end
          by_cases c3 : t ≤ t_rad + t_hit + t_f + t_v
          · rw [show t = (t - (t_rad + t_hit + t_f)) + (t_rad + t_hit + t_f) by ring, ← D.hΦs_add, hstep1,
              hΦstr_gq _ ⟨by linarith only [c2], by linarith only [c3]⟩]
            exact (hΦ0_gq _ ⟨by linarith only [c2], by linarith only [c3]⟩).1 ▸ (hΦ0_gq _ ⟨by linarith only [c2], by linarith only [c3]⟩).2
          · have hstep2 : D.Φ_str (t_rad + t_hit + t_f + t_v) (φ_p.symm y) = D.φ_q'.symm (g_q t_v) := by
              rw [show t_rad + t_hit + t_f + t_v = t_v + (t_rad + t_hit + t_f) by ring, ← D.hΦs_add, hstep1]
              exact hΦstr_gq t_v ⟨htv_pos.le, le_rfl⟩
            rw [show t = (t - (t_rad + t_hit + t_f + t_v)) + (t_rad + t_hit + t_f + t_v) by ring, ← D.hΦs_add, hstep2,
              hΦstr_Tu _ ⟨by linarith only [c3], by linarith only [ht.2]⟩]
            exact hTu_W₀ _ ⟨by linarith only [c3], by linarith only [ht.2]⟩
    · have hstep : D.Φ_str (t_rad + t_hit + t_f + t_v) (φ_p.symm y) = D.φ_q'.symm (g_q t_v) := by
        rw [show t_rad + t_hit + t_f + t_v = t_v + (t_f + (t_hit + t_rad)) by ring, ← D.hΦs_add, ← D.hΦs_add, ← D.hΦs_add, hzS_eq]
        change D.Φ_str t_v (D.Φ_str t_f x_hit) = _
        rw [htf_end]; exact hΦstr_gq t_v ⟨htv_pos.le, le_rfl⟩
      rw [show t_rad + t_hit + t_f + t_v + T_u = T_u + (t_rad + t_hit + t_f + t_v) by ring, ← D.hΦs_add, hstep,
        hΦstr_Tu T_u ⟨hTu_pos.le, le_rfl⟩]
      exact hTu_Fb
  · -- Never hits `D.K_str` on `[0, T_S]`!
    rw [Set.not_nonempty_iff_eq_empty] at hHit
    have hseg_eq : ∀ t ∈ Set.Icc (0 : ℝ) T_S, D.Φ_str t z_S = Φ₀ t z_S :=
      flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        hTS_pos.le le_rfl hTS_pos.le (hΦ₀0 z_S) fun t ht =>
        ⟨hTS_W₀ t ⟨ht.1.le, ht.2.le⟩, fun hk => Set.eq_empty_iff_forall_notMem.mp hHit t ⟨⟨ht.1.le, ht.2.le⟩, hk⟩⟩
    refine ⟨t_rad + T_S, by linarith only [htrad_nn, hTS_pos], fun t ht => ?_, ?_⟩
    · by_cases c : t ≤ t_rad
      · exact (hflow_p 0 le_rfl t ⟨ht.1, c⟩).2
      · rw [show t = (t - t_rad) + t_rad by ring, ← D.hΦs_add, hzS_eq, hseg_eq _ ⟨by linarith only [c], by linarith only [ht.2]⟩]
        exact hTS_W₀ _ ⟨by linarith only [c], by linarith only [ht.2]⟩
    · rw [add_comm, ← D.hΦs_add, hzS_eq, hseg_eq T_S ⟨hTS_pos.le, le_rfl⟩]; exact hTS_Fb

/-- **Backward Transit of `W^s_X(q) \ ({q} ∪ γ₀)` under `D.Φ_str` (`transit_backward_Ws_q_5d`)**:
Every point `z = D.φ_q'.symm y` on the local stable manifold of `q` away from `q` and the positive
connecting ray `γ₀` (with `y k ≤ s_q / 5`) flows backward under `D.Φ_str` inside `W₀` to `{F < a}`! -/
private lemma transit_backward_Ws_q_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M} (hW₀_open : IsOpen W₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x) (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {a r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2)
    (hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y)
    (hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad (k.1 + 1) 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    (B : FourBandBackData D)
    (hSs_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      projV4 k (dropCoord k y) = 0 → ¬ (dropCoord k y = 0 ∧ 0 < y k) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_q.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_q.symm y)) < a)
    (hU_sp_transit : ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * r_p / 8),
      ‖projU4 k (dropCoord k y)‖ = 3 * r_p / 4 →
      ‖projV4 k (dropCoord k y)‖ ≤ s_p → |y k| ≤ s_p →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a)
    {y : Euc5} (hy_cb : y ∈ Metric.closedBall (0 : Euc5) (3 * r_q / 4))
    (hy_v : projV4 k (dropCoord k y) = 0) (hy_ne : y ≠ 0)
    (hy_notγ : ¬ (dropCoord k y = 0 ∧ 0 < y k)) (hy_kle : y k ≤ s_q / 5) :
    ∃ T_b > 0, (∀ t ∈ Set.Icc (-T_b) (0 : ℝ), D.Φ_str t (D.φ_q'.symm y) ∈ W₀) ∧
      F (D.Φ_str (-T_b) (D.φ_q'.symm y)) < a := by
  classical
  have hφq'_W₀ : D.φ_q'.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀ := by
    rw [D.hφq'_img_cb r_q hrq]; exact hφq_W₀
  have hS5_norm : ∀ z : Euc5, ‖signFlip5 k D.su D.sv z‖ = ‖z‖ := fun z => by
    have hsq' : ‖signFlip5 k D.su D.sv z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖if i.1 = 0 ∧ D.su ∧ 0 < k.1 then -z i else if i.1 = 4 ∧ D.sv ∧ k.1 < 4 then -z i else z i‖ ^ 2 = ‖z i‖ ^ 2
      split_ifs <;> simp
    nlinarith only [hsq', norm_nonneg (signFlip5 k D.su D.sv z), norm_nonneg z]
  have hKstr_ratio : ∀ z ∈ D.K_str, ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2),
      z = D.φ_q'.symm yK ∧ s_q < yK k ∧ s_q * ‖projU4 k (dropCoord k yK)‖ ≤ D.R_cap * yK k := by
    intro z hz; rw [D.hKstr_eq] at hz
    have hband : ∀ {R a' b' : ℝ}, 0 < R → R ≤ D.R_cap → -(1 / 4 : ℝ) < a' → b' < 0 →
        z ∈ D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a' b'))) →
        ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2), z = D.φ_q'.symm yK ∧ s_q < yK k ∧
          s_q * ‖projU4 k (dropCoord k yK)‖ ≤ D.R_cap * yK k := by
      rintro R a' b' hR hRle ha' hb' ⟨yK, ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, (D.hγq_tgt_of_band hR hRle ha' hb'.le _ ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩).1, rfl, ?_, ?_⟩
      · rw [γqMap_joinLastEuc, insertCoord_apply_same]
        have he : 1 < Real.exp (-2 * τK) := Real.one_lt_exp_iff.mpr (by linarith only [hτK.2, hb'])
        nlinarith only [he, hsq]
      · rw [γqMap_joinLastEuc, dropCoord_insertCoord, insertCoord_apply_same]
        dsimp [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hwR : ‖projU4 k wK‖ ≤ D.R_cap := ((norm_projU4_le k wK).trans (by rwa [Metric.mem_closedBall, dist_zero_right] at hwK)).trans hRle
        have h1 : s_q * (Real.exp (-2 * τK) * ‖projU4 k wK‖) = (s_q * Real.exp (-2 * τK)) * ‖projU4 k wK‖ := by ring
        rw [h1]; nlinarith only [hwR, mul_pos hsq (Real.exp_pos (-2 * τK))]
    rcases hz with ((m1 | m2) | m3) | m4
    · rw [D.hK₁_eq'] at m1; exact hband D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) m1
    · rw [D.hK₂_eq] at m2; exact hband D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) m2
    · rw [D.hK₃_eq] at m3; exact hband D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) m3
    · rw [D.hK₄_eq] at m4; exact hband (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) m4
  -- Helper: any point `z_S = φ_q.symm y_S` on `S^s(q) \ γ₀` at radius `3 r_q / 4` transits backward under `D.Φ_str = Φ₀`!
  have hSs_q_str : ∀ y_S ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      projV4 k (dropCoord k y_S) = 0 → ¬ (dropCoord k y_S = 0 ∧ 0 < y_S k) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), D.Φ_str t (φ_q.symm y_S) ∈ W₀) ∧
        F (D.Φ_str (-T) (φ_q.symm y_S)) < a := by
    intro y_S hyS hyV hyNot
    obtain ⟨T, hT_pos, hT_W₀, hT_Fa⟩ := hSs_q_transit y_S hyS hyV hyNot
    have hyS_lt_K : ∀ z ∈ D.K_str, F (φ_q.symm y_S) < F z := fun z hz => by
      have hK_lo := B.hX₄_F_bounds.2.1 z hz
      have hcbS : y_S ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right, show ‖y_S‖ = 3 * r_q / 4 by simpa [Metric.mem_sphere, dist_zero_right] using hyS]
        linarith only [hrq]
      rw [hφq_F y_S hcbS]
      have hmq : morseQuad (k.1 + 1) 5 y_S = -(3 * r_q / 4) ^ 2 := by
        have hgt0 : ∀ i : Fin 5, ¬ (i.1 < k.1 + 1) → y_S i = 0 := fun i hi => by
          have hne : i ≠ k := fun h => hi (by subst h; exact Nat.lt_succ_self _)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          have hge : k.1 ≤ j.1 := by
            by_contra hlt; push Not at hlt
            have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
            omega
          have hvj := congrArg (fun v : Euc4 => v j) hyV
          have hprojj : projV4 k (dropCoord k y_S) j = y_S (k.succAbove j) := by rw [projV4_apply, if_neg (not_lt.mpr hge)]; rfl
          rwa [hprojj] at hvj
        rw [morseQuad_eq_sum_ite]
        have h1 : ∑ i : Fin 5, (if i.1 < k.1 + 1 then -(y_S i) ^ 2 else (y_S i) ^ 2) = -‖y_S‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs]; by_cases hi : i.1 < k.1 + 1
          · simp [hi]
          · simp [hi, hgt0 i hi]
        rw [h1, show ‖y_S‖ = 3 * r_q / 4 by simpa [Metric.mem_sphere, dist_zero_right] using hyS]
      have hexp64 : Real.exp (64 / 100 : ℝ) < 2 := by
        have h1 := Real.exp_bound (x := (64 / 100 : ℝ)) (by norm_num) (n := 4) (by norm_num)
        rw [abs_le] at h1
        norm_num [Finset.sum_range_succ, Nat.factorial] at h1; linarith only [h1.2]
      have hsq2 : s_q ^ 2 * Real.exp (64 / 100) < 2 * (r_q / 5) ^ 2 := by nlinarith only [hexp64, hsq, hsq_lt]
      nlinarith only [hK_lo, hmq, hsq2, D.hRcap_rq, D.hRcap_pos, hrq]
    have hseg_eq : ∀ t ∈ Set.Icc (-T) (0 : ℝ), D.Φ_str t (φ_q.symm y_S) = Φ₀ t (φ_q.symm y_S) :=
      flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        (by linarith only [hT_pos]) (by linarith only [hT_pos]) le_rfl (hΦ₀0 _) fun t ht =>
        ⟨hT_W₀ t ⟨ht.1.le, ht.2.le⟩, fun hk => by
          have hle := flow_mono_F_5d hF hXcut₀_eq hX_nn hΦ₀_curve ht.2.le (fun s hs => hT_W₀ s ⟨ht.1.le.trans hs.1, hs.2⟩)
          rw [hΦ₀0] at hle; linarith only [hle, hyS_lt_K _ hk]⟩
    exact ⟨T, hT_pos, fun t ht => by rw [hseg_eq t ht]; exact hT_W₀ t ht, by rw [hseg_eq (-T) ⟨le_rfl, by linarith only [hT_pos]⟩]; exact hT_Fa⟩
  -- Coordinatewise vanishing for `i > k` on `y`:
  have hy_gt0 : ∀ i : Fin 5, ¬ (i.1 < k.1 + 1) → y i = 0 := fun i hi => by
    have hne : i ≠ k := fun h => hi (by subst h; exact Nat.lt_succ_self _)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    have hge : k.1 ≤ j.1 := by
      by_contra hlt; push Not at hlt
      have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
      omega
    have hvj := congrArg (fun v : Euc4 => v j) hy_v
    have hprojj : projV4 k (dropCoord k y) j = y (k.succAbove j) := by rw [projV4_apply, if_neg (not_lt.mpr hge)]; rfl
    rwa [hprojj] at hvj
  have hvec_q : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
      if i.1 < k.1 + 1 then Real.exp (-2 * t) * y i else Real.exp (2 * t) * y i : Euc5) = Real.exp (-2 * t) • y := fun t => by
    ext i; by_cases hi : i.1 < k.1 + 1
    · simp [hi]
    · simp [hi, hy_gt0 i hi]
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hnorm_le : ‖y‖ ≤ 3 * r_q / 4 := by rwa [Metric.mem_closedBall, dist_zero_right] at hy_cb
  -- Split into Case 1 (`y k ≤ 0 ∨ D.R_cap * y k < s_q * ‖projU4 k (dropCoord k y)‖`: radial backward flow avoids `K_str`!)
  -- and Case 2 (`0 < y k ∧ s_q * ‖projU4 k (dropCoord k y)‖ ≤ D.R_cap * y k`: hits `{z_k = s_q}` inside `R_cap` → `trace_backward_Ws_q_5d`!).
  by_cases hCase1 : y k ≤ 0 ∨ D.R_cap * y k < s_q * ‖projU4 k (dropCoord k y)‖
  · let t_rad : ℝ := (1 / 2 : ℝ) * Real.log ((3 * r_q / 4) / ‖y‖)
    have htrad_nn : 0 ≤ t_rad := mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hnorm_pos).mpr hnorm_le))
    have hexp_rad : Real.exp (2 * t_rad) = (3 * r_q / 4) / ‖y‖ := by
      rw [show 2 * t_rad = Real.log ((3 * r_q / 4) / ‖y‖) by dsimp [t_rad]; ring,
        Real.exp_log (div_pos (by positivity) hnorm_pos)]
    have hstay_q : ∀ t ∈ Set.Icc (-t_rad) (0 : ℝ), (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * y i else Real.exp (2 * t) * y i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
      rw [hvec_q t, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have he : Real.exp (-2 * t) ≤ (3 * r_q / 4) / ‖y‖ := (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans hexp_rad.le
      calc Real.exp (-2 * t) * ‖y‖ ≤ ((3 * r_q / 4) / ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right he hnorm_pos.le
        _ = 3 * r_q / 4 := div_mul_cancel₀ _ hnorm_pos.ne'
        _ ≤ r_q := by linarith only [hrq]
    have hΦ0_rad := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
      hrq D.hφq'_ma D.hcb_q' hφq'_W₀ D.hφq'_X (by linarith only [htrad_nn]) le_rfl hstay_q
    have hΦstr_rad : ∀ t ∈ Set.Icc (-t_rad) (0 : ℝ), D.Φ_str t (D.φ_q'.symm y) = D.φ_q'.symm (Real.exp (-2 * t) • y) := fun t ht => by
      have heq := flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        (neg_nonpos.mpr htrad_nn) (neg_nonpos.mpr htrad_nn) le_rfl (hΦ₀0 _) fun s hs => by
        refine ⟨(hΦ0_rad s ⟨hs.1.le, hs.2.le⟩).2, fun hk => ?_⟩
        rw [(hΦ0_rad s ⟨hs.1.le, hs.2.le⟩).1, hvec_q s] at hk
        obtain ⟨yK, hyK_ball, hzEq, hyK_gt, hyK_rat⟩ := hKstr_ratio _ hk
        have hs_cb : Real.exp (-2 * s) • y ∈ Metric.closedBall (0 : Euc5) r_q := by
          have h1 := hstay_q s ⟨hs.1.le, hs.2.le⟩; rwa [hvec_q s] at h1
        have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' hs_cb)
          (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
        have he_pos : 0 < Real.exp (-2 * s) := Real.exp_pos _
        rcases hCase1 with hkle | hrat
        · have hkEq := congrArg (fun v : Euc5 => v k) hy_eq
          change Real.exp (-2 * s) * y k = yK k at hkEq
          nlinarith only [hkEq, hkle, hyK_gt, he_pos, hsq]
        · have hkEq : Real.exp (-2 * s) * y k = yK k := congrArg (fun v : Euc5 => v k) hy_eq
          have huEq : ‖projU4 k (dropCoord k yK)‖ = Real.exp (-2 * s) * ‖projU4 k (dropCoord k y)‖ := by
            rw [← hy_eq, map_smul, map_smul, norm_smul, Real.norm_of_nonneg he_pos.le]
          rw [huEq, ← hkEq] at hyK_rat
          have hmul : Real.exp (-2 * s) * (s_q * ‖projU4 k (dropCoord k y)‖) ≤ Real.exp (-2 * s) * (D.R_cap * y k) := by
            linarith only [hyK_rat]
          nlinarith only [hmul, hrat, he_pos]
      rw [heq t ht, (hΦ0_rad t ht).1, hvec_q t]
    let y_S' : Euc5 := (signFlip5 k D.su D.sv).symm (Real.exp (2 * t_rad) • y)
    have hStep_S : D.Φ_str (-t_rad) (D.φ_q'.symm y) = φ_q.symm y_S' := by
      rw [hΦstr_rad (-t_rad) ⟨le_rfl, by linarith only [htrad_nn]⟩, show -2 * (-t_rad) = 2 * t_rad by ring, D.hφq'_symm]
    have hyS'_sph : y_S' ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4) := by
      rw [Metric.mem_sphere, dist_zero_right]
      have h1 : ‖signFlip5 k D.su D.sv y_S'‖ = ‖y_S'‖ := hS5_norm y_S'
      rw [← h1]; dsimp [y_S']; rw [ContinuousLinearEquiv.apply_symm_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        hexp_rad, div_mul_cancel₀ _ hnorm_pos.ne']
    have hyS'_v : projV4 k (dropCoord k y_S') = 0 := by
      ext j; rw [projV4_apply]
      by_cases hlt : j.1 < k.1
      · simp only [hlt, ↓reduceIte]; rfl
      · simp only [hlt, ↓reduceIte]
        have hge : k ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (not_lt.mp hlt)
        have hgt : ¬ ((k.succAbove j).1 < k.1 + 1) := by
          rw [Fin.succAbove_of_le_castSucc k j hge]; change ¬ (j.1 + 1 < k.1 + 1); omega
        change (if (k.succAbove j).1 = 0 ∧ D.su ∧ 0 < k.1 then -(Real.exp (2 * t_rad) * y (k.succAbove j))
          else if (k.succAbove j).1 = 4 ∧ D.sv ∧ k.1 < 4 then -(Real.exp (2 * t_rad) * y (k.succAbove j))
          else Real.exp (2 * t_rad) * y (k.succAbove j)) = 0
        rw [hy_gt0 _ hgt]; simp
    have hyS'_notγ : ¬ (dropCoord k y_S' = 0 ∧ 0 < y_S' k) := by
      rintro ⟨hd, hk⟩; apply hy_notγ
      have hpos_e : 0 < Real.exp (2 * t_rad) := Real.exp_pos _
      have hk_eq : y_S' k = Real.exp (2 * t_rad) * y k := by
        dsimp [y_S']
        change (if k.1 = 0 ∧ D.su ∧ 0 < k.1 then -(Real.exp (2 * t_rad) * y k)
          else if k.1 = 4 ∧ D.sv ∧ k.1 < 4 then -(Real.exp (2 * t_rad) * y k)
          else Real.exp (2 * t_rad) * y k) = _
        split_ifs with h1 h2
        · omega
        · omega
        · rfl
      refine ⟨?_, pos_of_mul_pos_right (hk_eq ▸ hk) hpos_e.le⟩
      ext j
      have hdj := congrArg (fun v : Euc4 => v j) hd
      have h1 : y_S' (k.succAbove j) = 0 := hdj
      have h2 : (Real.exp (2 * t_rad) • y) (k.succAbove j) = 0 := by
        dsimp [y_S'] at h1
        change (if (k.succAbove j).1 = 0 ∧ D.su ∧ 0 < k.1 then -((Real.exp (2 * t_rad) • y) (k.succAbove j))
          else if (k.succAbove j).1 = 4 ∧ D.sv ∧ k.1 < 4 then -((Real.exp (2 * t_rad) • y) (k.succAbove j))
          else (Real.exp (2 * t_rad) • y) (k.succAbove j)) = 0 at h1
        split_ifs at h1 <;> linarith only [h1]
      change y (k.succAbove j) = 0
      exact (mul_eq_zero.mp (by simpa using h2)).resolve_left hpos_e.ne'
    obtain ⟨T_S, hTS_pos, hTS_W₀, hTS_Fa⟩ := hSs_q_str y_S' hyS'_sph hyS'_v hyS'_notγ
    refine ⟨t_rad + T_S, by linarith only [htrad_nn, hTS_pos], fun t ht => ?_, ?_⟩
    · by_cases c : -t_rad ≤ t
      · rw [hΦstr_rad t ⟨c, ht.2⟩]
        have hs_cb : Real.exp (-2 * t) • y ∈ Metric.closedBall (0 : Euc5) r_q := by
          have h1 := hstay_q t ⟨c, ht.2⟩; rwa [hvec_q t] at h1
        exact hφq'_W₀ ⟨_, hs_cb, rfl⟩
      · rw [show t = (t + t_rad) + (-t_rad) by ring, ← D.hΦs_add, hStep_S]
        exact hTS_W₀ (t + t_rad) ⟨by linarith only [ht.1], by linarith only [c]⟩
    · rw [show -(t_rad + T_S) = (-T_S) + (-t_rad) by ring, ← D.hΦs_add, hStep_S]; exact hTS_Fa
  · -- Case 2: `0 < y k` and `s_q * ‖projU4 k (dropCoord k y)‖ ≤ D.R_cap * y k`!
    push Not at hCase1
    have hyk_pos : 0 < y k := hCase1.1
    have hrat_le : s_q * ‖projU4 k (dropCoord k y)‖ ≤ D.R_cap * y k := hCase1.2
    have hy_Une : projU4 k (dropCoord k y) ≠ 0 := by
      intro hu0; apply hy_notγ; refine ⟨?_, hyk_pos⟩
      rw [← projU4_add_projV4 k (dropCoord k y), hu0, hy_v, add_zero]
    let t_s : ℝ := (1 / 2 : ℝ) * Real.log (s_q / y k)
    have hts_pos : 0 < t_s := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hyk_pos).mpr (by linarith only [hy_kle, hsq])))
    have hexp_ts : Real.exp (2 * t_s) = s_q / y k := by
      rw [show 2 * t_s = Real.log (s_q / y k) by dsimp [t_s]; ring, Real.exp_log (div_pos hsq hyk_pos)]
    let w_end : Euc4 := (s_q / y k) • dropCoord k y
    have hwend_V0 : projV4 k w_end = 0 := by dsimp [w_end]; rw [map_smul, hy_v, smul_zero]
    have hwend_ne : w_end ≠ 0 := by
      intro h0; apply hy_Une
      have h1 := congrArg (projU4 k) h0
      dsimp [w_end] at h1; rw [map_smul, map_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left (div_pos hsq hyk_pos).ne'
    have hwend_cap : ‖w_end‖ ≤ D.R_cap := by
      have h1 : w_end = projU4 k w_end := by rw [← projU4_add_projV4 k w_end, hwend_V0, add_zero]
      rw [h1]; dsimp [w_end]; rw [map_smul, norm_smul, Real.norm_of_nonneg (div_pos hsq hyk_pos).le]
      rw [div_mul_eq_mul_div, div_le_iff₀ hyk_pos]; exact hrat_le
    have hstay_ts : ∀ t ∈ Set.Icc (-t_s) (0 : ℝ), (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * y i else Real.exp (2 * t) * y i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
      rw [hvec_q t, Metric.mem_closedBall, dist_zero_right]
      have hnorm_y : ‖y‖ ≤ ‖projU4 k (dropCoord k y)‖ + y k := by
        rw [← insertCoord_dropCoord k y]
        have hd_eq : dropCoord k y = projU4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy_v, add_zero]
        rw [hd_eq]; exact (norm_insertCoord_le k _ _).trans (by rw [abs_of_pos hyk_pos])
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have he : Real.exp (-2 * t) ≤ s_q / y k := (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans hexp_ts.le
      calc Real.exp (-2 * t) * ‖y‖ ≤ (s_q / y k) * (‖projU4 k (dropCoord k y)‖ + y k) :=
            mul_le_mul he hnorm_y (norm_nonneg _) (div_pos hsq hyk_pos).le
        _ = (s_q / y k) * ‖projU4 k (dropCoord k y)‖ + s_q := by field_simp [hyk_pos.ne']
        _ ≤ D.R_cap + s_q := by
            have h1 : (s_q / y k) * ‖projU4 k (dropCoord k y)‖ ≤ D.R_cap := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hyk_pos]; exact hrat_le
            linarith only [h1]
        _ ≤ r_q := by linarith only [D.hRcap_rq, hsq_lt, hrq]
    have hΦ0_ts := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
      hrq D.hφq'_ma D.hcb_q' hφq'_W₀ D.hφq'_X (by linarith only [hts_pos]) le_rfl hstay_ts
    have hΦstr_ts : ∀ t ∈ Set.Icc (-t_s) (0 : ℝ), D.Φ_str t (D.φ_q'.symm y) = D.φ_q'.symm (Real.exp (-2 * t) • y) := fun t ht => by
      have heq := flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        (by linarith only [hts_pos]) (by linarith only [hts_pos]) le_rfl (hΦ₀0 _) fun s hs => by
        refine ⟨(hΦ0_ts s ⟨hs.1.le, hs.2.le⟩).2, fun hk => ?_⟩
        rw [(hΦ0_ts s ⟨hs.1.le, hs.2.le⟩).1, hvec_q s] at hk
        obtain ⟨yK, hyK_ball, hzEq, hyK_gt, _⟩ := hKstr_ratio _ hk
        have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' (by simpa [hvec_q s] using hstay_ts s ⟨hs.1.le, hs.2.le⟩))
          (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
        have hkEq : Real.exp (-2 * s) * y k = yK k := congrArg (fun v : Euc5 => v k) hy_eq
        have he_lt : Real.exp (-2 * s) < s_q / y k := (Real.exp_lt_exp.mpr (by linarith only [hs.1])).trans_eq hexp_ts
        have hlt : Real.exp (-2 * s) * y k < s_q := by
          calc Real.exp (-2 * s) * y k < (s_q / y k) * y k := mul_lt_mul_of_pos_right he_lt hyk_pos
            _ = s_q := div_mul_cancel₀ _ hyk_pos.ne'
        linarith only [hkEq, hyK_gt, hlt]
      rw [heq t ht, (hΦ0_ts t ht).1, hvec_q t]
    have hStep_ts : D.Φ_str (-t_s) (D.φ_q'.symm y) = D.φ_q'.symm (insertCoord k (w_end, s_q)) := by
      rw [hΦstr_ts (-t_s) ⟨le_rfl, by linarith only [hts_pos]⟩, show -2 * (-t_s) = 2 * t_s by ring, hexp_ts]
      congr 1; rw [← insertCoord_dropCoord k ((s_q / y k) • y), map_smul]
      congr 1; change (s_q / y k) * y k = s_q; exact div_mul_cancel₀ _ hyk_pos.ne'
    obtain ⟨T_b, hTb_pos, hTb_W₀, hcase⟩ :=
      trace_backward_Ws_q_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
        hrq hsq hsq_lt hφq_ma hcb_q hφq_W₀ hφq_X D B hwend_cap hwend_V0 hwend_ne
    rcases hcase with ⟨w_0, hw₀_cap, hw₀_V0, hw₀_ne, h18_eq⟩ | ⟨w_p, hwp_sm, hwp_Une, hwp_eq⟩
    · -- Case A: `φ_q.symm y_18` (`F < min_{K_str} F`) → radial backward flow in `φ_q` to `S^s(q) \ γ₀` → `{F < a}`!
      let y_18 : Euc5 := γqMap k s_q (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))
      have hy18_split : y_18 = insertCoord k (expScale4 k (-(18 / 100 : ℝ)) w_0, s_q * Real.exp (36 / 100 : ℝ)) := by
        dsimp [y_18]; rw [γqMap_joinLastEuc]; congr 1; congr 1; ring
      have hy18_ball : y_18 ∈ Metric.ball (0 : Euc5) (r_q / 2) := by
        have h1 := (D.hγq_tgt_of_band D.hRcap_pos le_rfl (by norm_num) (by norm_num) (γqMap k s_q (joinLastEuc 4 (signFlip4 k D.su D.sv w_0, -(18 / 100 : ℝ))))
          ⟨_, ⟨⟨signFlip4 k D.su D.sv w_0, -(18 / 100 : ℝ)⟩, ⟨by
            have hcb : signFlip4 k D.su D.sv w_0 ∈ signFlip4 k D.su D.sv '' Metric.closedBall (0 : Euc4) D.R_cap :=
              ⟨w_0, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩
            rwa [D.hS4_cb] at hcb, ⟨le_rfl, le_rfl⟩⟩, rfl⟩, rfl⟩).1
        rw [Metric.mem_ball, dist_zero_right] at h1 ⊢
        rwa [← hS5_norm y_18, signFlip5_γqMap]
      have hy18_ne : y_18 ≠ 0 := fun h0 => by
        have hk := congrArg (fun v : Euc5 => v k) h0
        rw [hy18_split, insertCoord_apply_same] at hk
        exact (mul_pos hsq (Real.exp_pos _)).ne' hk
      have hy18_v : projV4 k (dropCoord k y_18) = 0 := by
        rw [hy18_split, dropCoord_insertCoord]; dsimp [expScale4]
        rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, hw₀_V0, smul_zero, smul_zero, add_zero]
      have hy18_gt0 : ∀ i : Fin 5, ¬ (i.1 < k.1 + 1) → y_18 i = 0 := fun i hi => by
        have hne : i ≠ k := fun h => hi (by subst h; exact Nat.lt_succ_self _)
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        have hge : k.1 ≤ j.1 := by
          by_contra hlt; push Not at hlt
          have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
          omega
        have hvj := congrArg (fun v : Euc4 => v j) hy18_v
        have hprojj : projV4 k (dropCoord k y_18) j = y_18 (k.succAbove j) := by rw [projV4_apply, if_neg (not_lt.mpr hge)]; rfl
        rwa [hprojj] at hvj
      have hy18_lt_K : ∀ z ∈ D.K_str, F (φ_q.symm y_18) < F z := fun z hz => by
        have hK_lo := B.hX₄_F_bounds.2.1 z hz
        rw [hφq_F y_18 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hy18_ball))]
        have hmq : morseQuad (k.1 + 1) 5 y_18 ≤ -(s_q ^ 2 * Real.exp (72 / 100)) := by
          rw [morseQuad_eq_sum_ite]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          simp only [Nat.lt_succ_self, ↓reduceIte]
          have hrest : ∑ i ∈ Finset.univ.erase k, (if i.1 < k.1 + 1 then -(y_18 i) ^ 2 else (y_18 i) ^ 2) ≤ 0 :=
            Finset.sum_nonpos fun i _ => by by_cases hi : i.1 < k.1 + 1; · simp [hi, sq_nonneg]; · simp [hi, hy18_gt0 i hi]
          have hyk : (y_18 k) ^ 2 = s_q ^ 2 * Real.exp (72 / 100) := by
            rw [hy18_split, insertCoord_apply_same, mul_pow, ← Real.exp_nat_mul]; congr 2; norm_num
          linarith only [hrest, hyk]
        linarith only [hK_lo, hmq, B.hRcap_bounds.2.1]
      have hn18_pos : 0 < ‖y_18‖ := norm_pos_iff.mpr hy18_ne
      have hn18_lt : ‖y_18‖ < 3 * r_q / 4 := by
        have : ‖y_18‖ < r_q / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hy18_ball
        linarith only [this, hrq]
      let t_18 : ℝ := (1 / 2 : ℝ) * Real.log ((3 * r_q / 4) / ‖y_18‖)
      have ht18_pos : 0 < t_18 := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hn18_pos).mpr hn18_lt))
      have hexp_18 : Real.exp (2 * t_18) = (3 * r_q / 4) / ‖y_18‖ := by
        rw [show 2 * t_18 = Real.log ((3 * r_q / 4) / ‖y_18‖) by dsimp [t_18]; ring, Real.exp_log (div_pos (by positivity) hn18_pos)]
      have hvec_18 : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 + 1 then Real.exp (-2 * t) * y_18 i else Real.exp (2 * t) * y_18 i : Euc5) = Real.exp (-2 * t) • y_18 := fun t => by
        ext i; by_cases hi : i.1 < k.1 + 1; · simp [hi]; · simp [hi, hy18_gt0 i hi]
      have hstay_18 : ∀ t ∈ Set.Icc (-t_18) (0 : ℝ), (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 + 1 then Real.exp (-2 * t) * y_18 i else Real.exp (2 * t) * y_18 i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
        rw [hvec_18 t, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have he : Real.exp (-2 * t) ≤ (3 * r_q / 4) / ‖y_18‖ := (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans hexp_18.le
        calc Real.exp (-2 * t) * ‖y_18‖ ≤ ((3 * r_q / 4) / ‖y_18‖) * ‖y_18‖ := mul_le_mul_of_nonneg_right he hn18_pos.le
          _ = 3 * r_q / 4 := div_mul_cancel₀ _ hn18_pos.ne'
          _ ≤ r_q := by linarith only [hrq]
      have hΦ0_18 := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
        hrq hφq_ma hcb_q hφq_W₀ hφq_X (by linarith only [ht18_pos]) le_rfl hstay_18
      have hΦstr_18 : ∀ t ∈ Set.Icc (-t_18) (0 : ℝ), D.Φ_str t (φ_q.symm y_18) = Φ₀ t (φ_q.symm y_18) :=
        flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
          D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
          (by linarith only [ht18_pos]) (by linarith only [ht18_pos]) le_rfl (hΦ₀0 _) fun s hs =>
          ⟨(hΦ0_18 s ⟨hs.1.le, hs.2.le⟩).2, fun hk => by
            have hle := flow_mono_F_5d hF hXcut₀_eq hX_nn hΦ₀_curve hs.2.le (fun u hu => (hΦ0_18 u ⟨hs.1.le.trans hu.1, hu.2⟩).2)
            rw [hΦ₀0] at hle; linarith only [hle, hy18_lt_K _ hk]⟩
      let y_18S : Euc5 := Real.exp (2 * t_18) • y_18
      have hy18S_sph : y_18S ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4) := by
        rw [Metric.mem_sphere, dist_zero_right]; dsimp [y_18S]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_18, div_mul_cancel₀ _ hn18_pos.ne']
      have hy18S_v : projV4 k (dropCoord k y_18S) = 0 := by dsimp [y_18S]; rw [map_smul, map_smul, hy18_v, smul_zero]
      have hy18S_notγ : ¬ (dropCoord k y_18S = 0 ∧ 0 < y_18S k) := fun ⟨hd, _⟩ => by
        dsimp [y_18S] at hd; rw [map_smul] at hd
        have hd0 := (smul_eq_zero.mp hd).resolve_left (Real.exp_pos _).ne'
        rw [hy18_split, dropCoord_insertCoord] at hd0
        have h1 : w_0 = 0 := by
          have := congrArg (expScale4 k (18 / 100 : ℝ)) hd0
          rw [expScale4_add, show (18 / 100 : ℝ) + -(18 / 100 : ℝ) = 0 by ring, expScale4_zero,
            show expScale4 k (18 / 100 : ℝ) 0 = 0 by simp [expScale4]] at this
          exact this
        exact hw₀_ne h1
      obtain ⟨T_S, hTS_pos, hTS_W₀, hTS_Fa⟩ := hSs_q_str y_18S hy18S_sph hy18S_v hy18S_notγ
      have hStep_18 : D.Φ_str (-(t_s + T_b)) (D.φ_q'.symm y) = φ_q.symm y_18 := by
        rw [show -(t_s + T_b) = (-T_b) + (-t_s) by ring, ← D.hΦs_add, hStep_ts]; exact h18_eq
      have hStep_18S : D.Φ_str (-(t_s + T_b + t_18)) (D.φ_q'.symm y) = φ_q.symm y_18S := by
        rw [show -(t_s + T_b + t_18) = (-t_18) + (-(t_s + T_b)) by ring, ← D.hΦs_add, hStep_18,
          hΦstr_18 (-t_18) ⟨le_rfl, by linarith only [ht18_pos]⟩, (hΦ0_18 (-t_18) ⟨le_rfl, by linarith only [ht18_pos]⟩).1,
          hvec_18 (-t_18), show -2 * (-t_18) = 2 * t_18 by ring]
      refine ⟨t_s + T_b + t_18 + T_S, by linarith only [hts_pos, hTb_pos, ht18_pos, hTS_pos], fun t ht => ?_, ?_⟩
      · by_cases c1 : -t_s ≤ t
        · rw [hΦstr_ts t ⟨c1, ht.2⟩]; exact hφq'_W₀ ⟨_, by simpa [hvec_q t] using hstay_ts t ⟨c1, ht.2⟩, rfl⟩
        · by_cases c2 : -(t_s + T_b) ≤ t
          · rw [show t = (t + t_s) + (-t_s) by ring, ← D.hΦs_add, hStep_ts]
            exact hTb_W₀ (t + t_s) ⟨by linarith only [c2], by linarith only [c1]⟩
          · by_cases c3 : -(t_s + T_b + t_18) ≤ t
            · rw [show t = (t + (t_s + T_b)) + (-(t_s + T_b)) by ring, ← D.hΦs_add, hStep_18,
                hΦstr_18 _ ⟨by linarith only [c3], by linarith only [c2]⟩]
              exact (hΦ0_18 _ ⟨by linarith only [c3], by linarith only [c2]⟩).2
            · rw [show t = (t + (t_s + T_b + t_18)) + (-(t_s + T_b + t_18)) by ring, ← D.hΦs_add, hStep_18S]
              exact hTS_W₀ _ ⟨by linarith only [ht.1], by linarith only [c3]⟩
      · rw [show -(t_s + T_b + t_18 + T_S) = (-T_S) + (-(t_s + T_b + t_18)) by ring, ← D.hΦs_add, hStep_18S]; exact hTS_Fa
    · -- Case B: `φ_p.symm (insertCoord k (w_p, s_p))` with `projU4 k w_p ≠ 0` → flow backward in `φ_p` into `U_sp` → `{F < a}`!
      let u_p := projU4 k w_p
      have hup_pos : 0 < ‖u_p‖ := norm_pos_iff.mpr hwp_Une
      have hup_lt : ‖u_p‖ < 3 * r_p / 4 := by
        have h1 := (norm_projU4_le k w_p).trans hwp_sm.1.le; linarith only [h1, hrp]
      let t_u : ℝ := (1 / 2 : ℝ) * Real.log ((3 * r_p / 4) / ‖u_p‖)
      have htu_pos : 0 < t_u := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hup_pos).mpr hup_lt))
      have hexp_tu : Real.exp (2 * t_u) = (3 * r_p / 4) / ‖u_p‖ := by
        rw [show 2 * t_u = Real.log ((3 * r_p / 4) / ‖u_p‖) by dsimp [t_u]; ring, Real.exp_log (div_pos (by positivity) hup_pos)]
      let g_p : ℝ → Euc5 := fun t => insertCoord k (expScale4 k t w_p, Real.exp (2 * t) * s_p)
      have hgp_eq : ∀ t, g_p t = WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 then Real.exp (-2 * t) * insertCoord k (w_p, s_p) i else Real.exp (2 * t) * insertCoord k (w_p, s_p) i := fun t => by
        ext i
        by_cases hik : i = k
        · subst hik; simp [g_p, insertCoord_apply_same, lt_irrefl]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          dsimp [g_p]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
          by_cases hlt : j.1 < k.1
          · have hj1 : (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; exact hlt
            simp [hj1, expScale4, projU4, projV4, hlt, not_le.mpr hlt]
          · have hj1 : ¬ (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1); omega
            simp [hj1, expScale4, projU4, projV4, hlt, not_lt.mp hlt]
      have hgp_cb : ∀ t ∈ Set.Icc (-t_u) (0 : ℝ), g_p t ∈ Metric.closedBall (0 : Euc5) (7 * r_p / 8) := fun t ht => by
        rw [Metric.mem_closedBall, dist_zero_right]; dsimp [g_p]
        have hu : ‖projU4 k (expScale4 k t w_p)‖ ≤ 3 * r_p / 4 := by
          dsimp [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero,
            norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have he : Real.exp (-2 * t) ≤ (3 * r_p / 4) / ‖u_p‖ := (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans hexp_tu.le
          calc Real.exp (-2 * t) * ‖u_p‖ ≤ ((3 * r_p / 4) / ‖u_p‖) * ‖u_p‖ := mul_le_mul_of_nonneg_right he hup_pos.le
            _ = 3 * r_p / 4 := div_mul_cancel₀ _ hup_pos.ne'
        have hv : ‖projV4 k (expScale4 k t w_p)‖ ≤ s_p := by
          dsimp [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add,
            norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          calc Real.exp (2 * t) * ‖projV4 k w_p‖ ≤ 1 * s_p :=
                mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [ht.2])) ((norm_projV4_le k w_p).trans hwp_sm.2.le) (norm_nonneg _) zero_le_one
            _ = s_p := one_mul _
        have hw_norm : ‖expScale4 k t w_p‖ ≤ 3 * r_p / 4 + s_p := by
          have hsq' := norm_sq_add_projU4_projV4 k (expScale4 k t w_p)
          nlinarith only [hsq', hu, hv, norm_nonneg (expScale4 k t w_p), norm_nonneg (projU4 k _), norm_nonneg (projV4 k _), hsp, hrp]
        have hzk : |Real.exp (2 * t) * s_p| ≤ s_p := by
          rw [abs_of_pos (mul_pos (Real.exp_pos _) hsp)]
          exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [ht.2])) hsp.le).trans (by rw [one_mul])
        exact (norm_insertCoord_le k _ _).trans (by linarith only [hw_norm, hzk, hsp_lt, hrp])
      have hφp_Xstr : ∀ z ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p D.X_str.toFun z = morseGrad2 k.1 z := fun z hz => by
        have hnotK : φ_p.symm z ∉ D.K_str := fun hk =>
          Set.disjoint_left.mp hφpq_disj ⟨z, hz, rfl⟩
            (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) (D.hKstr_ball hk))
        have hEq : chartVec φ_p D.X_str.toFun z = chartVec φ_p X.toFun z := by dsimp only [chartVec]; rw [D.hXstr_out _ hnotK]
        rw [hEq, hφp_X z hz]
      have hΦstr_gp : ∀ t ∈ Set.Icc (-t_u) (0 : ℝ), D.Φ_str t (φ_p.symm (insertCoord k (w_p, s_p))) = φ_p.symm (g_p t) ∧
          D.Φ_str t (φ_p.symm (insertCoord k (w_p, s_p))) ∈ W₀ := fun t ht => by
        have hf := flow_morseGrad2_chart_5d D.hXstrcut_eq D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
          hrp hφp_ma hcb_p hφp_W₀ hφp_Xstr (by linarith only [htu_pos]) le_rfl
          (fun s hs => by rw [← hgp_eq s]; exact Metric.closedBall_subset_closedBall (by linarith only [hrp]) (hgp_cb s hs)) t ht
        simpa [hgp_eq t] using hf
      have hgpu_U : ‖projU4 k (dropCoord k (g_p (-t_u)))‖ = 3 * r_p / 4 := by
        dsimp [g_p]; rw [dropCoord_insertCoord]; dsimp [expScale4]
        rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, show -2 * (-t_u) = 2 * t_u by ring, hexp_tu, div_mul_cancel₀ _ hup_pos.ne']
      have hgpu_V : ‖projV4 k (dropCoord k (g_p (-t_u)))‖ ≤ s_p := by
        dsimp [g_p]; rw [dropCoord_insertCoord]; dsimp [expScale4]
        rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (2 * (-t_u)) * ‖projV4 k w_p‖ ≤ 1 * s_p :=
              mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [htu_pos])) ((norm_projV4_le k w_p).trans hwp_sm.2.le) (norm_nonneg _) zero_le_one
          _ = s_p := one_mul _
      have hgpu_k : |g_p (-t_u) k| ≤ s_p := by
        dsimp [g_p]; rw [insertCoord_apply_same, abs_of_pos (mul_pos (Real.exp_pos _) hsp)]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [htu_pos])) hsp.le).trans (by rw [one_mul])
      obtain ⟨T_p, hTp_pos, hTp_W₀, hTp_Fa⟩ :=
        hU_sp_transit (g_p (-t_u)) (hgp_cb (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩) hgpu_U hgpu_V hgpu_k
      have hFp_lt_K : ∀ z ∈ D.K_str, F (φ_p.symm (g_p (-t_u))) < F z := fun z hz => by
        have hK_lo := B.hX₄_F_bounds.2.1 z hz
        rw [hφp_F _ (Metric.closedBall_subset_closedBall (by linarith only [hrp]) (hgp_cb (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩))]
        have hmq_le : morseQuad k.1 5 (g_p (-t_u)) ≤ r_p ^ 2 := by
          have h1 : morseQuad k.1 5 (g_p (-t_u)) ≤ ‖g_p (-t_u)‖ ^ 2 := by
            rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> nlinarith only [sq_nonneg (g_p (-t_u) i)]
          have h2 : ‖g_p (-t_u)‖ ≤ 7 * r_p / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hgp_cb (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩
          nlinarith only [h1, h2, norm_nonneg (g_p (-t_u)), hrp]
        have hexp64 : Real.exp (64 / 100 : ℝ) < 2 := by
          have h1 := Real.exp_bound (x := (64 / 100 : ℝ)) (by norm_num) (n := 4) (by norm_num)
          rw [abs_le] at h1; norm_num [Finset.sum_range_succ, Nat.factorial] at h1; linarith only [h1.2]
        have hsq2 : s_q ^ 2 * Real.exp (64 / 100) < 2 * (r_q / 5) ^ 2 := by nlinarith only [hexp64, hsq, hsq_lt]
        nlinarith only [hK_lo, hmq_le, hFpq_lt, hsq2, D.hRcap_rq, D.hRcap_pos, hrq]
      have hΦstr_Tp : ∀ t ∈ Set.Icc (-T_p) (0 : ℝ), D.Φ_str t (φ_p.symm (g_p (-t_u))) = Φ₀ t (φ_p.symm (g_p (-t_u))) :=
        flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
          D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
          (by linarith only [hTp_pos]) (by linarith only [hTp_pos]) le_rfl (hΦ₀0 _) fun s hs =>
          ⟨hTp_W₀ s ⟨hs.1.le, hs.2.le⟩, fun hk => by
            have hle := flow_mono_F_5d hF hXcut₀_eq hX_nn hΦ₀_curve hs.2.le (fun u hu => hTp_W₀ u ⟨hs.1.le.trans hu.1, hu.2⟩)
            rw [hΦ₀0] at hle; linarith only [hle, hFp_lt_K _ hk]⟩
      have hStep_p : D.Φ_str (-(t_s + T_b)) (D.φ_q'.symm y) = φ_p.symm (insertCoord k (w_p, s_p)) := by
        rw [show -(t_s + T_b) = (-T_b) + (-t_s) by ring, ← D.hΦs_add, hStep_ts]; exact hwp_eq
      have hStep_gp : D.Φ_str (-(t_s + T_b + t_u)) (D.φ_q'.symm y) = φ_p.symm (g_p (-t_u)) := by
        rw [show -(t_s + T_b + t_u) = (-t_u) + (-(t_s + T_b)) by ring, ← D.hΦs_add, hStep_p]
        exact (hΦstr_gp (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩).1
      refine ⟨t_s + T_b + t_u + T_p, by linarith only [hts_pos, hTb_pos, htu_pos, hTp_pos], fun t ht => ?_, ?_⟩
      · by_cases c1 : -t_s ≤ t
        · rw [hΦstr_ts t ⟨c1, ht.2⟩]; exact hφq'_W₀ ⟨_, by simpa [hvec_q t] using hstay_ts t ⟨c1, ht.2⟩, rfl⟩
        · by_cases c2 : -(t_s + T_b) ≤ t
          · rw [show t = (t + t_s) + (-t_s) by ring, ← D.hΦs_add, hStep_ts]
            exact hTb_W₀ (t + t_s) ⟨by linarith only [c2], by linarith only [c1]⟩
          · by_cases c3 : -(t_s + T_b + t_u) ≤ t
            · rw [show t = (t + (t_s + T_b)) + (-(t_s + T_b)) by ring, ← D.hΦs_add, hStep_p]
              exact (hΦstr_gp _ ⟨by linarith only [c3], by linarith only [c2]⟩).2
            · rw [show t = (t + (t_s + T_b + t_u)) + (-(t_s + T_b + t_u)) by ring, ← D.hΦs_add, hStep_gp,
                hΦstr_Tp _ ⟨by linarith only [ht.1], by linarith only [c3]⟩]
              exact hTp_W₀ _ ⟨by linarith only [ht.1], by linarith only [c3]⟩
      · rw [show -(t_s + T_b + t_u + T_p) = (-T_p) + (-(t_s + T_b + t_u)) by ring, ← D.hΦs_add, hStep_gp,
          hΦstr_Tp (-T_p) ⟨le_rfl, by linarith only [hTp_pos]⟩]; exact hTp_Fa

/-- Closed-form flow of `modelMorseVF k` inside `ψ_ch`: from lateral exit face of `B_mod`
(`cancelVSq k y₁ = (5ρ/4)²` forward, or `cancelUSq k y_in = (5ρ/4)²` backward), carries the orbit
under `Φ_cancel` inside `ψ_ch.source` directly to the outer shell `{‖v‖ = R_out} ∪ {x_k = -(1+3δ/4)}`
(forward) or `{‖u‖ = R_out} ∪ {x_k = 1+3δ/4}` (backward), without ever entering `K_box`! -/
private lemma modelMorseVF_exit_lateral_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X_cancel X_cut : SmoothVectorField 5 M} {W₀ : Set M}
    (hXcut_eq : ∀ x ∈ W₀, X_cut.toFun x = X_cancel.toFun x)
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_sm : Continuous (Function.uncurry Φ))
    (hΦ_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {k : Fin 5} {R_ch δ_x δ_box R_out ρ : ℝ}
    (hRch : 0 < R_ch) (hδbox : 0 < δ_box) (hδle : δ_box ≤ δ_x)
    (hRout : 0 < R_out) (hRout_lt : 2 * R_out < R_ch)
    (hρ : 0 < ρ) (hρ_lt : 2 * ρ < R_out)
    {ψ_ch : OpenPartialHomeomorph M Euc5}
    (hψ_ma : ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hψ_tgt : ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x})
    (hψ_W₀ : ψ_ch.source ⊆ W₀)
    (hψ_X : ∀ y ∈ ψ_ch.target, chartVec ψ_ch X_cancel.toFun y = modelCancelVF k δ_box ρ y) :
    (∀ y₁ : Euc5, cancelUSq k y₁ ≤ (5 * ρ / 4) ^ 2 → cancelVSq k y₁ = (5 * ρ / 4) ^ 2 → |y₁ k| ≤ 1 + 3 * δ_box / 4 →
      ∃ t_e ≥ 0, (∀ s ∈ Set.Icc (0 : ℝ) t_e, Φ s (ψ_ch.symm y₁) ∈ W₀) ∧
        ∃ y_e : Euc5, y_e ∈ ψ_ch.target ∧ Φ t_e (ψ_ch.symm y₁) = ψ_ch.symm y_e ∧
          ‖projU4 k (dropCoord k y_e)‖ ≤ 5 * ρ / 4 ∧
          ((y_e k = -(1 + 3 * δ_box / 4) ∧ ‖projV4 k (dropCoord k y_e)‖ ≤ R_out) ∨
            (‖projV4 k (dropCoord k y_e)‖ = R_out ∧ |y_e k| ≤ 1 + 3 * δ_box / 4))) ∧
    (∀ y_in : Euc5, cancelUSq k y_in = (5 * ρ / 4) ^ 2 → cancelVSq k y_in ≤ (5 * ρ / 4) ^ 2 → |y_in k| ≤ 1 + 3 * δ_box / 4 →
      ∃ t_e ≤ 0, (∀ s ∈ Set.Icc t_e (0 : ℝ), Φ s (ψ_ch.symm y_in) ∈ W₀) ∧
        ∃ y_e : Euc5, y_e ∈ ψ_ch.target ∧ Φ t_e (ψ_ch.symm y_in) = ψ_ch.symm y_e ∧
          ‖projV4 k (dropCoord k y_e)‖ ≤ 5 * ρ / 4 ∧
          ((y_e k = 1 + 3 * δ_box / 4 ∧ ‖projU4 k (dropCoord k y_e)‖ ≤ R_out) ∨
            (‖projU4 k (dropCoord k y_e)‖ = R_out ∧ |y_e k| ≤ 1 + 3 * δ_box / 4))) := by
  -- Helper: given an explicit curve `γ : ℝ → Euc5` solving `γ' = modelMorseVF k γ` outside `B_ρ` inside `ψ_ch.target`,
  -- `Φ t (ψ_ch.symm (γ 0)) = ψ_ch.symm (γ t)`!
  have hflow_morse : ∀ (γ : ℝ → Euc5) (a_t b_t : ℝ), a_t ≤ 0 → 0 ≤ b_t →
      (∀ t ∈ Set.Icc a_t b_t, γ t ∈ ψ_ch.target) →
      (∀ t ∈ Set.Icc a_t b_t, ρ ^ 2 ≤ cancelUSq k (γ t) ∨ ρ ^ 2 ≤ cancelVSq k (γ t)) →
      (∀ t ∈ Set.Icc a_t b_t, HasDerivAt γ (modelMorseVF k (γ t)) t) →
      ∀ t ∈ Set.Icc a_t b_t, Φ t (ψ_ch.symm (γ 0)) = ψ_ch.symm (γ t) ∧ Φ t (ψ_ch.symm (γ 0)) ∈ W₀ := by
    intro γ a_t b_t ha hb htgt hout hd
    have hγ_cont : ContinuousOn γ (Set.Icc a_t b_t) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
    have hc_cont : ContinuousOn (fun t => ψ_ch.symm (γ t)) (Set.Icc a_t b_t) :=
      ψ_ch.continuousOn_symm.comp hγ_cont htgt
    have hc_ic : X_cut.IsIntegralCurve (fun t => ψ_ch.symm (γ t)) (Set.Ioo a_t b_t) := by
      refine ⟨hc_cont.mono Set.Ioo_subset_Icc_self, fun t ht e he hmem => ?_⟩
      have htI : t ∈ Set.Icc a_t b_t := ⟨ht.1.le, ht.2.le⟩
      have hψ_cd := contMDiffOn_symm_of_mem_maximalAtlas hψ_ma
      have he_cd := contMDiffOn_of_mem_maximalAtlas he
      have htrans_cd : ContDiffAt ℝ ∞ (e ∘ ψ_ch.symm) (γ t) :=
        ((he_cd.contMDiffAt (e.open_source.mem_nhds hmem)).comp (γ t)
          (hψ_cd.contMDiffAt (ψ_ch.open_target.mem_nhds (htgt t htI)))).contDiffAt
      have hd_comp := (htrans_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t htI)
      have hvec : fderiv ℝ (e ∘ ψ_ch.symm) (γ t) (modelMorseVF k (γ t)) = chartVec e X_cut.toFun (e (ψ_ch.symm (γ t))) := by
        have hm_eq : modelMorseVF k (γ t) = chartVec ψ_ch X_cancel.toFun (γ t) := by
          rw [hψ_X (γ t) (htgt t htI)]
          rcases hout t htI with hu | hv
          · exact (modelCancelVF_eq_modelMorseVF_outside hδbox hρ (Or.inl hu)).symm
          · exact (modelCancelVF_eq_modelMorseVF_outside hδbox hρ (Or.inr (Or.inl hv))).symm
        rw [hm_eq]; dsimp only [chartVec]
        rw [e.left_inv hmem, hXcut_eq _ (hψ_W₀ (ψ_ch.map_target (htgt t htI)))]
        have h1 := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) (γ t)
          (f := ψ_ch.symm) (g := e)
          ((he_cd.contMDiffAt (e.open_source.mem_nhds hmem)).mdifferentiableAt (by simp))
          ((hψ_cd.contMDiffAt (ψ_ch.open_target.mem_nhds (htgt t htI))).mdifferentiableAt (by simp))
        have hmf : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ ψ_ch.symm) (γ t) = fderiv ℝ (e ∘ ψ_ch.symm) (γ t) := mfderiv_model_eq_fderiv _ _
        rw [← hmf, h1, ContinuousLinearMap.comp_apply]
        have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) (ψ_ch.symm (γ t))
          (f := ψ_ch) (g := ψ_ch.symm)
          (by rw [ψ_ch.right_inv (htgt t htI)]; exact (hψ_cd.contMDiffAt (ψ_ch.open_target.mem_nhds (htgt t htI))).mdifferentiableAt (by simp))
          (((contMDiffOn_of_mem_maximalAtlas hψ_ma).contMDiffAt (ψ_ch.open_source.mem_nhds (ψ_ch.map_target (htgt t htI)))).mdifferentiableAt (by simp))
        rw [ψ_ch.right_inv (htgt t htI)] at hcomp2
        have hev : (ψ_ch.symm ∘ ψ_ch) =ᶠ[𝓝 (ψ_ch.symm (γ t))] id :=
          Filter.eventually_of_mem (ψ_ch.open_source.mem_nhds (ψ_ch.map_target (htgt t htI))) fun z hz => ψ_ch.left_inv hz
        have hid : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (ψ_ch.symm ∘ ψ_ch) (ψ_ch.symm (γ t)) = ContinuousLinearMap.id ℝ _ := by
          rw [hev.mfderiv_eq, mfderiv_id]
        rw [hid] at hcomp2
        rw [(congrArg (fun L => L (X_cancel.toFun (ψ_ch.symm (γ t)))) hcomp2).symm]
      simpa [Function.comp_def, hvec] using hd_comp
    rcases eq_or_lt_of_le (ha.trans hb) with h0 | hlt
    · intro t ht; have : t = 0 := le_antisymm (ht.2.trans (by linarith only [ha, hb, h0])) ((by linarith only [ha, hb, h0] : 0 ≤ a_t).trans ht.1)
      subst this; exact ⟨hΦ0 _, hψ_W₀ (ψ_ch.map_target (htgt 0 ht))⟩
    · have hflow := flow_eq_of_isIntegralCurve_Icc hΦ0 hΦ_add hΦ_sm hΦ_curve hlt hc_cont hc_ic
        (t_start := 0) (x := ψ_ch.symm (γ a_t)) (by rw [hΦ0])
      have h0eq : Φ (-a_t) (ψ_ch.symm (γ a_t)) = ψ_ch.symm (γ 0) := by
        have := hflow 0 ⟨ha, hb⟩; rwa [zero_add, zero_sub] at this
      have hBa : Φ a_t (ψ_ch.symm (γ 0)) = ψ_ch.symm (γ a_t) := by rw [← h0eq, hΦ_add, add_neg_cancel, hΦ0]
      intro t ht
      have hEq : Φ t (ψ_ch.symm (γ 0)) = ψ_ch.symm (γ t) := by
        calc Φ t (ψ_ch.symm (γ 0)) = Φ ((t - a_t) + a_t) (ψ_ch.symm (γ 0)) := by congr 1; ring
          _ = Φ (t - a_t) (Φ a_t (ψ_ch.symm (γ 0))) := (hΦ_add _ _ _).symm
          _ = Φ (t - a_t) (ψ_ch.symm (γ a_t)) := by rw [hBa]
          _ = ψ_ch.symm (γ t) := by have := hflow t ht; rwa [zero_add] at this
      exact ⟨hEq, hEq ▸ hψ_W₀ (ψ_ch.map_target (htgt t ht))⟩
  -- Explicit 1D logistic flow `rk x₀ t = ((1 + x₀) e^{2t} - (1 - x₀)) / ((1 + x₀) e^{2t} + (1 - x₀))` solving `x' = 1 - x²`!
  let rk : ℝ → ℝ → ℝ := fun x₀ t =>
    ((1 + x₀) * Real.exp (2 * t) - (1 - x₀)) / ((1 + x₀) * Real.exp (2 * t) + (1 - x₀))
  have hrk_0 : ∀ x₀, rk x₀ 0 = x₀ := fun x₀ => by dsimp [rk]; rw [mul_zero, Real.exp_zero, mul_one]; ring
  have hrk_deriv : ∀ x₀ t, (1 + x₀) * Real.exp (2 * t) + (1 - x₀) ≠ 0 →
      HasDerivAt (rk x₀) (1 - (rk x₀ t) ^ 2) t := fun x₀ t hden => by
    have he : HasDerivAt (fun s => (1 + x₀) * Real.exp (2 * s)) (2 * (1 + x₀) * Real.exp (2 * t)) t := by
      have h1 := ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul (1 + x₀)
      convert h1 using 1; ring
    have hd := (he.sub_const (1 - x₀)).div (he.add_const (1 - x₀)) hden
    convert hd using 1; dsimp [rk]; field_simp [hden]; ring
  have hmk_deriv : ∀ (y₀ : Euc5) (t : ℝ), (1 + y₀ k) * Real.exp (2 * t) + (1 - y₀ k) ≠ 0 →
      HasDerivAt (fun s => insertCoord k (expScale4 k s (dropCoord k y₀), rk (y₀ k) s))
        (modelMorseVF k (insertCoord k (expScale4 k t (dropCoord k y₀), rk (y₀ k) t))) t := fun y₀ t hden => by
    have hw_d : HasDerivAt (fun s => expScale4 k s (dropCoord k y₀))
        ((-2 : ℝ) • projU4 k (expScale4 k t (dropCoord k y₀)) + (2 : ℝ) • projV4 k (expScale4 k t (dropCoord k y₀))) t := by
      have hu : HasDerivAt (fun s => Real.exp (-2 * s) • projU4 k (dropCoord k y₀))
          ((-2 * Real.exp (-2 * t)) • projU4 k (dropCoord k y₀)) t := by
        have h1 := ((Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2))).smul_const (projU4 k (dropCoord k y₀))
        convert h1 using 1; congr 1; ring
      have hv : HasDerivAt (fun s => Real.exp (2 * s) • projV4 k (dropCoord k y₀))
          ((2 * Real.exp (2 * t)) • projV4 k (dropCoord k y₀)) t := by
        have h1 := ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).smul_const (projV4 k (dropCoord k y₀))
        convert h1 using 1; congr 1; ring
      have hsum := hu.add hv
      convert hsum using 1
      dsimp [expScale4]; rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        projU4_projU4, projU4_projV4, projV4_projU4, projV4_projV4, smul_zero, smul_zero, add_zero, zero_add,
        smul_smul, smul_smul]
    have hcomp := (insertCoord k).hasFDerivAt.comp_hasDerivAt t (hw_d.prodMk (hrk_deriv (y₀ k) t hden))
    convert hcomp using 1
    ext i; by_cases hik : i = k
    · subst hik; simp [modelMorseVF, insertCoord_apply_same, lt_irrefl]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      dsimp [modelMorseVF]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
      by_cases hlt : j.1 < k.1
      · have hj1 : (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; exact hlt
        simp [hj1, projU4, projV4, hlt, not_le.mpr hlt]
      · have hj1 : ¬ (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1); omega
        have hjne : k.succAbove j ≠ k := k.succAbove_ne j
        simp [hj1, hjne, projU4, projV4, hlt, not_lt.mp hlt]
  have hnorm_drop : ∀ (w : Euc4) (u_b v_b : ℝ), ‖projU4 k w‖ ≤ u_b → ‖projV4 k w‖ ≤ v_b → 0 ≤ u_b → 0 ≤ v_b →
      u_b + v_b < R_ch → ‖w‖ < R_ch := fun w u_b v_b hu hv hub hvb hlt => by
    have hsq' := norm_sq_add_projU4_projV4 k w
    have hle : ‖w‖ ≤ u_b + v_b := by nlinarith only [hsq', hu, hv, norm_nonneg w, norm_nonneg (projU4 k w), norm_nonneg (projV4 k w), hub, hvb]
    linarith only [hle, hlt]
  constructor
  · -- **Forward lateral exit** (`cancelVSq k y₁ = (5ρ/4)²`):
    intro y₁ hu₁ hv₁ hk₁
    let x₀ : ℝ := y₁ k
    let L : ℝ := 1 + 3 * δ_box / 4
    have hL_gt1 : 1 < L := by dsimp [L]; linarith only [hδbox]
    have hL_lt : L < 1 + δ_x := by dsimp [L]; linarith only [hδbox, hδle]
    have hv1_norm : ‖projV4 k (dropCoord k y₁)‖ = 5 * ρ / 4 := by
      have h1 : cancelVSq k y₁ = ‖projV4 k (dropCoord k y₁)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y₁) (y₁ k)
      rw [h1] at hv₁; nlinarith only [hv₁, norm_nonneg (projV4 k (dropCoord k y₁)), hρ]
    have hu1_norm : ‖projU4 k (dropCoord k y₁)‖ ≤ 5 * ρ / 4 := by
      have h1 : cancelUSq k y₁ = ‖projU4 k (dropCoord k y₁)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y₁) (y₁ k)
      rw [h1] at hu₁; nlinarith only [hu₁, norm_nonneg (projU4 k (dropCoord k y₁)), hρ]
    let t_grow : ℝ := (1 / 2 : ℝ) * Real.log (R_out / (5 * ρ / 4))
    have htg_pos : 0 < t_grow := mul_pos (by norm_num) (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith only [hρ, hρ_lt])))
    have hexp_tg : Real.exp (2 * t_grow) = R_out / (5 * ρ / 4) := by
      rw [show 2 * t_grow = Real.log (R_out / (5 * ρ / 4)) by dsimp [t_grow]; ring, Real.exp_log (div_pos hRout (by positivity))]
    let t_e : ℝ :=
      if h : x₀ < -1 then min t_grow ((1 / 2 : ℝ) * Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1))))
      else t_grow
    have hte_nn : 0 ≤ t_e := by
      dsimp [t_e]; split_ifs with h
      · refine le_min htg_pos.le (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (mul_pos (by linarith only [h]) (by linarith only [hL_gt1]))).mpr ?_)))
        have hlo : -L ≤ x₀ := (abs_le.mp hk₁).1
        nlinarith only [hlo, h, hL_gt1]
      · exact htg_pos.le
    have hte_le_tg : t_e ≤ t_grow := by dsimp [t_e]; split_ifs; · exact min_le_left _ _; · exact le_rfl
    have hden_pos : ∀ s ∈ Set.Icc (0 : ℝ) t_e, 0 < (1 + x₀) * Real.exp (2 * s) + (1 - x₀) := fun s hs => by
      by_cases h : x₀ < -1
      · have hle_log : s ≤ (1 / 2 : ℝ) * Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1))) :=
          hs.2.trans (by dsimp [t_e]; rw [dif_pos h]; exact min_le_right _ _)
        have hrat_pos : 0 < ((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)) :=
          div_pos (mul_pos (by linarith only [h]) (by linarith only [hL_gt1])) (mul_pos (by linarith only [h]) (by linarith only [hL_gt1]))
        have he_le : Real.exp (2 * s) ≤ ((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)) := by
          calc Real.exp (2 * s) ≤ Real.exp (Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)))) :=
                Real.exp_le_exp.mpr (by linarith only [hle_log])
            _ = _ := Real.exp_log hrat_pos
        have hmul : (-(1 + x₀)) * Real.exp (2 * s) ≤ (1 - x₀) * ((L - 1) / (L + 1)) := by
          have h1 := mul_le_mul_of_nonneg_left he_le (show 0 ≤ -(1 + x₀) by linarith only [h])
          convert h1 using 1; field_simp [(show -(1 + x₀) ≠ 0 by linarith only [h]), (show L + 1 ≠ 0 by linarith only [hL_gt1])]
        have hfrac : (L - 1) / (L + 1) < 1 := (div_lt_one (by linarith only [hL_gt1])).mpr (by linarith only [hL_gt1])
        nlinarith only [hmul, hfrac, h]
      · push Not at h
        by_cases h1 : x₀ ≤ 1
        · have he1 : 0 < Real.exp (2 * s) := Real.exp_pos _
          by_cases heq : x₀ = -1
          · rw [heq]; norm_num
          · nlinarith only [h, h1, heq, he1]
        · push Not at h1
          have he1 : 1 ≤ Real.exp (2 * s) := Real.one_le_exp (by linarith only [hs.1])
          nlinarith only [h1, he1]
    have hrk_bd : ∀ s ∈ Set.Icc (0 : ℝ) t_e, |rk x₀ s| ≤ L := fun s hs => by
      have hd := hden_pos s hs
      rw [abs_le]; dsimp [rk]
      rw [le_div_iff₀ hd, div_le_iff₀ hd]
      have he1 : 1 ≤ Real.exp (2 * s) := Real.one_le_exp (by linarith only [hs.1])
      have hlo : -L ≤ x₀ := (abs_le.mp hk₁).1
      have hhi : x₀ ≤ L := (abs_le.mp hk₁).2
      constructor
      · by_cases h : x₀ < -1
        · have hle_log : s ≤ (1 / 2 : ℝ) * Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1))) :=
            hs.2.trans (by dsimp [t_e]; rw [dif_pos h]; exact min_le_right _ _)
          have hrat_pos : 0 < ((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)) :=
            div_pos (mul_pos (by linarith only [h]) (by linarith only [hL_gt1])) (mul_pos (by linarith only [h]) (by linarith only [hL_gt1]))
          have he_le : Real.exp (2 * s) ≤ ((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)) :=
            (Real.exp_le_exp.mpr (by linarith only [hle_log])).trans (Real.exp_log hrat_pos).le
          have h1 := (le_div_iff₀ (mul_pos (show 0 < -(1 + x₀) by linarith only [h]) (show 0 < L + 1 by linarith only [hL_gt1]))).mp he_le
          nlinarith only [h1]
        · push Not at h; nlinarith only [h, hL_gt1, he1]
      · nlinarith only [hhi, hL_gt1, he1]
    let γ : ℝ → Euc5 := fun s => insertCoord k (expScale4 k s (dropCoord k y₁), rk x₀ s)
    have hγ0 : γ 0 = y₁ := by dsimp [γ]; rw [expScale4_zero, hrk_0, insertCoord_dropCoord]
    have hγ_u : ∀ s ∈ Set.Icc (0 : ℝ) t_e, ‖projU4 k (dropCoord k (γ s))‖ ≤ 5 * ρ / 4 := fun s hs => by
      dsimp [γ]; rw [dropCoord_insertCoord]; dsimp [expScale4]
      rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-2 * s) * ‖projU4 k (dropCoord k y₁)‖ ≤ 1 * (5 * ρ / 4) :=
            mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [hs.1])) hu1_norm (norm_nonneg _) zero_le_one
        _ = 5 * ρ / 4 := one_mul _
    have hγ_v : ∀ s ∈ Set.Icc (0 : ℝ) t_e, ‖projV4 k (dropCoord k (γ s))‖ = Real.exp (2 * s) * (5 * ρ / 4) := fun s _ => by
      dsimp [γ]; rw [dropCoord_insertCoord]; dsimp [expScale4]
      rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hv1_norm]
    have hγ_v_le : ∀ s ∈ Set.Icc (0 : ℝ) t_e, ‖projV4 k (dropCoord k (γ s))‖ ≤ R_out := fun s hs => by
      rw [hγ_v s hs]
      have he : Real.exp (2 * s) ≤ R_out / (5 * ρ / 4) := (Real.exp_le_exp.mpr (by linarith only [hs.2, hte_le_tg])).trans hexp_tg.le
      calc Real.exp (2 * s) * (5 * ρ / 4) ≤ (R_out / (5 * ρ / 4)) * (5 * ρ / 4) := mul_le_mul_of_nonneg_right he (by positivity)
        _ = R_out := div_mul_cancel₀ _ (by positivity)
    have hγ_tgt : ∀ s ∈ Set.Icc (0 : ℝ) t_e, γ s ∈ ψ_ch.target := fun s hs => by
      rw [hψ_tgt]; refine ⟨hnorm_drop _ (5 * ρ / 4) R_out (hγ_u s hs) (hγ_v_le s hs) (by positivity) hRout.le (by linarith only [hρ_lt, hRout_lt]), ?_⟩
      dsimp [γ]; rw [insertCoord_apply_same]; exact (hrk_bd s hs).trans_lt hL_lt
    have hγ_out : ∀ s ∈ Set.Icc (0 : ℝ) t_e, ρ ^ 2 ≤ cancelUSq k (γ s) ∨ ρ ^ 2 ≤ cancelVSq k (γ s) := fun s hs => by
      right
      have h1 : cancelVSq k (γ s) = ‖projV4 k (dropCoord k (γ s))‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k (γ s)) (γ s k)
      rw [h1, hγ_v s hs]
      have he1 : 1 ≤ Real.exp (2 * s) := Real.one_le_exp (by linarith only [hs.1])
      nlinarith only [he1, hρ]
    have hflow := hflow_morse γ 0 t_e le_rfl hte_nn hγ_tgt hγ_out (fun s hs => hmk_deriv y₁ s (hden_pos s hs).ne')
    rw [hγ0] at hflow
    refine ⟨t_e, hte_nn, fun s hs => (hflow s hs).2, γ t_e, hγ_tgt t_e ⟨hte_nn, le_rfl⟩,
      (hflow t_e ⟨hte_nn, le_rfl⟩).1, hγ_u t_e ⟨hte_nn, le_rfl⟩, ?_⟩
    by_cases hte_eq : t_e = t_grow
    · right; refine ⟨?_, ?_⟩
      · rw [hγ_v t_e ⟨hte_nn, le_rfl⟩, hte_eq, hexp_tg, div_mul_cancel₀ _ (by positivity)]
      · dsimp [γ]; rw [insertCoord_apply_same]; exact hrk_bd t_e ⟨hte_nn, le_rfl⟩
    · left
      have hxlt : x₀ < -1 := by by_contra h; dsimp [t_e] at hte_eq; rw [dif_neg h] at hte_eq; exact hte_eq rfl
      have hte_log : t_e = (1 / 2 : ℝ) * Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1))) := by
        dsimp [t_e] at hte_eq ⊢; rw [dif_pos hxlt] at hte_eq ⊢
        rcases min_cases t_grow ((1 / 2 : ℝ) * Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)))) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact absurd h1 hte_eq
        · exact h2
      refine ⟨?_, hγ_v_le t_e ⟨hte_nn, le_rfl⟩⟩
      dsimp [γ]; rw [insertCoord_apply_same]; dsimp [rk]
      have hrat_pos : 0 < ((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)) :=
        div_pos (mul_pos (by linarith only [hxlt]) (by linarith only [hL_gt1])) (mul_pos (by linarith only [hxlt]) (by linarith only [hL_gt1]))
      have hexp_te : Real.exp (2 * t_e) = ((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)) := by
        rw [show 2 * t_e = Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1))) by rw [hte_log]; ring, Real.exp_log hrat_pos]
      rw [hexp_te]
      have hden_ne := (hden_pos t_e ⟨hte_nn, le_rfl⟩).ne'
      rw [hexp_te] at hden_ne
      field_simp [hden_ne, (show -(1 + x₀) ≠ 0 by linarith only [hxlt]), (show L + 1 ≠ 0 by linarith only [hL_gt1])]; ring
  · -- **Backward lateral exit** (`cancelUSq k y_in = (5ρ/4)²`): exact mirror!
    intro y_in hu_in hv_in hk_in
    let x₀ : ℝ := y_in k
    let L : ℝ := 1 + 3 * δ_box / 4
    have hL_gt1 : 1 < L := by dsimp [L]; linarith only [hδbox]
    have hL_lt : L < 1 + δ_x := by dsimp [L]; linarith only [hδbox, hδle]
    have hu_norm : ‖projU4 k (dropCoord k y_in)‖ = 5 * ρ / 4 := by
      have h1 : cancelUSq k y_in = ‖projU4 k (dropCoord k y_in)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y_in) (y_in k)
      rw [h1] at hu_in; nlinarith only [hu_in, norm_nonneg (projU4 k (dropCoord k y_in)), hρ]
    have hv_norm : ‖projV4 k (dropCoord k y_in)‖ ≤ 5 * ρ / 4 := by
      have h1 : cancelVSq k y_in = ‖projV4 k (dropCoord k y_in)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y_in) (y_in k)
      rw [h1] at hv_in; nlinarith only [hv_in, norm_nonneg (projV4 k (dropCoord k y_in)), hρ]
    let t_grow : ℝ := (1 / 2 : ℝ) * Real.log (R_out / (5 * ρ / 4))
    have htg_pos : 0 < t_grow := mul_pos (by norm_num) (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith only [hρ, hρ_lt])))
    have hexp_tg : Real.exp (2 * t_grow) = R_out / (5 * ρ / 4) := by
      rw [show 2 * t_grow = Real.log (R_out / (5 * ρ / 4)) by dsimp [t_grow]; ring, Real.exp_log (div_pos hRout (by positivity))]
    let t_b : ℝ :=
      if h : 1 < x₀ then min t_grow ((1 / 2 : ℝ) * Real.log (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1))))
      else t_grow
    have htb_nn : 0 ≤ t_b := by
      dsimp [t_b]; split_ifs with h
      · refine le_min htg_pos.le (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (mul_pos (by linarith only [h]) (by linarith only [hL_gt1]))).mpr ?_)))
        have hhi : x₀ ≤ L := (abs_le.mp hk_in).2
        nlinarith only [hhi, h, hL_gt1]
      · exact htg_pos.le
    have htb_le_tg : t_b ≤ t_grow := by dsimp [t_b]; split_ifs; · exact min_le_left _ _; · exact le_rfl
    have hden_pos : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), 0 < (1 + x₀) * Real.exp (2 * s) + (1 - x₀) := fun s hs => by
      by_cases h : 1 < x₀
      · have hle_log : -s ≤ (1 / 2 : ℝ) * Real.log (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1))) :=
          (by linarith only [hs.1] : -s ≤ t_b).trans (by dsimp [t_b]; rw [dif_pos h]; exact min_le_right _ _)
        have hrat_pos : 0 < ((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1)) :=
          div_pos (mul_pos (by linarith only [h]) (by linarith only [hL_gt1])) (mul_pos (by linarith only [h]) (by linarith only [hL_gt1]))
        have he_le : Real.exp (-2 * s) ≤ ((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1)) :=
          (Real.exp_le_exp.mpr (by linarith only [hle_log])).trans (Real.exp_log hrat_pos).le
        have hprod : Real.exp (2 * s) * Real.exp (-2 * s) = 1 := by rw [← Real.exp_add]; simp
        have hinv : ((x₀ - 1) * (L + 1)) / ((1 + x₀) * (L - 1)) ≤ Real.exp (2 * s) := by
          have h1 := mul_le_mul_of_nonneg_left he_le (Real.exp_pos (2 * s)).le
          rw [hprod] at h1
          have h2 := (div_le_iff₀ hrat_pos).mpr (by linarith only [h1])
          convert h2 using 1; field_simp [(show x₀ - 1 ≠ 0 by linarith only [h]), (show L + 1 ≠ 0 by linarith only [hL_gt1]), (show 1 + x₀ ≠ 0 by linarith only [h]), (show L - 1 ≠ 0 by linarith only [hL_gt1])]
        have hmul : (x₀ - 1) * ((L + 1) / (L - 1)) ≤ (1 + x₀) * Real.exp (2 * s) := by
          have h1 := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 1 + x₀ by linarith only [h])
          convert h1 using 1; field_simp [(show 1 + x₀ ≠ 0 by linarith only [h]), (show L - 1 ≠ 0 by linarith only [hL_gt1])]
        have hfrac : 1 < (L + 1) / (L - 1) := (one_lt_div (by linarith only [hL_gt1])).mpr (by linarith only [hL_gt1])
        nlinarith only [hmul, hfrac, h]
      · push Not at h
        by_cases h1 : -1 ≤ x₀
        · have he1 : 0 < Real.exp (2 * s) := Real.exp_pos _
          by_cases heq : x₀ = 1
          · rw [heq]; positivity
          · nlinarith only [h, h1, heq, he1]
        · push Not at h1
          have he1 : Real.exp (2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs.2])
          nlinarith only [h1, he1]
    have hrk_bd : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), |rk x₀ s| ≤ L := fun s hs => by
      have hd := hden_pos s hs
      rw [abs_le]; dsimp [rk]; rw [le_div_iff₀ hd, div_le_iff₀ hd]
      have he1 : Real.exp (2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs.2])
      have hlo : -L ≤ x₀ := (abs_le.mp hk_in).1
      constructor
      · nlinarith only [hlo, hL_gt1, he1]
      · by_cases h : 1 < x₀
        · have hle_log : -s ≤ (1 / 2 : ℝ) * Real.log (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1))) :=
            (by linarith only [hs.1] : -s ≤ t_b).trans (by dsimp [t_b]; rw [dif_pos h]; exact min_le_right _ _)
          have hrat_pos : 0 < ((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1)) :=
            div_pos (mul_pos (by linarith only [h]) (by linarith only [hL_gt1])) (mul_pos (by linarith only [h]) (by linarith only [hL_gt1]))
          have he_le : Real.exp (-2 * s) ≤ ((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1)) :=
            (Real.exp_le_exp.mpr (by linarith only [hle_log])).trans (Real.exp_log hrat_pos).le
          have h1 := (le_div_iff₀ (mul_pos (show 0 < x₀ - 1 by linarith only [h]) (show 0 < L + 1 by linarith only [hL_gt1]))).mp he_le
          have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * s)).le
          have hprod : Real.exp (2 * s) * Real.exp (-2 * s) = 1 := by rw [← Real.exp_add]; simp
          have hmul' : (x₀ - 1) * (L + 1) ≤ Real.exp (2 * s) * ((1 + x₀) * (L - 1)) := by
            calc (x₀ - 1) * (L + 1) = Real.exp (2 * s) * Real.exp (-2 * s) * ((x₀ - 1) * (L + 1)) := by rw [hprod, one_mul]
              _ = Real.exp (2 * s) * (Real.exp (-2 * s) * ((x₀ - 1) * (L + 1))) := by ring
              _ ≤ Real.exp (2 * s) * ((1 + x₀) * (L - 1)) := hmul
          nlinarith only [hmul']
        · push Not at h; nlinarith only [h, hL_gt1, Real.exp_pos (2 * s)]
    let γ : ℝ → Euc5 := fun s => insertCoord k (expScale4 k s (dropCoord k y_in), rk x₀ s)
    have hγ0 : γ 0 = y_in := by dsimp [γ]; rw [expScale4_zero, hrk_0, insertCoord_dropCoord]
    have hγ_v : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), ‖projV4 k (dropCoord k (γ s))‖ ≤ 5 * ρ / 4 := fun s hs => by
      dsimp [γ]; rw [dropCoord_insertCoord]; dsimp [expScale4]
      rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (2 * s) * ‖projV4 k (dropCoord k y_in)‖ ≤ 1 * (5 * ρ / 4) :=
            mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [hs.2])) hv_norm (norm_nonneg _) zero_le_one
        _ = 5 * ρ / 4 := one_mul _
    have hγ_u : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), ‖projU4 k (dropCoord k (γ s))‖ = Real.exp (-2 * s) * (5 * ρ / 4) := fun s _ => by
      dsimp [γ]; rw [dropCoord_insertCoord]; dsimp [expScale4]
      rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hu_norm]
    have hγ_u_le : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), ‖projU4 k (dropCoord k (γ s))‖ ≤ R_out := fun s hs => by
      rw [hγ_u s hs]
      have he : Real.exp (-2 * s) ≤ R_out / (5 * ρ / 4) := (Real.exp_le_exp.mpr (by linarith only [hs.1, htb_le_tg])).trans hexp_tg.le
      calc Real.exp (-2 * s) * (5 * ρ / 4) ≤ (R_out / (5 * ρ / 4)) * (5 * ρ / 4) := mul_le_mul_of_nonneg_right he (by positivity)
        _ = R_out := div_mul_cancel₀ _ (by positivity)
    have hγ_tgt : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), γ s ∈ ψ_ch.target := fun s hs => by
      rw [hψ_tgt]; refine ⟨hnorm_drop _ R_out (5 * ρ / 4) (hγ_u_le s hs) (hγ_v s hs) hRout.le (by positivity) (by linarith only [hρ_lt, hRout_lt]), ?_⟩
      dsimp [γ]; rw [insertCoord_apply_same]; exact (hrk_bd s hs).trans_lt hL_lt
    have hγ_out : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), ρ ^ 2 ≤ cancelUSq k (γ s) ∨ ρ ^ 2 ≤ cancelVSq k (γ s) := fun s hs => by
      left
      have h1 : cancelUSq k (γ s) = ‖projU4 k (dropCoord k (γ s))‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k (γ s)) (γ s k)
      rw [h1, hγ_u s hs]
      have he1 : 1 ≤ Real.exp (-2 * s) := Real.one_le_exp (by linarith only [hs.2])
      nlinarith only [he1, hρ]
    have hflow := hflow_morse γ (-t_b) 0 (by linarith only [htb_nn]) le_rfl hγ_tgt hγ_out (fun s hs => hmk_deriv y_in s (hden_pos s hs).ne')
    rw [hγ0] at hflow
    refine ⟨-t_b, by linarith only [htb_nn], fun s hs => (hflow s hs).2, γ (-t_b), hγ_tgt (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩,
      (hflow (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩).1, hγ_v (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩, ?_⟩
    by_cases htb_eq : t_b = t_grow
    · right; refine ⟨?_, ?_⟩
      · rw [hγ_u (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩, show -2 * (-t_b) = 2 * t_b by ring, htb_eq, hexp_tg, div_mul_cancel₀ _ (by positivity)]
      · dsimp [γ]; rw [insertCoord_apply_same]; exact hrk_bd (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩
    · left
      have hxgt : 1 < x₀ := by by_contra h; dsimp [t_b] at htb_eq; rw [dif_neg h] at htb_eq; exact htb_eq rfl
      have htb_log : t_b = (1 / 2 : ℝ) * Real.log (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1))) := by
        dsimp [t_b] at htb_eq ⊢; rw [dif_pos hxgt] at htb_eq ⊢
        rcases min_cases t_grow ((1 / 2 : ℝ) * Real.log (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1)))) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact absurd h1 htb_eq
        · exact h2
      refine ⟨?_, hγ_u_le (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩⟩
      dsimp [γ]; rw [insertCoord_apply_same]; dsimp [rk]
      have hrat_pos : 0 < ((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1)) :=
        div_pos (mul_pos (by linarith only [hxgt]) (by linarith only [hL_gt1])) (mul_pos (by linarith only [hxgt]) (by linarith only [hL_gt1]))
      have hexp_tb : Real.exp (2 * (-t_b)) = ((x₀ - 1) * (L + 1)) / ((1 + x₀) * (L - 1)) := by
        rw [show 2 * (-t_b) = -Real.log (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1))) by rw [htb_log]; ring,
          Real.exp_neg, Real.exp_log hrat_pos, inv_div]
      rw [hexp_tb]
      have hden_ne := (hden_pos (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩).ne'
      rw [hexp_tb] at hden_ne
      field_simp [hden_ne, (show 1 + x₀ ≠ 0 by linarith only [hxgt]), (show L - 1 ≠ 0 by linarith only [hL_gt1])]; ring

/-- **Spine Properties in `ψ_ch` (`spine_disjoint_of_transit_5d`)**:
Proves from the Möbius chart `ψ_ch`:
1. `D.Φ_str (-D.T_base) (D.φ_q'.symm (insertCoord k (0, s_q))) = φ_p.symm (insertCoord k (0, s_p))`,
2. For all `x ∈ (-1, 1 + 2δ/3]` and `t ≥ 0`: `F (D.Φ_str t (ψ_ch.symm (single k x))) ≤ F q` (never reaches `{F > b}`),
3. For all `x ∈ [-(1 + 2δ/3), 1)` and `t ≤ 0`: `F p ≤ F (D.Φ_str t (ψ_ch.symm (single k x)))` (never reaches `{F < a}`). -/
private lemma spine_disjoint_of_transit_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M}
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    (hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x) (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {r_p r_q s_p s_q T₀ R_ch δ_x δ_box : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hRch : 0 < R_ch) (hδbox : 0 < δ_box) (hδle : δ_box ≤ δ_x) (hδx_lt : δ_x < 1 / 4)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    {ψ_ch : OpenPartialHomeomorph M Euc5}
    (hψ_ma : ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hψ_tgt : ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x})
    (hψ_W₀ : ψ_ch.source ⊆ W₀)
    (hψ_P : ∀ y ∈ ψ_ch.target, y k < -Real.tanh ((D.T_base + D.t_in) / 2) →
      ψ_ch.symm y = φ_p.symm (insertCoord k (expScale4 k ((D.T_base + D.t_in) / 2) (dropCoord k y), mobiusSP s_p (D.T_base + D.t_in) (y k))))
    (hψ_Q : ∀ y ∈ ψ_ch.target, Real.tanh ((D.T_base + D.t_in) / 2) < y k →
      ψ_ch.symm y = D.φ_q'.symm (insertCoord k (expScale4 k (-(D.T_base + D.t_in) / 2) (dropCoord k y), mobiusSQ (s_q / 5) (D.T_base + D.t_in) (y k))))
    (hψ_X : ∀ y ∈ ψ_ch.target, chartVec ψ_ch D.X_str.toFun y = modelMorseVF k y)
    (hsp_mob : |mobiusSP s_p (D.T_base + D.t_in) (-(1 + 2 * δ_box / 3))| < r_p / 2)
    (hsq_mob : |mobiusSQ (s_q / 5) (D.T_base + D.t_in) (1 + 2 * δ_box / 3)| < r_q / 2) :
    D.Φ_str (-D.T_base) (D.φ_q'.symm (insertCoord k (0, s_q))) = φ_p.symm (insertCoord k (0, s_p)) ∧
    (∀ x ∈ Set.Ioc (-1 : ℝ) (1 + 2 * δ_box / 3), ∀ t ≥ 0,
      F (D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x))) ≤ F q) ∧
    (∀ x ∈ Set.Ico (-(1 + 2 * δ_box / 3)) (1 : ℝ), ∀ t ≤ 0,
      F p ≤ F (D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x)))) ∧
    (∀ x ∈ Set.Ico (-Real.tanh ((D.T_base + D.t_in) / 2)) (1 : ℝ),
      F p + s_p ^ 2 ≤ F (ψ_ch.symm (EuclideanSpace.single k x))) ∧
    (∀ x ∈ Set.Ioc (-1 : ℝ) (Real.tanh ((D.T_base + D.t_in) / 2)),
      F (ψ_ch.symm (EuclideanSpace.single k x)) ≤ F q - (s_q / 5) ^ 2) := by
  let T_big : ℝ := D.T_base + D.t_in
  have hTbig_pos : 0 < T_big := add_pos D.hTbase_pos D.htin_pos
  have hXstr_nn : ∀ x ∈ W₀, 0 ≤ D.X_str.lieDeriv F x := fun x hxW => by
    rcases eq_or_lt_of_le (hX_nn x hxW) with h0 | hpos
    · rw [D.hXstr_zero x h0.symm]
    · exact (D.hXstr_pos x hpos).le
  have hφp_Xstr : ∀ z ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p D.X_str.toFun z = morseGrad2 k.1 z := fun z hz => by
    have hnotK : φ_p.symm z ∉ D.K_str := fun hk =>
      Set.disjoint_left.mp hφpq_disj ⟨z, hz, rfl⟩
        (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) (D.hKstr_ball hk))
    have hEq : chartVec φ_p D.X_str.toFun z = chartVec φ_p X.toFun z := by dsimp only [chartVec]; rw [D.hXstr_out _ hnotK]
    rw [hEq, hφp_X z hz]
  have hφq'_W₀ : D.φ_q'.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀ := by
    rw [D.hφq'_img_cb r_q hrq]; exact hφq_W₀
  have hK_zk : ∀ z ∈ D.K_str, ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2), z = D.φ_q'.symm yK ∧ s_q < yK k := by
    intro z hz; rw [D.hKstr_eq] at hz
    have hband : ∀ {R a' b' : ℝ}, 0 < R → R ≤ D.R_cap → -(1 / 4 : ℝ) < a' → b' < 0 →
        z ∈ D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a' b'))) →
        ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2), z = D.φ_q'.symm yK ∧ s_q < yK k := by
      rintro R a' b' hR hRle ha' hb' ⟨yK, ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, (D.hγq_tgt_of_band hR hRle ha' hb'.le _ ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩).1, rfl, ?_⟩
      rw [γqMap_joinLastEuc, insertCoord_apply_same]
      have he : 1 < Real.exp (-2 * τK) := Real.one_lt_exp_iff.mpr (by linarith only [hτK.2, hb'])
      nlinarith only [he, hsq]
    rcases hz with ((m1 | m2) | m3) | m4
    · rw [D.hK₁_eq'] at m1; exact hband D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) m1
    · rw [D.hK₂_eq] at m2; exact hband D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) m2
    · rw [D.hK₃_eq] at m3; exact hband D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) m3
    · rw [D.hK₄_eq] at m4; exact hband (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) m4
  -- Global flow along the spine `(-1, 1)` inside `ψ_ch`:
  let rk : ℝ → ℝ → ℝ := fun x₀ t =>
    ((1 + x₀) * Real.exp (2 * t) - (1 - x₀)) / ((1 + x₀) * Real.exp (2 * t) + (1 - x₀))
  have hsingle_tgt : ∀ x : ℝ, |x| < 1 + δ_x → EuclideanSpace.single k x ∈ ψ_ch.target := fun x hx => by
    rw [hψ_tgt]; refine ⟨?_, by simpa [EuclideanSpace.single_apply] using hx⟩
    have hd : dropCoord k (EuclideanSpace.single k x) = 0 := by
      ext j; dsimp [dropCoord]; rw [EuclideanSpace.single_apply, if_neg (k.succAbove_ne j)]
    rw [hd, norm_zero]; exact hRch
  have hspine_flow : ∀ x₀ ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
      D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x₀)) = ψ_ch.symm (EuclideanSpace.single k (rk x₀ t)) ∧
      rk x₀ t ∈ Set.Icc (-1 : ℝ) 1 ∧ (x₀ ∈ Set.Ioo (-1 : ℝ) 1 → rk x₀ t ∈ Set.Ioo (-1 : ℝ) 1) := by
    intro x₀ hx₀
    have hden_pos : ∀ s : ℝ, 0 < (1 + x₀) * Real.exp (2 * s) + (1 - x₀) := fun s => by
      have he : 0 < Real.exp (2 * s) := Real.exp_pos _
      by_cases h1 : x₀ = -1
      · rw [h1]; norm_num
      · nlinarith only [hx₀.1, hx₀.2, h1, he]
    have hrk_Icc : ∀ s : ℝ, rk x₀ s ∈ Set.Icc (-1 : ℝ) 1 := fun s => by
      have hd := hden_pos s; dsimp [rk]; rw [Set.mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
      have he : 0 < Real.exp (2 * s) := Real.exp_pos _
      exact ⟨by nlinarith only [hx₀.1, he], by nlinarith only [hx₀.2]⟩
    have hrk_Ioo : x₀ ∈ Set.Ioo (-1 : ℝ) 1 → ∀ s : ℝ, rk x₀ s ∈ Set.Ioo (-1 : ℝ) 1 := fun hI s => by
      have hd := hden_pos s; dsimp [rk]; rw [Set.mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
      have he : 0 < Real.exp (2 * s) := Real.exp_pos _
      exact ⟨by nlinarith only [hI.1, he], by nlinarith only [hI.2]⟩
    have hγ_d : ∀ s : ℝ, HasDerivAt (fun u => EuclideanSpace.single k (rk x₀ u))
        (modelMorseVF k (EuclideanSpace.single k (rk x₀ s))) s := fun s => by
      have he : HasDerivAt (fun u => (1 + x₀) * Real.exp (2 * u)) (2 * (1 + x₀) * Real.exp (2 * s)) s := by
        have h1 := ((Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).const_mul (1 + x₀)
        convert h1 using 1; ring
      have hd1 : HasDerivAt (rk x₀) (1 - (rk x₀ s) ^ 2) s := by
        have hd := (he.sub_const (1 - x₀)).div (he.add_const (1 - x₀)) (hden_pos s).ne'
        convert hd using 1; dsimp [rk]; field_simp [(hden_pos s).ne']; ring
      have hL : HasDerivAt (fun u => (EuclideanSpace.single k (1 : ℝ) : Euc5)) 0 s := hasDerivAt_const s _
      have hsc : (fun u => EuclideanSpace.single k (rk x₀ u)) = fun u => rk x₀ u • EuclideanSpace.single k (1 : ℝ) := by
        funext u; ext i; simp [EuclideanSpace.single_apply]
      rw [hsc]
      have hd2 := hd1.smul_const (EuclideanSpace.single k (1 : ℝ) : Euc5)
      convert hd2 using 1
      ext i; by_cases hik : i = k
      · subst hik; simp [modelMorseVF, lt_irrefl, EuclideanSpace.single_apply]
      · simp [modelMorseVF, hik, EuclideanSpace.single_apply]
    have hγ_tgt : ∀ s : ℝ, EuclideanSpace.single k (rk x₀ s) ∈ ψ_ch.target := fun s =>
      hsingle_tgt (rk x₀ s) (by rw [abs_le]; exact ⟨by linarith only [(hrk_Icc s).1, hδbox, hδle], by linarith only [(hrk_Icc s).2, hδbox, hδle]⟩)
    have hflow_all : ∀ t : ℝ, D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x₀)) = ψ_ch.symm (EuclideanSpace.single k (rk x₀ t)) := fun t => by
      let a_t := min 0 t - 1; let b_t := max 0 t + 1
      have hlt : a_t < b_t := by dsimp [a_t, b_t]; linarith [min_le_left (0 : ℝ) t, le_max_left (0 : ℝ) t]
      have hγ_cont : ContinuousOn (fun s => EuclideanSpace.single k (rk x₀ s)) (Set.Icc a_t b_t) :=
        fun s _ => (hγ_d s).continuousAt.continuousWithinAt
      have hc_cont : ContinuousOn (fun s => ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))) (Set.Icc a_t b_t) :=
        ψ_ch.continuousOn_symm.comp hγ_cont fun s _ => hγ_tgt s
      have hc_ic : D.X_str_cut.IsIntegralCurve (fun s => ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))) (Set.Ioo a_t b_t) := by
        refine ⟨hc_cont.mono Set.Ioo_subset_Icc_self, fun s _ e he hmem => ?_⟩
        have hψ_cd := contMDiffOn_symm_of_mem_maximalAtlas hψ_ma
        have he_cd := contMDiffOn_of_mem_maximalAtlas he
        have htrans_cd : ContDiffAt ℝ ∞ (e ∘ ψ_ch.symm) (EuclideanSpace.single k (rk x₀ s)) :=
          ((he_cd.contMDiffAt (e.open_source.mem_nhds hmem)).comp _
            (hψ_cd.contMDiffAt (ψ_ch.open_target.mem_nhds (hγ_tgt s)))).contDiffAt
        have hd_comp := (htrans_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hγ_d s)
        have hvec : fderiv ℝ (e ∘ ψ_ch.symm) (EuclideanSpace.single k (rk x₀ s)) (modelMorseVF k (EuclideanSpace.single k (rk x₀ s))) =
            chartVec e D.X_str_cut.toFun (e (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s)))) := by
          rw [← hψ_X _ (hγ_tgt s)]; dsimp only [chartVec]
          rw [e.left_inv hmem, D.hXstrcut_eq _ (hψ_W₀ (ψ_ch.map_target (hγ_tgt s)))]
          have h1 := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) (EuclideanSpace.single k (rk x₀ s))
            (f := ψ_ch.symm) (g := e)
            ((he_cd.contMDiffAt (e.open_source.mem_nhds hmem)).mdifferentiableAt (by simp))
            ((hψ_cd.contMDiffAt (ψ_ch.open_target.mem_nhds (hγ_tgt s))).mdifferentiableAt (by simp))
          have hmf : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ ψ_ch.symm) (EuclideanSpace.single k (rk x₀ s)) = fderiv ℝ (e ∘ ψ_ch.symm) _ := mfderiv_model_eq_fderiv _ _
          rw [← hmf, h1, ContinuousLinearMap.comp_apply]
          have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s)))
            (f := ψ_ch) (g := ψ_ch.symm)
            (by rw [ψ_ch.right_inv (hγ_tgt s)]; exact (hψ_cd.contMDiffAt (ψ_ch.open_target.mem_nhds (hγ_tgt s))).mdifferentiableAt (by simp))
            (((contMDiffOn_of_mem_maximalAtlas hψ_ma).contMDiffAt (ψ_ch.open_source.mem_nhds (ψ_ch.map_target (hγ_tgt s)))).mdifferentiableAt (by simp))
          rw [ψ_ch.right_inv (hγ_tgt s)] at hcomp2
          have hev : (ψ_ch.symm ∘ ψ_ch) =ᶠ[𝓝 (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s)))] id :=
            Filter.eventually_of_mem (ψ_ch.open_source.mem_nhds (ψ_ch.map_target (hγ_tgt s))) fun z hz => ψ_ch.left_inv hz
          have hid : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (ψ_ch.symm ∘ ψ_ch) (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))) = ContinuousLinearMap.id ℝ _ := by
            rw [hev.mfderiv_eq, mfderiv_id]
          rw [hid] at hcomp2
          rw [(congrArg (fun L => L (D.X_str.toFun (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))))) hcomp2).symm]
        simpa [Function.comp_def, hvec] using hd_comp
      have hflow := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve hlt hc_cont hc_ic
        (t_start := 0) (x := ψ_ch.symm (EuclideanSpace.single k (rk x₀ a_t))) (by rw [D.hΦs0])
      have h0eq : D.Φ_str (-a_t) (ψ_ch.symm (EuclideanSpace.single k (rk x₀ a_t))) = ψ_ch.symm (EuclideanSpace.single k x₀) := by
        have := hflow 0 ⟨by dsimp [a_t]; linarith [min_le_left (0 : ℝ) t], by dsimp [b_t]; linarith [le_max_left (0 : ℝ) t]⟩
        rw [zero_add, zero_sub, show rk x₀ 0 = x₀ by dsimp [rk]; rw [mul_zero, Real.exp_zero, mul_one]; ring] at this; exact this
      have hBa : D.Φ_str a_t (ψ_ch.symm (EuclideanSpace.single k x₀)) = ψ_ch.symm (EuclideanSpace.single k (rk x₀ a_t)) := by
        rw [← h0eq, D.hΦs_add, add_neg_cancel, D.hΦs0]
      calc D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x₀)) = D.Φ_str ((t - a_t) + a_t) _ := by congr 1; ring
        _ = D.Φ_str (t - a_t) (D.Φ_str a_t _) := (D.hΦs_add _ _ _).symm
        _ = D.Φ_str (t - a_t) (ψ_ch.symm (EuclideanSpace.single k (rk x₀ a_t))) := by rw [hBa]
        _ = ψ_ch.symm (EuclideanSpace.single k (rk x₀ t)) := by
            have := hflow t ⟨by dsimp [a_t]; linarith [min_le_right (0 : ℝ) t], by dsimp [b_t]; linarith [le_max_right (0 : ℝ) t]⟩
            rwa [zero_add] at this
    intro t; exact ⟨hflow_all t, hrk_Icc t, fun hI => hrk_Ioo hI t⟩
  -- Helper: `rk 0 t = Real.tanh t` and `dropCoord k (single k x) = 0`!
  have hrk0_tanh : ∀ t : ℝ, rk 0 t = Real.tanh t := fun t => by
    dsimp [rk]; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    have h2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
    have hp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hden1 : Real.exp t + (Real.exp t)⁻¹ ≠ 0 := by positivity
    have hden2 : Real.exp t * Real.exp t + 1 ≠ 0 := by positivity
    rw [he, h2]; field_simp [hp, hden1, hden2]; ring
  have hdrop0 : ∀ x : ℝ, dropCoord k (EuclideanSpace.single k x) = 0 := fun x => by
    ext j; dsimp [dropCoord]; rw [EuclideanSpace.single_apply, if_neg (k.succAbove_ne j)]
  have hexp0 : ∀ s : ℝ, expScale4 k s 0 = 0 := fun s => by simp [expScale4]
  -- Part 1: `D.Φ_str (-D.T_base) (D.φ_q'.symm (insertCoord k (0, s_q))) = φ_p.symm (insertCoord k (0, s_p))`!
  have hγ₀_str : D.Φ_str (-D.T_base) (D.φ_q'.symm (insertCoord k (0, s_q))) = φ_p.symm (insertCoord k (0, s_p)) := by
    let t₀ : ℝ := T_big / 2 + 1 / 10
    have hlt_xp : rk 0 (-t₀) < -Real.tanh (T_big / 2) := by
      rw [hrk0_tanh, Real.tanh_neg]; exact neg_lt_neg (Real.strictMono_tanh (by dsimp [t₀]; linarith))
    have hgt_xq : Real.tanh (T_big / 2) < rk 0 t₀ := by
      rw [hrk0_tanh]; exact Real.strictMono_tanh (by dsimp [t₀]; linarith)
    have hstep_P : D.Φ_str (-t₀) (ψ_ch.symm (EuclideanSpace.single k 0)) = φ_p.symm (insertCoord k (0, s_p * Real.exp (-(1 / 5 : ℝ)))) := by
      rw [(hspine_flow 0 ⟨by norm_num, by norm_num⟩ (-t₀)).1]
      have htgt := hsingle_tgt (rk 0 (-t₀)) (by
        have hI := (hspine_flow 0 ⟨by norm_num, by norm_num⟩ (-t₀)).2.1
        rw [abs_le]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)
      rw [hψ_P _ htgt (by simpa [EuclideanSpace.single_apply] using hlt_xp), hdrop0, hexp0]
      congr 2; rw [EuclideanSpace.single_apply, if_pos rfl]
      have hrat := (tanh_ratio_identities (2 * t₀)).2.2.1
      rw [show 2 * t₀ / 2 = t₀ by ring] at hrat
      dsimp [mobiusSP]; rw [hrk0_tanh, Real.tanh_neg, hrat, mul_assoc, ← Real.exp_add]
      congr 2; dsimp [t₀]; ring
    have hstep_P' : D.Φ_str (-(T_big / 2)) (ψ_ch.symm (EuclideanSpace.single k 0)) = φ_p.symm (insertCoord k (0, s_p)) := by
      have hvec : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 then Real.exp (-2 * t) * insertCoord k (0, s_p * Real.exp (-(1 / 5 : ℝ))) i
          else Real.exp (2 * t) * insertCoord k (0, s_p * Real.exp (-(1 / 5 : ℝ))) i : Euc5) =
          insertCoord k (0, s_p * Real.exp (2 * t - 1 / 5)) := fun t => by
        ext i; by_cases hik : i = k
        · subst hik; simp [insertCoord_apply_same, lt_irrefl, ← Real.exp_add]; ring_nf
        · rw [insertCoord_apply_ne k hik, insertCoord_apply_ne k hik]; split_ifs <;> simp
      have hf := (flow_morseGrad2_chart_5d D.hXstrcut_eq D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
        hrp hφp_ma hcb_p hφp_W₀ hφp_Xstr le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 10) (fun t ht => by
          rw [hvec t, Metric.mem_closedBall, dist_zero_right]
          refine (norm_insertCoord_le k 0 _).trans ?_
          rw [norm_zero, zero_add, abs_of_pos (mul_pos hsp (Real.exp_pos _))]
          have he1 : Real.exp (2 * t - 1 / 5) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht.2])
          nlinarith only [he1, hsp, hsp_lt, hrp]) (1 / 10) ⟨by norm_num, le_rfl⟩).1
      rw [hvec, show 2 * (1 / 10 : ℝ) - 1 / 5 = 0 by ring, Real.exp_zero, mul_one] at hf
      rw [show -(T_big / 2) = 1 / 10 + (-t₀) by dsimp [t₀]; ring, ← D.hΦs_add, hstep_P]; exact hf
    have hstep_Q : D.Φ_str t₀ (ψ_ch.symm (EuclideanSpace.single k 0)) = D.φ_q'.symm (insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ)))) := by
      rw [(hspine_flow 0 ⟨by norm_num, by norm_num⟩ t₀).1]
      have htgt := hsingle_tgt (rk 0 t₀) (by
        have hI := (hspine_flow 0 ⟨by norm_num, by norm_num⟩ t₀).2.1
        rw [abs_le]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)
      rw [hψ_Q _ htgt (by simpa [EuclideanSpace.single_apply] using hgt_xq), hdrop0, hexp0]
      congr 2; rw [EuclideanSpace.single_apply, if_pos rfl]
      have hrat := (tanh_ratio_identities (2 * t₀)).2.2.2.2
      rw [show 2 * t₀ / 2 = t₀ by ring] at hrat
      dsimp [mobiusSQ]; rw [hrk0_tanh, hrat, mul_assoc, ← Real.exp_add]
      congr 2; dsimp [t₀]; ring
    have hstep_Q' : D.Φ_str (T_big / 2 - D.t_in) (ψ_ch.symm (EuclideanSpace.single k 0)) = D.φ_q'.symm (insertCoord k (0, s_q)) := by
      let t_bk : ℝ := 1 / 10 + D.t_in
      have htbk_pos : 0 < t_bk := by dsimp [t_bk]; linarith only [D.htin_pos]
      have hvec : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i
          else Real.exp (2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i : Euc5) =
          insertCoord k (0, (s_q / 5) * Real.exp (-2 * t - 1 / 5)) := fun t => by
        ext i; by_cases hik : i = k
        · subst hik; simp [insertCoord_apply_same, Nat.lt_succ_self, ← Real.exp_add]; ring_nf
        · rw [insertCoord_apply_ne k hik, insertCoord_apply_ne k hik]; split_ifs <;> simp
      have hstay : ∀ t ∈ Set.Icc (-t_bk) (0 : ℝ), (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i
          else Real.exp (2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
        rw [hvec t, Metric.mem_closedBall, dist_zero_right]
        refine (norm_insertCoord_le k 0 _).trans ?_
        rw [norm_zero, zero_add, abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
        have he_le : Real.exp (-2 * t - 1 / 5) ≤ 5 := by
          calc Real.exp (-2 * t - 1 / 5) ≤ Real.exp (2 * D.t_in) := Real.exp_le_exp.mpr (by dsimp [t_bk] at ht; linarith only [ht.1])
            _ = 5 := D.hetin_pos
        nlinarith only [he_le, hsq, hsq_lt, hrq]
      have hΦ0 := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
        hrq D.hφq'_ma D.hcb_q' hφq'_W₀ D.hφq'_X (by linarith only [htbk_pos]) le_rfl hstay
      have heq := flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        (by linarith only [htbk_pos]) (by linarith only [htbk_pos]) le_rfl (hΦ₀0 _) fun s hs => by
        refine ⟨(hΦ0 s ⟨hs.1.le, hs.2.le⟩).2, fun hk => ?_⟩
        rw [(hΦ0 s ⟨hs.1.le, hs.2.le⟩).1, hvec s] at hk
        obtain ⟨yK, hyK_ball, hzEq, hyK_gt⟩ := hK_zk _ hk
        have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' (by simpa [hvec s] using hstay s ⟨hs.1.le, hs.2.le⟩))
          (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
        have hkEq : (s_q / 5) * Real.exp (-2 * s - 1 / 5) = yK k := by
          have := congrArg (fun v : Euc5 => v k) hy_eq; rwa [insertCoord_apply_same] at this
        have he_lt : Real.exp (-2 * s - 1 / 5) < 5 := by
          calc Real.exp (-2 * s - 1 / 5) < Real.exp (2 * D.t_in) := Real.exp_lt_exp.mpr (by dsimp [t_bk] at hs; linarith only [hs.1])
            _ = 5 := D.hetin_pos
        nlinarith only [hkEq, hyK_gt, he_lt, hsq]
      rw [show T_big / 2 - D.t_in = (-t_bk) + t₀ by dsimp [t_bk, t₀]; ring, ← D.hΦs_add, hstep_Q,
        heq (-t_bk) ⟨le_rfl, by linarith only [htbk_pos]⟩, (hΦ0 (-t_bk) ⟨le_rfl, by linarith only [htbk_pos]⟩).1, hvec (-t_bk)]
      congr 2; rw [show -2 * (-t_bk) - 1 / 5 = 2 * D.t_in by dsimp [t_bk]; ring, D.hetin_pos]; ring
    calc D.Φ_str (-D.T_base) (D.φ_q'.symm (insertCoord k (0, s_q)))
        = D.Φ_str (-D.T_base) (D.Φ_str (T_big / 2 - D.t_in) (ψ_ch.symm (EuclideanSpace.single k 0))) := by rw [← hstep_Q']
      _ = D.Φ_str (-(T_big / 2)) (ψ_ch.symm (EuclideanSpace.single k 0)) := by
          rw [D.hΦs_add]; congr 1; dsimp [T_big]; ring
      _ = φ_p.symm (insertCoord k (0, s_p)) := hstep_P'
  -- Also record `D.Φ_str (-(T_big/2)) (ψ_ch.symm 0)` and `D.Φ_str (T_big/2) (ψ_ch.symm 0)` for the spine `F`-bounds!
  have hstep_P_half : D.Φ_str (-(T_big / 2)) (ψ_ch.symm (EuclideanSpace.single k 0)) = φ_p.symm (insertCoord k (0, s_p)) := by
    let t₀ : ℝ := T_big / 2 + 1 / 10
    have hlt_xp : rk 0 (-t₀) < -Real.tanh (T_big / 2) := by
      rw [hrk0_tanh, Real.tanh_neg]; exact neg_lt_neg (Real.strictMono_tanh (by dsimp [t₀]; linarith))
    have hstep_P : D.Φ_str (-t₀) (ψ_ch.symm (EuclideanSpace.single k 0)) = φ_p.symm (insertCoord k (0, s_p * Real.exp (-(1 / 5 : ℝ)))) := by
      rw [(hspine_flow 0 ⟨by norm_num, by norm_num⟩ (-t₀)).1]
      have htgt := hsingle_tgt (rk 0 (-t₀)) (by
        have hI := (hspine_flow 0 ⟨by norm_num, by norm_num⟩ (-t₀)).2.1
        rw [abs_le]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)
      rw [hψ_P _ htgt (by simpa [EuclideanSpace.single_apply] using hlt_xp), hdrop0, hexp0]
      congr 2; rw [EuclideanSpace.single_apply, if_pos rfl]
      have hrat := (tanh_ratio_identities (2 * t₀)).2.2.1
      rw [show 2 * t₀ / 2 = t₀ by ring] at hrat
      dsimp [mobiusSP]; rw [hrk0_tanh, Real.tanh_neg, hrat, mul_assoc, ← Real.exp_add]
      congr 2; dsimp [t₀]; ring
    have hvec : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 then Real.exp (-2 * t) * insertCoord k (0, s_p * Real.exp (-(1 / 5 : ℝ))) i
        else Real.exp (2 * t) * insertCoord k (0, s_p * Real.exp (-(1 / 5 : ℝ))) i : Euc5) =
        insertCoord k (0, s_p * Real.exp (2 * t - 1 / 5)) := fun t => by
      ext i; by_cases hik : i = k
      · subst hik; simp [insertCoord_apply_same, lt_irrefl, ← Real.exp_add]; ring_nf
      · rw [insertCoord_apply_ne k hik, insertCoord_apply_ne k hik]; split_ifs <;> simp
    have hf := (flow_morseGrad2_chart_5d D.hXstrcut_eq D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
      hrp hφp_ma hcb_p hφp_W₀ hφp_Xstr le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 10) (fun t ht => by
        rw [hvec t, Metric.mem_closedBall, dist_zero_right]
        refine (norm_insertCoord_le k 0 _).trans ?_
        rw [norm_zero, zero_add, abs_of_pos (mul_pos hsp (Real.exp_pos _))]
        have he1 : Real.exp (2 * t - 1 / 5) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht.2])
        nlinarith only [he1, hsp, hsp_lt, hrp]) (1 / 10) ⟨by norm_num, le_rfl⟩).1
    rw [hvec, show 2 * (1 / 10 : ℝ) - 1 / 5 = 0 by ring, Real.exp_zero, mul_one] at hf
    rw [show -(T_big / 2) = 1 / 10 + (-t₀) by dsimp [t₀]; ring, ← D.hΦs_add, hstep_P]; exact hf
  have hstep_Q_half : D.Φ_str (T_big / 2) (ψ_ch.symm (EuclideanSpace.single k 0)) = D.φ_q'.symm (insertCoord k (0, s_q / 5)) := by
    let t₀ : ℝ := T_big / 2 + 1 / 10
    have hgt_xq : Real.tanh (T_big / 2) < rk 0 t₀ := by
      rw [hrk0_tanh]; exact Real.strictMono_tanh (by dsimp [t₀]; linarith)
    have hstep_Q : D.Φ_str t₀ (ψ_ch.symm (EuclideanSpace.single k 0)) = D.φ_q'.symm (insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ)))) := by
      rw [(hspine_flow 0 ⟨by norm_num, by norm_num⟩ t₀).1]
      have htgt := hsingle_tgt (rk 0 t₀) (by
        have hI := (hspine_flow 0 ⟨by norm_num, by norm_num⟩ t₀).2.1
        rw [abs_le]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)
      rw [hψ_Q _ htgt (by simpa [EuclideanSpace.single_apply] using hgt_xq), hdrop0, hexp0]
      congr 2; rw [EuclideanSpace.single_apply, if_pos rfl]
      have hrat := (tanh_ratio_identities (2 * t₀)).2.2.2.2
      rw [show 2 * t₀ / 2 = t₀ by ring] at hrat
      dsimp [mobiusSQ]; rw [hrk0_tanh, hrat, mul_assoc, ← Real.exp_add]
      congr 2; dsimp [t₀]; ring
    have hvec : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i
        else Real.exp (2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i : Euc5) =
        insertCoord k (0, (s_q / 5) * Real.exp (-2 * t - 1 / 5)) := fun t => by
      ext i; by_cases hik : i = k
      · subst hik; simp [insertCoord_apply_same, Nat.lt_succ_self, ← Real.exp_add]; ring_nf
      · rw [insertCoord_apply_ne k hik, insertCoord_apply_ne k hik]; split_ifs <;> simp
    have hstay : ∀ t ∈ Set.Icc (-(1 / 10 : ℝ)) (0 : ℝ), (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i
        else Real.exp (2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
      rw [hvec t, Metric.mem_closedBall, dist_zero_right]
      refine (norm_insertCoord_le k 0 _).trans ?_
      rw [norm_zero, zero_add, abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
      have he1 : Real.exp (-2 * t - 1 / 5) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht.1])
      nlinarith only [he1, hsq, hsq_lt, hrq]
    have hΦ0 := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
      hrq D.hφq'_ma D.hcb_q' hφq'_W₀ D.hφq'_X (by norm_num) le_rfl hstay
    have heq := flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
      D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
      (by norm_num) (by norm_num) le_rfl (hΦ₀0 _) fun s hs => by
      refine ⟨(hΦ0 s ⟨hs.1.le, hs.2.le⟩).2, fun hk => ?_⟩
      rw [(hΦ0 s ⟨hs.1.le, hs.2.le⟩).1, hvec s] at hk
      obtain ⟨yK, hyK_ball, hzEq, hyK_gt⟩ := hK_zk _ hk
      have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' (by simpa [hvec s] using hstay s ⟨hs.1.le, hs.2.le⟩))
        (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
      have hkEq : (s_q / 5) * Real.exp (-2 * s - 1 / 5) = yK k := by
        have := congrArg (fun v : Euc5 => v k) hy_eq; rwa [insertCoord_apply_same] at this
      have he1 : Real.exp (-2 * s - 1 / 5) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs.1])
      nlinarith only [hkEq, hyK_gt, he1, hsq]
    rw [show T_big / 2 = -(1 / 10 : ℝ) + t₀ by dsimp [t₀]; ring, ← D.hΦs_add, hstep_Q,
      heq (-(1 / 10 : ℝ)) ⟨le_rfl, by norm_num⟩, (hΦ0 (-(1 / 10 : ℝ)) ⟨le_rfl, by norm_num⟩).1, hvec (-(1 / 10 : ℝ))]
    congr 2; rw [show -2 * -(1 / 10 : ℝ) - 1 / 5 = 0 by ring, Real.exp_zero, mul_one]
  refine ⟨hγ₀_str, ?_, ?_, ?_, ?_⟩
  · -- Part 2: `x ∈ (-1, 1 + 2δ/3]`, `t ≥ 0` ⇒ `F (D.Φ_str t (ψ_ch.symm (single k x))) ≤ F q`!
    intro x hx t ht
    by_cases hx1 : x < 1
    · have hIoo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hx.1, hx1⟩
      -- Pick `T₁ ≥ t` large enough so `rk x T₁ > tanh(T_big / 2)` (Piece Q)!
      let T₁ : ℝ := max t ((1 / 2 : ℝ) * Real.log (((1 - x) / (1 + x)) * Real.exp (T_big + 1)))
      have hT1_ge : t ≤ T₁ := le_max_left _ _
      have hle_F : F (D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x))) ≤ F (D.Φ_str T₁ (ψ_ch.symm (EuclideanSpace.single k x))) :=
        flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve hT1_ge fun s _ => by
          rw [(hspine_flow x ⟨hx.1.le, hx1.le⟩ s).1]
          have hI := (hspine_flow x ⟨hx.1.le, hx1.le⟩ s).2.1
          exact hψ_W₀ (ψ_ch.map_target (hsingle_tgt _ (by rw [abs_le]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)))
      have hrk_gt : Real.tanh (T_big / 2) < rk x T₁ := by
        have hrat_pos : 0 < ((1 - x) / (1 + x)) * Real.exp (T_big + 1) := mul_pos (div_pos (by linarith only [hx1]) (by linarith only [hx.1])) (Real.exp_pos _)
        have he_ge : ((1 - x) / (1 + x)) * Real.exp (T_big + 1) ≤ Real.exp (2 * T₁) := by
          have h1 : (1 / 2 : ℝ) * Real.log (((1 - x) / (1 + x)) * Real.exp (T_big + 1)) ≤ T₁ := le_max_right _ _
          calc ((1 - x) / (1 + x)) * Real.exp (T_big + 1) = Real.exp (Real.log (((1 - x) / (1 + x)) * Real.exp (T_big + 1))) := (Real.exp_log hrat_pos).symm
            _ ≤ Real.exp (2 * T₁) := Real.exp_le_exp.mpr (by linarith only [h1])
        have hmul : (1 - x) * Real.exp (T_big + 1) ≤ (1 + x) * Real.exp (2 * T₁) := by
          have h1 := mul_le_mul_of_nonneg_left he_ge (show 0 ≤ 1 + x by linarith only [hx.1])
          convert h1 using 1; field_simp [(show 1 + x ≠ 0 by linarith only [hx.1])]
        have hth := (tanh_ratio_identities T_big).2.2.2.1
        have hxq_I := (tanh_ratio_identities T_big).2.1
        have hden : 0 < (1 + x) * Real.exp (2 * T₁) + (1 - x) := by nlinarith only [hx.1, hx1, Real.exp_pos (2 * T₁)]
        dsimp [rk]; rw [lt_div_iff₀ hden]
        have h1 : Real.exp T_big < Real.exp (T_big + 1) := Real.exp_lt_exp.mpr (by linarith)
        have h2 : (1 + Real.tanh (T_big / 2)) / (1 - Real.tanh (T_big / 2)) < Real.exp (T_big + 1) := by linarith only [hth, h1]
        have h3 : (1 - x) * (1 + Real.tanh (T_big / 2)) < (1 - Real.tanh (T_big / 2)) * ((1 - x) * Real.exp (T_big + 1)) := by
          have := (div_lt_iff₀ (show 0 < 1 - Real.tanh (T_big / 2) by linarith only [hxq_I.2])).mp h2
          nlinarith only [this, hx1]
        nlinarith only [h3, hmul, hxq_I.2]
      have hI1 := (hspine_flow x ⟨hx.1.le, hx1.le⟩ T₁).2.2 hIoo
      have hT1_eq : D.Φ_str T₁ (ψ_ch.symm (EuclideanSpace.single k x)) =
          D.φ_q'.symm (insertCoord k (0, mobiusSQ (s_q / 5) T_big (rk x T₁))) := by
        rw [(hspine_flow x ⟨hx.1.le, hx1.le⟩ T₁).1]
        have htgt := hsingle_tgt (rk x T₁) (by rw [abs_le]; exact ⟨by linarith only [hI1.1, hδbox, hδle], by linarith only [hI1.2, hδbox, hδle]⟩)
        rw [hψ_Q _ htgt (by simpa [EuclideanSpace.single_apply] using hrk_gt), hdrop0, hexp0, EuclideanSpace.single_apply, if_pos rfl]
      have hzk_lt : |mobiusSQ (s_q / 5) T_big (rk x T₁)| < s_q / 5 := by
        have hpos : 0 < mobiusSQ (s_q / 5) T_big (rk x T₁) := by
          dsimp [mobiusSQ]; exact mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (div_pos (by linarith only [hI1.2]) (by linarith only [hI1.1]))
        rw [abs_of_pos hpos]; dsimp [mobiusSQ]
        have hrat_lt : (1 - rk x T₁) / (1 + rk x T₁) < Real.exp (-T_big) := by
          rw [← (tanh_ratio_identities T_big).2.2.2.2]
          have h1 := (tanh_ratio_identities T_big).2.1
          rw [div_lt_div_iff₀ (by linarith only [hI1.1]) (by linarith only [h1.1])]; nlinarith only [hrk_gt]
        have hmul := mul_lt_mul_of_pos_left hrat_lt (mul_pos (show 0 < s_q / 5 by positivity) (Real.exp_pos T_big))
        rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
      have hcb_q1 : insertCoord k (0, mobiusSQ (s_q / 5) T_big (rk x T₁)) ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hzk_lt, hsq_lt, hrq])
      have hF1_le : F (D.Φ_str T₁ (ψ_ch.symm (EuclideanSpace.single k x))) ≤ F q := by
        rw [hT1_eq, D.hφq'_F _ hcb_q1]; rw [morseQuad_eq_sum_ite]
        rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
        simp [Nat.lt_succ_self, sq_nonneg]
      exact hle_F.trans hF1_le
    · push Not at hx1
      have hgt_xq : Real.tanh (T_big / 2) < x := (tanh_ratio_identities T_big).2.1.2.trans_le hx1
      have htgt := hsingle_tgt x (by rw [abs_le]; exact ⟨by linarith only [hx1, hδbox, hδle], by linarith only [hx.2, hδbox, hδle]⟩)
      have hx_eq : ψ_ch.symm (EuclideanSpace.single k x) = D.φ_q'.symm (insertCoord k (0, mobiusSQ (s_q / 5) T_big x)) := by
        rw [hψ_Q _ htgt (by simpa [EuclideanSpace.single_apply] using hgt_xq), hdrop0, hexp0, EuclideanSpace.single_apply, if_pos rfl]
      let z_k : ℝ := mobiusSQ (s_q / 5) T_big x
      have hzk_np : z_k ≤ 0 := by
        dsimp [z_k, mobiusSQ]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (Real.exp_pos _).le)
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx1]) (by linarith only [hx1]))
      have hzk_bd : |z_k| < r_q / 2 := by
        have hmono : mobiusSQ (s_q / 5) T_big (1 + 2 * δ_box / 3) ≤ z_k := by
          dsimp [z_k, mobiusSQ]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by linarith only [hδbox]) (by linarith only [hx1])]; nlinarith only [hx.2]
        rw [abs_of_nonpos hzk_np]
        have h1 : |mobiusSQ (s_q / 5) T_big (1 + 2 * δ_box / 3)| = -mobiusSQ (s_q / 5) T_big (1 + 2 * δ_box / 3) :=
          abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hδbox]) (by linarith only [hδbox])))
        linarith only [hmono, h1, hsq_mob]
      have hvec : ∀ s : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 + 1 then Real.exp (-2 * s) * insertCoord k (0, z_k) i
          else Real.exp (2 * s) * insertCoord k (0, z_k) i : Euc5) = insertCoord k (0, Real.exp (-2 * s) * z_k) := fun s => by
        ext i; by_cases hik : i = k
        · subst hik; simp [insertCoord_apply_same, Nat.lt_succ_self]
        · rw [insertCoord_apply_ne k hik, insertCoord_apply_ne k hik]; split_ifs <;> simp
      have hstay : ∀ s ∈ Set.Icc (0 : ℝ) t, (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 + 1 then Real.exp (-2 * s) * insertCoord k (0, z_k) i
          else Real.exp (2 * s) * insertCoord k (0, z_k) i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun s hs => by
        rw [hvec s, Metric.mem_closedBall, dist_zero_right]
        refine (norm_insertCoord_le k 0 _).trans ?_
        rw [norm_zero, zero_add, abs_mul, abs_of_pos (Real.exp_pos _)]
        have he1 : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs.1])
        nlinarith only [he1, hzk_bd, abs_nonneg z_k, hrq]
      have hΦ0 := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
        hrq D.hφq'_ma D.hcb_q' hφq'_W₀ D.hφq'_X le_rfl ht hstay
      have heq := flow_eq_of_avoid_Ioo_5d (fun w hwW hwK => by rw [D.hXstrcut_eq w hwW, D.hXstr_out w hwK, hXcut₀_eq w hwW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        ht le_rfl ht (hΦ₀0 _) fun s hs => by
        refine ⟨(hΦ0 s ⟨hs.1.le, hs.2.le⟩).2, fun hk => ?_⟩
        rw [(hΦ0 s ⟨hs.1.le, hs.2.le⟩).1, hvec s] at hk
        obtain ⟨yK, hyK_ball, hzEq, hyK_gt⟩ := hK_zk _ hk
        have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' (by simpa [hvec s] using hstay s ⟨hs.1.le, hs.2.le⟩))
          (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
        have hkEq : Real.exp (-2 * s) * z_k = yK k := by
          have := congrArg (fun v : Euc5 => v k) hy_eq; rwa [insertCoord_apply_same] at this
        have hnp : Real.exp (-2 * s) * z_k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hzk_np
        linarith only [hkEq, hyK_gt, hnp, hsq]
      rw [hx_eq, heq t ⟨ht, le_rfl⟩, (hΦ0 t ⟨ht, le_rfl⟩).1, hvec t, D.hφq'_F _ (by simpa [hvec t] using hstay t ⟨ht, le_rfl⟩)]
      rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp [Nat.lt_succ_self, sq_nonneg]
  · -- Part 3: `x ∈ [-(1 + 2δ/3), 1)`, `t ≤ 0` ⇒ `F p ≤ F (D.Φ_str t (ψ_ch.symm (single k x)))`!
    intro x hx t ht
    by_cases hxm1 : -1 < x
    · have hIoo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hxm1, hx.2⟩
      let T₁ : ℝ := min t ((1 / 2 : ℝ) * Real.log (((1 - x) / (1 + x)) * Real.exp (-(T_big + 1))))
      have hT1_le : T₁ ≤ t := min_le_left _ _
      have hle_F : F (D.Φ_str T₁ (ψ_ch.symm (EuclideanSpace.single k x))) ≤ F (D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x))) :=
        flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve hT1_le fun s _ => by
          rw [(hspine_flow x ⟨hxm1.le, hx.2.le⟩ s).1]
          have hI := (hspine_flow x ⟨hxm1.le, hx.2.le⟩ s).2.1
          exact hψ_W₀ (ψ_ch.map_target (hsingle_tgt _ (by rw [abs_le]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)))
      have hrk_lt : rk x T₁ < -Real.tanh (T_big / 2) := by
        have hrat_pos : 0 < ((1 - x) / (1 + x)) * Real.exp (-(T_big + 1)) := mul_pos (div_pos (by linarith only [hx.2]) (by linarith only [hxm1])) (Real.exp_pos _)
        have he_le : Real.exp (2 * T₁) ≤ ((1 - x) / (1 + x)) * Real.exp (-(T_big + 1)) := by
          have h1 : T₁ ≤ (1 / 2 : ℝ) * Real.log (((1 - x) / (1 + x)) * Real.exp (-(T_big + 1))) := min_le_right _ _
          calc Real.exp (2 * T₁) ≤ Real.exp (Real.log (((1 - x) / (1 + x)) * Real.exp (-(T_big + 1)))) := Real.exp_le_exp.mpr (by linarith only [h1])
            _ = _ := Real.exp_log hrat_pos
        have hmul : (1 + x) * Real.exp (2 * T₁) ≤ (1 - x) * Real.exp (-(T_big + 1)) := by
          have h1 := mul_le_mul_of_nonneg_left he_le (show 0 ≤ 1 + x by linarith only [hxm1])
          convert h1 using 1; field_simp [(show 1 + x ≠ 0 by linarith only [hxm1])]
        have hth := (tanh_ratio_identities T_big).2.2.1
        have hxp_I := (tanh_ratio_identities T_big).1
        have hden : 0 < (1 + x) * Real.exp (2 * T₁) + (1 - x) := by nlinarith only [hxm1, hx.2, Real.exp_pos (2 * T₁)]
        dsimp [rk]; rw [div_lt_iff₀ hden]
        have h1 : Real.exp (-(T_big + 1)) < Real.exp (-T_big) := Real.exp_lt_exp.mpr (by linarith)
        have h2 : Real.exp (-(T_big + 1)) < (1 + -Real.tanh (T_big / 2)) / (1 - -Real.tanh (T_big / 2)) := by linarith only [hth, h1]
        have h3 : (1 - -Real.tanh (T_big / 2)) * ((1 - x) * Real.exp (-(T_big + 1))) < (1 - x) * (1 + -Real.tanh (T_big / 2)) := by
          have := (lt_div_iff₀ (show 0 < 1 - -Real.tanh (T_big / 2) by linarith only [hxp_I.2])).mp h2
          nlinarith only [this, hx.2]
        nlinarith only [h3, hmul, hxp_I.2]
      have hI1 := (hspine_flow x ⟨hxm1.le, hx.2.le⟩ T₁).2.2 hIoo
      have hT1_eq : D.Φ_str T₁ (ψ_ch.symm (EuclideanSpace.single k x)) =
          φ_p.symm (insertCoord k (0, mobiusSP s_p T_big (rk x T₁))) := by
        rw [(hspine_flow x ⟨hxm1.le, hx.2.le⟩ T₁).1]
        have htgt := hsingle_tgt (rk x T₁) (by rw [abs_le]; exact ⟨by linarith only [hI1.1, hδbox, hδle], by linarith only [hI1.2, hδbox, hδle]⟩)
        rw [hψ_P _ htgt (by simpa [EuclideanSpace.single_apply] using hrk_lt), hdrop0, hexp0, EuclideanSpace.single_apply, if_pos rfl]
      have hzk_lt : |mobiusSP s_p T_big (rk x T₁)| < s_p := by
        have hpos : 0 < mobiusSP s_p T_big (rk x T₁) := by
          dsimp [mobiusSP]; exact mul_pos (mul_pos hsp (Real.exp_pos _)) (div_pos (by linarith only [hI1.1]) (by linarith only [hI1.2]))
        rw [abs_of_pos hpos]; dsimp [mobiusSP]
        have hrat_lt : (1 + rk x T₁) / (1 - rk x T₁) < Real.exp (-T_big) := by
          rw [← (tanh_ratio_identities T_big).2.2.1]
          have h1 := (tanh_ratio_identities T_big).1
          rw [div_lt_div_iff₀ (by linarith only [hI1.2]) (by linarith only [h1.2])]; nlinarith only [hrk_lt]
        have hmul := mul_lt_mul_of_pos_left hrat_lt (mul_pos hsp (Real.exp_pos T_big))
        rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
      have hcb_p1 : insertCoord k (0, mobiusSP s_p T_big (rk x T₁)) ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hzk_lt, hsp_lt, hrp])
      have hFp_le : F p ≤ F (D.Φ_str T₁ (ψ_ch.symm (EuclideanSpace.single k x))) := by
        rw [hT1_eq, hφp_F _ hcb_p1]; rw [morseQuad_eq_sum_ite]
        rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
        simp [lt_irrefl, sq_nonneg]
      exact hFp_le.trans hle_F
    · push Not at hxm1
      have hlt_xp : x < -Real.tanh (T_big / 2) := hxm1.trans_lt (tanh_ratio_identities T_big).1.1
      have htgt := hsingle_tgt x (by rw [abs_le]; exact ⟨by linarith only [hx.1, hδbox, hδle], by linarith only [hxm1, hδbox, hδle]⟩)
      have hx_eq : ψ_ch.symm (EuclideanSpace.single k x) = φ_p.symm (insertCoord k (0, mobiusSP s_p T_big x)) := by
        rw [hψ_P _ htgt (by simpa [EuclideanSpace.single_apply] using hlt_xp), hdrop0, hexp0, EuclideanSpace.single_apply, if_pos rfl]
      let z_k : ℝ := mobiusSP s_p T_big x
      have hzk_np : z_k ≤ 0 := by
        dsimp [z_k, mobiusSP]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsp.le (Real.exp_pos _).le)
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [hxm1]) (by linarith only [hxm1]))
      have hzk_bd : |z_k| < r_p / 2 := by
        have hmono : mobiusSP s_p T_big (-(1 + 2 * δ_box / 3)) ≤ z_k := by
          dsimp [z_k, mobiusSP]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by linarith only [hδbox]) (by linarith only [hxm1])]; nlinarith only [hx.1]
        rw [abs_of_nonpos hzk_np]
        have h1 : |mobiusSP s_p T_big (-(1 + 2 * δ_box / 3))| = -mobiusSP s_p T_big (-(1 + 2 * δ_box / 3)) :=
          abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hδbox]) (by linarith only [hδbox])))
        linarith only [hmono, h1, hsp_mob]
      have hvec : ∀ s : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 then Real.exp (-2 * s) * insertCoord k (0, z_k) i
          else Real.exp (2 * s) * insertCoord k (0, z_k) i : Euc5) = insertCoord k (0, Real.exp (2 * s) * z_k) := fun s => by
        ext i; by_cases hik : i = k
        · subst hik; simp [insertCoord_apply_same, lt_irrefl]
        · rw [insertCoord_apply_ne k hik, insertCoord_apply_ne k hik]; split_ifs <;> simp
      have hstay : ∀ s ∈ Set.Icc t (0 : ℝ), (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 then Real.exp (-2 * s) * insertCoord k (0, z_k) i
          else Real.exp (2 * s) * insertCoord k (0, z_k) i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_p := fun s hs => by
        rw [hvec s, Metric.mem_closedBall, dist_zero_right]
        refine (norm_insertCoord_le k 0 _).trans ?_
        rw [norm_zero, zero_add, abs_mul, abs_of_pos (Real.exp_pos _)]
        have he1 : Real.exp (2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs.2])
        nlinarith only [he1, hzk_bd, abs_nonneg z_k, hrp]
      have hf := (flow_morseGrad2_chart_5d D.hXstrcut_eq D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
        hrp hφp_ma hcb_p hφp_W₀ hφp_Xstr ht le_rfl hstay t ⟨le_rfl, ht⟩).1
      rw [hx_eq, hf, hvec t, hφp_F _ (by simpa [hvec t] using hstay t ⟨le_rfl, ht⟩)]
      rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp [lt_irrefl, sq_nonneg]
  · -- Part 4: `x ∈ [-tanh(T_big/2), 1)` ⇒ `F p + s_p² ≤ F (ψ_ch.symm (single k x))`!
    intro x hx
    have hx_gt : -1 < x := (tanh_ratio_identities T_big).1.1.trans_le hx.1
    let t_x : ℝ := (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))
    have htx_ge : -(T_big / 2) ≤ t_x := by
      have h1 : Real.exp (-T_big) ≤ (1 + x) / (1 - x) := by
        rw [← (tanh_ratio_identities T_big).2.2.1]
        have hI := (tanh_ratio_identities T_big).1
        rw [div_le_div_iff₀ (by linarith only [hI.2]) (by linarith only [hx.2])]; nlinarith only [hx.1]
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2; dsimp [t_x]; linarith only [h2]
    have hrk_eq : rk 0 t_x = x := by
      have hrat : 0 < (1 + x) / (1 - x) := div_pos (by linarith only [hx_gt]) (by linarith only [hx.2])
      dsimp [rk]; rw [show 2 * t_x = Real.log ((1 + x) / (1 - x)) by dsimp [t_x]; ring, Real.exp_log hrat]
      field_simp [(show 1 - x ≠ 0 by linarith only [hx.2]), (show (1 + x) + (1 - x) ≠ 0 by linarith)]; ring
    have hle := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve htx_ge fun s _ => by
      rw [(hspine_flow 0 ⟨by norm_num, by norm_num⟩ s).1]
      have hI := (hspine_flow 0 ⟨by norm_num, by norm_num⟩ s).2.1
      exact hψ_W₀ (ψ_ch.map_target (hsingle_tgt _ (by rw [abs_le]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)))
    rw [hstep_P_half, (hspine_flow 0 ⟨by norm_num, by norm_num⟩ t_x).1, hrk_eq] at hle
    have hFsp : F (φ_p.symm (insertCoord k (0, s_p))) = F p + s_p ^ 2 := by
      have hcb : insertCoord k (0, s_p) ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add, abs_of_pos hsp]; linarith only [hsp_lt, hrp])
      rw [hφp_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp [lt_irrefl, insertCoord_apply_same]
    linarith only [hle, hFsp]
  · -- Part 5: `x ∈ (-1, tanh(T_big/2)]` ⇒ `F (ψ_ch.symm (single k x)) ≤ F q - (s_q / 5)²`!
    intro x hx
    have hx_lt : x < 1 := hx.2.trans_lt (tanh_ratio_identities T_big).2.1.2
    let t_x : ℝ := (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))
    have htx_le : t_x ≤ T_big / 2 := by
      have h1 : (1 + x) / (1 - x) ≤ Real.exp T_big := by
        rw [← (tanh_ratio_identities T_big).2.2.2.1]
        have hI := (tanh_ratio_identities T_big).2.1
        rw [div_le_div_iff₀ (by linarith only [hx_lt]) (by linarith only [hI.2])]; nlinarith only [hx.2]
      have h2 := Real.log_le_log (div_pos (by linarith only [hx.1]) (by linarith only [hx_lt])) h1
      rw [Real.log_exp] at h2; dsimp [t_x]; linarith only [h2]
    have hrk_eq : rk 0 t_x = x := by
      have hrat : 0 < (1 + x) / (1 - x) := div_pos (by linarith only [hx.1]) (by linarith only [hx_lt])
      dsimp [rk]; rw [show 2 * t_x = Real.log ((1 + x) / (1 - x)) by dsimp [t_x]; ring, Real.exp_log hrat]
      field_simp [(show 1 - x ≠ 0 by linarith only [hx_lt]), (show (1 + x) + (1 - x) ≠ 0 by linarith)]; ring
    have hle := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve htx_le fun s _ => by
      rw [(hspine_flow 0 ⟨by norm_num, by norm_num⟩ s).1]
      have hI := (hspine_flow 0 ⟨by norm_num, by norm_num⟩ s).2.1
      exact hψ_W₀ (ψ_ch.map_target (hsingle_tgt _ (by rw [abs_le]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)))
    rw [hstep_Q_half, (hspine_flow 0 ⟨by norm_num, by norm_num⟩ t_x).1, hrk_eq] at hle
    have hFsq : F (D.φ_q'.symm (insertCoord k (0, s_q / 5))) = F q - (s_q / 5) ^ 2 := by
      have hcb : insertCoord k (0, s_q / 5) ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add, abs_of_pos (by positivity)]; linarith only [hsq_lt, hrq])
      rw [D.hφq'_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp [Nat.lt_succ_self, insertCoord_apply_same]; ring
    linarith only [hle, hFsq]

/-- Compactness tube helper: if every `z` in compact `C` has a forward (resp. backward) `Φ`-orbit
reaching `{b < F}` (resp. `{F < a}`) inside `W₀ \ S_core`, then an open neighborhood `U ⊇ C` and
`ρ₀ > 0` exist such that every `w ∈ U` transits in `W₀ \ K_box(ρ)` for every `0 < ρ ≤ ρ₀`! -/
private lemma exists_open_avoiding_spine_of_compact_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : Continuous F)
    {W₀ C : Set M} (hW₀_open : IsOpen W₀) (hC_cpt : IsCompact C)
    {Φ : ℝ → M → M} (hΦ_cont : Continuous (Function.uncurry Φ))
    {k : Fin 5} {R_ch δ_x δ_box : ℝ} (hRch : 0 < R_ch) (hδbox : 0 < δ_box) (hδle : δ_box ≤ δ_x)
    {ψ_ch : OpenPartialHomeomorph M Euc5}
    (hψ_tgt : ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x})
    {V_end : Set M} (hVend_open : IsOpen V_end) (fwd : Bool)
    (hC_tr : ∀ z ∈ C, ∃ T > 0,
      (∀ t ∈ (if fwd then Set.Icc (0 : ℝ) T else Set.Icc (-T) (0 : ℝ)),
        Φ t z ∈ W₀ ∧ Φ t z ∉ ψ_ch.symm '' {y : Euc5 | dropCoord k y = 0 ∧ |y k| ≤ 1 + 2 * δ_box / 3}) ∧
      Φ (if fwd then T else -T) z ∈ V_end) :
    ∃ (U : Set M) (ρ₀ : ℝ), IsOpen U ∧ C ⊆ U ∧ 0 < ρ₀ ∧ 2 * ρ₀ < R_ch ∧
      ∀ ρ > 0, ρ ≤ ρ₀ → ∀ w ∈ U, ∃ T > 0,
        (∀ t ∈ (if fwd then Set.Icc (0 : ℝ) T else Set.Icc (-T) (0 : ℝ)),
          Φ t w ∈ W₀ ∧ Φ t w ∉ ψ_ch.symm '' {y : Euc5 | cancelUSq k y ≤ ρ ^ 2 ∧ cancelVSq k y ≤ ρ ^ 2 ∧ |y k| ≤ 1 + 2 * δ_box / 3}) ∧
        Φ (if fwd then T else -T) w ∈ V_end := by
  classical
  let L_box : ℝ := 1 + 2 * δ_box / 3
  let B₀ : Set Euc5 := {y : Euc5 | dropCoord k y = 0 ∧ |y k| ≤ L_box}
  have hB₀_sub : B₀ ⊆ ψ_ch.target := fun y hy => by
    rw [hψ_tgt, hy.1, norm_zero]; exact ⟨hRch, by dsimp [L_box] at hy; linarith only [hy.2, hδbox, hδle]⟩
  have hB₀_cpt : IsCompact B₀ := by
    have hEq : B₀ = (fun x : ℝ => EuclideanSpace.single k x) '' Set.Icc (-L_box) L_box := by
      ext y; constructor
      · rintro ⟨hd, hk⟩
        refine ⟨y k, abs_le.mp hk, ?_⟩
        ext i; by_cases hik : i = k
        · subst hik; simp [EuclideanSpace.single_apply]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          have := congrArg (fun v : Euc4 => v j) hd
          simpa [dropCoord, EuclideanSpace.single_apply, k.succAbove_ne j] using this.symm
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by ext j; dsimp [dropCoord]; rw [EuclideanSpace.single_apply, if_neg (k.succAbove_ne j)],
          by simpa [EuclideanSpace.single_apply] using abs_le.mpr hx⟩
    rw [hEq]
    have hcont : Continuous (fun x : ℝ => (EuclideanSpace.single k x : Euc5)) := by
      have : (fun x : ℝ => (EuclideanSpace.single k x : Euc5)) = fun x => x • EuclideanSpace.single k (1 : ℝ) := by
        funext x; ext i; simp [EuclideanSpace.single_apply]
      rw [this]; exact continuous_id.smul continuous_const
    exact isCompact_Icc.image hcont
  have hloc : ∀ z ∈ C, ∃ (U_z : Set M) (r_z T_z : ℝ),
      IsOpen U_z ∧ z ∈ U_z ∧ 0 < r_z ∧ 2 * r_z < R_ch ∧ 0 < T_z ∧
      ∀ w ∈ U_z,
        (∀ t ∈ (if fwd then Set.Icc (0 : ℝ) T_z else Set.Icc (-T_z) (0 : ℝ)),
          Φ t w ∈ W₀ ∧ Φ t w ∉ ψ_ch.symm '' {y : Euc5 | cancelUSq k y ≤ r_z ^ 2 ∧ cancelVSq k y ≤ r_z ^ 2 ∧ |y k| ≤ L_box}) ∧
        Φ (if fwd then T_z else -T_z) w ∈ V_end := by
    intro z hz
    obtain ⟨T, hT_pos, hT_stay, hT_end⟩ := hC_tr z hz
    let I_T : Set ℝ := if fwd then Set.Icc (0 : ℝ) T else Set.Icc (-T) (0 : ℝ)
    have hIT_cpt : IsCompact I_T := by dsimp [I_T]; split_ifs <;> exact isCompact_Icc
    let K_orb : Set M := (fun t => Φ t z) '' I_T
    have hKorb_cpt : IsCompact K_orb := hIT_cpt.image (hΦ_cont.comp (continuous_id.prodMk continuous_const))
    have hO_euc : IsOpen (ψ_ch.target ∩ ψ_ch.symm ⁻¹' K_orbᶜ) :=
      ψ_ch.continuousOn_symm.isOpen_inter_preimage ψ_ch.open_target hKorb_cpt.isClosed.isOpen_compl
    have hB₀_O : B₀ ⊆ ψ_ch.target ∩ ψ_ch.symm ⁻¹' K_orbᶜ := fun y hy => ⟨hB₀_sub hy, by
      rintro ⟨t, ht, hEq⟩; exact (hT_stay t ht).2 ⟨y, hy, hEq⟩⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := hB₀_cpt.exists_thickening_subset_open hO_euc hB₀_O
    let r_z : ℝ := min (R_ch / 4) (ε / 4)
    have hrz_pos : 0 < r_z := lt_min (by positivity) (by positivity)
    have hrz_lt : 2 * r_z < R_ch := by have : r_z ≤ R_ch / 4 := min_le_left _ _; linarith only [this, hRch]
    let B_rz : Set Euc5 := {y : Euc5 | cancelUSq k y ≤ r_z ^ 2 ∧ cancelVSq k y ≤ r_z ^ 2 ∧ |y k| ≤ L_box}
    have hBrz_sub : B_rz ⊆ Metric.thickening ε B₀ := fun y hy => by
      rw [Metric.mem_thickening_iff]
      refine ⟨EuclideanSpace.single k (y k), ⟨by ext j; dsimp [dropCoord]; rw [EuclideanSpace.single_apply, if_neg (k.succAbove_ne j)],
        by simpa [EuclideanSpace.single_apply] using hy.2.2⟩, ?_⟩
      rw [dist_eq_norm]
      have hdiff : y - EuclideanSpace.single k (y k) = insertCoord k (dropCoord k y, 0) := by
        ext i; by_cases hik : i = k
        · subst hik; simp [EuclideanSpace.single_apply, insertCoord_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          simp [EuclideanSpace.single_apply, k.succAbove_ne j, insertCoord_apply_succAbove, dropCoord]
      rw [hdiff]
      have hnsq : ‖insertCoord k (dropCoord k y, 0)‖ ^ 2 = cancelUSq k y + cancelVSq k y := by
        rw [norm_sq_insertCoord, zero_pow (by norm_num), add_zero]
        have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
        have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
        have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
        linarith only [h1, hu, hv]
      have hrz_ε : r_z ≤ ε / 4 := min_le_right _ _
      have hlt2 : ‖insertCoord k (dropCoord k y, 0)‖ ^ 2 < ε ^ 2 := by nlinarith only [hnsq, hy.1, hy.2.1, hrz_pos, hrz_ε, hε_pos]
      nlinarith only [hlt2, norm_nonneg (insertCoord k (dropCoord k y, 0)), hε_pos]
    have hBrz_cpt : IsCompact B_rz := by
      have hcl : IsClosed B_rz :=
        (isClosed_le (contDiff_cancelUSq k).continuous continuous_const).inter
          ((isClosed_le (contDiff_cancelVSq k).continuous continuous_const).inter
            (isClosed_le (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const))
      have hbdd : B_rz ⊆ Metric.closedBall (0 : Euc5) (2 * r_z + L_box) := fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right, ← insertCoord_dropCoord k y]
        have hnsq : ‖dropCoord k y‖ ^ 2 ≤ 2 * r_z ^ 2 := by
          have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
          have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
          have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
          nlinarith only [h1, hu, hv, hy.1, hy.2.1]
        have hdn : ‖dropCoord k y‖ ≤ 2 * r_z := by nlinarith only [hnsq, norm_nonneg (dropCoord k y), hrz_pos]
        exact (norm_insertCoord_le k _ _).trans (by linarith only [hdn, hy.2.2])
      exact (isCompact_closedBall _ _).of_isClosed_subset hcl hbdd
    let K_rz : Set M := ψ_ch.symm '' B_rz
    have hKrz_cpt : IsCompact K_rz := hBrz_cpt.image_of_continuousOn (ψ_ch.continuousOn_symm.mono fun y hy => (hε_sub (hBrz_sub hy)).1)
    have hO_prod : IsOpen ((Function.uncurry Φ) ⁻¹' (W₀ \ K_rz)) := (hW₀_open.sdiff hKrz_cpt.isClosed).preimage hΦ_cont
    have hIT_in : I_T ×ˢ ({z} : Set M) ⊆ (Function.uncurry Φ) ⁻¹' (W₀ \ K_rz) := by
      rintro ⟨t, w⟩ ⟨ht, hw⟩; rw [Set.mem_singleton_iff] at hw; subst hw
      refine ⟨(hT_stay t ht).1, ?_⟩
      rintro ⟨y, hy, hEq⟩
      exact (hε_sub (hBrz_sub hy)).2 ⟨t, ht, hEq.symm⟩
    obtain ⟨U_t, U₁, _, hU₁_open, hI_Ut, hz₁, hU₁_sub⟩ := generalized_tube_lemma hIT_cpt isCompact_singleton hO_prod hIT_in
    have hOe : IsOpen {w : M | Φ (if fwd then T else -T) w ∈ V_end} :=
      hVend_open.preimage (hΦ_cont.comp (continuous_const.prodMk continuous_id))
    refine ⟨U₁ ∩ {w | Φ (if fwd then T else -T) w ∈ V_end}, r_z, T, hU₁_open.inter hOe, ⟨hz₁ rfl, hT_end⟩,
      hrz_pos, hrz_lt, hT_pos, fun w ⟨hw1, hwe⟩ => ⟨fun t ht => hU₁_sub ⟨hI_Ut ht, hw1⟩, hwe⟩⟩
  choose U_z r_z T_z hUz_open hz_U hrz_pos hrz_lt hTz_pos hUz_prop using fun z : C => hloc z.1 z.2
  obtain ⟨S, hS_cov⟩ := hC_cpt.elim_finite_subcover (fun z : C => U_z z) hUz_open
    fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hz_U ⟨w, hw⟩⟩
  by_cases hSne : S.Nonempty
  · obtain ⟨z_min, hzmin_S, hzmin_le⟩ := S.exists_min_image r_z hSne
    refine ⟨⋃ z ∈ S, U_z z, r_z z_min, isOpen_biUnion fun z _ => hUz_open z, hS_cov, hrz_pos z_min, hrz_lt z_min,
      fun ρ _ hρle w hw => ?_⟩
    obtain ⟨z, hzS, hwU⟩ := Set.mem_iUnion₂.mp hw
    have hρ_rz : ρ ≤ r_z z := hρle.trans (hzmin_le z hzS)
    refine ⟨T_z z, hTz_pos z, fun t ht => ⟨((hUz_prop z w hwU).1 t ht).1, ?_⟩, (hUz_prop z w hwU).2⟩
    rintro ⟨y, hy, hEq⟩
    exact ((hUz_prop z w hwU).1 t ht).2 ⟨y, ⟨hy.1.trans (pow_le_pow_left₀ (by linarith) hρ_rz 2),
      hy.2.1.trans (pow_le_pow_left₀ (by linarith) hρ_rz 2), hy.2.2⟩, hEq⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have hC_emp : C = ∅ := Set.subset_empty_iff.mp (by simpa [hSne] using hS_cov)
    exact ⟨∅, R_ch / 4, isOpen_empty, by simp [hC_emp], by positivity, by linarith only [hRch], fun _ _ _ _ h => h.elim⟩

/-- Shrink connecting-orbit cross-section parameters `(s_p, s_q) ↦ (s_p', s_q')` while preserving
`γ₀ ⊆ W₀`, `0 < X.lieDeriv F` along `γ₀`, and Poincaré transversality `htrans`. -/
private lemma shrink_connect_sections_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M}
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x) (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {r_p r_q s_p s_q s_p' s_q' T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4) (hsp' : 0 < s_p') (hsp'_le : s_p' ≤ s_p)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5) (hsq' : 0 < s_q') (hsq'_le : s_q' ≤ s_q)
    (hT₀ : 0 < T₀)
    (hX_pos : ∀ x ∈ W₀, x ≠ p → x ≠ q → 0 < X.lieDeriv F x)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hp_zero : φ_p.symm 0 = p) (hq_zero : φ_q.symm 0 = q)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ W₀)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (insertCoord k (0, s_p))) = φ_q.symm (insertCoord k (0, s_q)))
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))))
    (htrans : ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ w) (φ_p.symm (insertCoord k (w, s_p))) = φ_q.symm (insertCoord k (P w, s_q))) →
      ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0) :
    ∃ T₀' > 0,
      (∀ t ∈ Set.Icc (0 : ℝ) T₀', Φ₀ t (φ_p.symm (insertCoord k (0, s_p'))) ∈ W₀) ∧
      Φ₀ T₀' (φ_p.symm (insertCoord k (0, s_p'))) = φ_q.symm (insertCoord k (0, s_q')) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T₀', 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p'))))) ∧
      (∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
        0 < r_P → P 0 = 0 → τ 0 = T₀' → HasFDerivAt P L_P.toContinuousLinearMap 0 →
        (∀ w ∈ Metric.ball (0 : Euc4) r_P,
          Φ₀ (τ w) (φ_p.symm (insertCoord k (w, s_p'))) = φ_q.symm (insertCoord k (P w, s_q'))) →
        ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0) := by
  let t_p : ℝ := (1 / 2 : ℝ) * Real.log (s_p / s_p')
  let t_q : ℝ := (1 / 2 : ℝ) * Real.log (s_q / s_q')
  have htp_nn : 0 ≤ t_p := mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hsp').mpr hsp'_le))
  have htq_nn : 0 ≤ t_q := mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hsq').mpr hsq'_le))
  have hexp_tp : Real.exp (2 * t_p) = s_p / s_p' := by
    rw [show 2 * t_p = Real.log (s_p / s_p') by dsimp [t_p]; ring, Real.exp_log (div_pos hsp hsp')]
  have hexp_tq : Real.exp (2 * t_q) = s_q / s_q' := by
    rw [show 2 * t_q = Real.log (s_q / s_q') by dsimp [t_q]; ring, Real.exp_log (div_pos hsq hsq')]
  have hfp_seg : ∀ (w : Euc4) (hw : ‖w‖ ≤ r_p / 4 * Real.exp (-2 * t_p)),
      ∀ t ∈ Set.Icc (0 : ℝ) t_p,
        Φ₀ t (φ_p.symm (insertCoord k (w, s_p'))) = φ_p.symm (insertCoord k (expScale4 k t w, Real.exp (2 * t) * s_p')) ∧
        Φ₀ t (φ_p.symm (insertCoord k (w, s_p'))) ∈ W₀ := by
    intro w hw
    have hvec : ∀ t, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 then Real.exp (-2 * t) * insertCoord k (w, s_p') i else Real.exp (2 * t) * insertCoord k (w, s_p') i : Euc5) =
        insertCoord k (expScale4 k t w, Real.exp (2 * t) * s_p') := fun t => by
      ext i; by_cases hik : i = k
      · subst hik; simp [insertCoord_apply_same, lt_irrefl]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
        by_cases hlt : j.1 < k.1
        · have hj1 : (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; exact hlt
          simp [hj1, expScale4, projU4, projV4, hlt, not_le.mpr hlt]
        · have hj1 : ¬ (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1); omega
          simp [hj1, expScale4, projU4, projV4, hlt, not_lt.mp hlt]
    have hstay : ∀ t ∈ Set.Icc (0 : ℝ) t_p, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 then Real.exp (-2 * t) * insertCoord k (w, s_p') i else Real.exp (2 * t) * insertCoord k (w, s_p') i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_p := fun t ht => by
      rw [hvec t, Metric.mem_closedBall, dist_zero_right]
      have hwn : ‖expScale4 k t w‖ ≤ r_p / 2 := by
        have h1 : ‖expScale4 k t w‖ ≤ Real.exp (2 * t) * ‖w‖ := by
          have hsq' := norm_sq_add_projU4_projV4 k (expScale4 k t w)
          have hu : ‖projU4 k (expScale4 k t w)‖ = Real.exp (-2 * t) * ‖projU4 k w‖ := by
            dsimp [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hv : ‖projV4 k (expScale4 k t w)‖ = Real.exp (2 * t) * ‖projV4 k w‖ := by
            dsimp [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hle_e : Real.exp (-2 * t) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith only [ht.1])
          have hsum := norm_sq_add_projU4_projV4 k w
          have hsq_le : ‖expScale4 k t w‖ ^ 2 ≤ (Real.exp (2 * t) * ‖w‖) ^ 2 := by
            rw [hsq', hu, hv]; nlinarith only [hsum, hle_e, Real.exp_pos (-2 * t), Real.exp_pos (2 * t), norm_nonneg (projU4 k w), norm_nonneg (projV4 k w)]
          nlinarith only [hsq_le, norm_nonneg (expScale4 k t w), mul_nonneg (Real.exp_pos (2 * t)).le (norm_nonneg w)]
        have he_le : Real.exp (2 * t) ≤ Real.exp (2 * t_p) := Real.exp_le_exp.mpr (by linarith only [ht.2])
        have hprod : Real.exp (2 * t_p) * Real.exp (-2 * t_p) = 1 := by rw [← Real.exp_add]; simp
        calc ‖expScale4 k t w‖ ≤ Real.exp (2 * t) * ‖w‖ := h1
          _ ≤ Real.exp (2 * t_p) * (r_p / 4 * Real.exp (-2 * t_p)) := mul_le_mul he_le hw (norm_nonneg _) (Real.exp_pos _).le
          _ = r_p / 4 := by calc Real.exp (2 * t_p) * (r_p / 4 * Real.exp (-2 * t_p)) = r_p / 4 * (Real.exp (2 * t_p) * Real.exp (-2 * t_p)) := by ring
              _ = r_p / 4 := by rw [hprod, mul_one]
          _ ≤ r_p / 2 := by linarith only [hrp]
      have hzk : |Real.exp (2 * t) * s_p'| ≤ s_p := by
        rw [abs_of_pos (mul_pos (Real.exp_pos _) hsp')]
        have he : Real.exp (2 * t) ≤ s_p / s_p' := (Real.exp_le_exp.mpr (by linarith only [ht.2])).trans hexp_tp.le
        calc Real.exp (2 * t) * s_p' ≤ (s_p / s_p') * s_p' := mul_le_mul_of_nonneg_right he hsp'.le
          _ = s_p := div_mul_cancel₀ _ hsp'.ne'
      exact (norm_insertCoord_le k _ _).trans (by linarith only [hwn, hzk, hsp_lt, hrp])
    have hf := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
      hrp hφp_ma hcb_p hφp_W₀ hφp_X le_rfl htp_nn hstay
    intro t ht; simpa [hvec t] using hf t ht
  have hfq_seg : ∀ (w : Euc4) (hw : ‖w‖ ≤ r_q / 4 * Real.exp (-2 * t_q)),
      ∀ t ∈ Set.Icc (0 : ℝ) t_q,
        Φ₀ t (φ_q.symm (insertCoord k (w, s_q))) = φ_q.symm (insertCoord k (expScale4 k t w, Real.exp (-2 * t) * s_q)) ∧
        Φ₀ t (φ_q.symm (insertCoord k (w, s_q))) ∈ W₀ := by
    intro w hw
    have hvec : ∀ t, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (w, s_q) i else Real.exp (2 * t) * insertCoord k (w, s_q) i : Euc5) =
        insertCoord k (expScale4 k t w, Real.exp (-2 * t) * s_q) := fun t => by
      ext i; by_cases hik : i = k
      · subst hik; simp [insertCoord_apply_same, Nat.lt_succ_self]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
        by_cases hlt : j.1 < k.1
        · have hj1 : (k.succAbove j).1 < k.1 + 1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; change j.1 < k.1 + 1; omega
          simp [hj1, expScale4, projU4, projV4, hlt, not_le.mpr hlt]
        · have hj1 : ¬ (k.succAbove j).1 < k.1 + 1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1 + 1); omega
          simp [hj1, expScale4, projU4, projV4, hlt, not_lt.mp hlt]
    have hstay : ∀ t ∈ Set.Icc (0 : ℝ) t_q, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (w, s_q) i else Real.exp (2 * t) * insertCoord k (w, s_q) i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
      rw [hvec t, Metric.mem_closedBall, dist_zero_right]
      have hwn : ‖expScale4 k t w‖ ≤ r_q / 2 := by
        have h1 : ‖expScale4 k t w‖ ≤ Real.exp (2 * t) * ‖w‖ := by
          have hsq' := norm_sq_add_projU4_projV4 k (expScale4 k t w)
          have hu : ‖projU4 k (expScale4 k t w)‖ = Real.exp (-2 * t) * ‖projU4 k w‖ := by
            dsimp [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hv : ‖projV4 k (expScale4 k t w)‖ = Real.exp (2 * t) * ‖projV4 k w‖ := by
            dsimp [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hle_e : Real.exp (-2 * t) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith only [ht.1])
          have hsum := norm_sq_add_projU4_projV4 k w
          have hsq_le : ‖expScale4 k t w‖ ^ 2 ≤ (Real.exp (2 * t) * ‖w‖) ^ 2 := by
            rw [hsq', hu, hv]; nlinarith only [hsum, hle_e, Real.exp_pos (-2 * t), Real.exp_pos (2 * t), norm_nonneg (projU4 k w), norm_nonneg (projV4 k w)]
          nlinarith only [hsq_le, norm_nonneg (expScale4 k t w), mul_nonneg (Real.exp_pos (2 * t)).le (norm_nonneg w)]
        have he_le : Real.exp (2 * t) ≤ Real.exp (2 * t_q) := Real.exp_le_exp.mpr (by linarith only [ht.2])
        have hprod : Real.exp (2 * t_q) * Real.exp (-2 * t_q) = 1 := by rw [← Real.exp_add]; simp
        calc ‖expScale4 k t w‖ ≤ Real.exp (2 * t) * ‖w‖ := h1
          _ ≤ Real.exp (2 * t_q) * (r_q / 4 * Real.exp (-2 * t_q)) := mul_le_mul he_le hw (norm_nonneg _) (Real.exp_pos _).le
          _ = r_q / 4 := by calc Real.exp (2 * t_q) * (r_q / 4 * Real.exp (-2 * t_q)) = r_q / 4 * (Real.exp (2 * t_q) * Real.exp (-2 * t_q)) := by ring
              _ = r_q / 4 := by rw [hprod, mul_one]
          _ ≤ r_q / 2 := by linarith only [hrq]
      have hzk : |Real.exp (-2 * t) * s_q| ≤ s_q := by
        rw [abs_of_pos (mul_pos (Real.exp_pos _) hsq)]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [ht.1])) hsq.le).trans (by rw [one_mul])
      exact (norm_insertCoord_le k _ _).trans (by linarith only [hwn, hzk, hsq_lt, hrq])
    have hf := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
      hrq hφq_ma hcb_q hφq_W₀ hφq_X le_rfl htq_nn hstay
    intro t ht; simpa [hvec t] using hf t ht
  have hstep_p0 : Φ₀ t_p (φ_p.symm (insertCoord k (0, s_p'))) = φ_p.symm (insertCoord k (0, s_p)) := by
    have h := (hfp_seg 0 (by rw [norm_zero]; positivity) t_p ⟨htp_nn, le_rfl⟩).1
    rw [show expScale4 k t_p 0 = 0 by simp [expScale4], hexp_tp, div_mul_cancel₀ _ hsp'.ne'] at h; exact h
  have hstep_q0 : Φ₀ t_q (φ_q.symm (insertCoord k (0, s_q))) = φ_q.symm (insertCoord k (0, s_q')) := by
    have h := (hfq_seg 0 (by rw [norm_zero]; positivity) t_q ⟨htq_nn, le_rfl⟩).1
    have hinv : Real.exp (-2 * t_q) = s_q' / s_q := by rw [show -2 * t_q = -(2 * t_q) by ring, Real.exp_neg, hexp_tq, inv_div]
    rw [show expScale4 k t_q 0 = 0 by simp [expScale4], hinv, div_mul_cancel₀ _ hsq.ne'] at h; exact h
  refine ⟨t_p + T₀ + t_q, by linarith only [htp_nn, hT₀, htq_nn], ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases c1 : t ≤ t_p
    · exact (hfp_seg 0 (by rw [norm_zero]; positivity) t ⟨ht.1, c1⟩).2
    · by_cases c2 : t ≤ t_p + T₀
      · rw [show t = (t - t_p) + t_p by ring, ← hΦ₀_add, hstep_p0]; exact hγ₀_W₀ (t - t_p) ⟨by linarith only [c1], by linarith only [c2]⟩
      · rw [show t = (t - (t_p + T₀)) + (T₀ + t_p) by ring, ← hΦ₀_add, ← hΦ₀_add, hstep_p0, hγ₀_end]
        exact (hfq_seg 0 (by rw [norm_zero]; positivity) (t - (t_p + T₀)) ⟨by linarith only [c2], by linarith only [ht.2]⟩).2
  · rw [show t_p + T₀ + t_q = t_q + (T₀ + t_p) by ring, ← hΦ₀_add, ← hΦ₀_add, hstep_p0, hγ₀_end]; exact hstep_q0
  · intro t ht
    by_cases c1 : t ≤ t_p
    · have h1 := hfp_seg 0 (by rw [norm_zero]; positivity) t ⟨ht.1, c1⟩
      have hcb1 : insertCoord k (expScale4 k t 0, Real.exp (2 * t) * s_p') ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [show expScale4 k t 0 = 0 by simp [expScale4], Metric.mem_closedBall, dist_zero_right]
        refine (norm_insertCoord_le k 0 _).trans ?_
        rw [norm_zero, zero_add, abs_of_pos (mul_pos (Real.exp_pos _) hsp')]
        have he : Real.exp (2 * t) ≤ s_p / s_p' := (Real.exp_le_exp.mpr (by linarith only [c1])).trans hexp_tp.le
        have hm : Real.exp (2 * t) * s_p' ≤ s_p := by calc Real.exp (2 * t) * s_p' ≤ (s_p / s_p') * s_p' := mul_le_mul_of_nonneg_right he hsp'.le
          _ = s_p := div_mul_cancel₀ _ hsp'.ne'
        linarith only [hm, hsp_lt, hrp]
      have hne_p : Φ₀ t (φ_p.symm (insertCoord k (0, s_p'))) ≠ p := by
        rw [h1.1, ← hp_zero]; intro hEq
        have hy := φ_p.symm.injOn (hcb_p hcb1) (hcb_p (Metric.mem_closedBall_self hrp.le)) hEq
        have hk := congrArg (fun v : Euc5 => v k) hy
        rw [insertCoord_apply_same] at hk; exact (mul_pos (Real.exp_pos _) hsp').ne' hk
      have hne_q : Φ₀ t (φ_p.symm (insertCoord k (0, s_p'))) ≠ q := by
        rw [h1.1]; intro hEq
        exact Set.disjoint_left.mp hφpq_disj ⟨_, hcb1, rfl⟩ ⟨0, Metric.mem_closedBall_self hrq.le, hq_zero.trans hEq.symm⟩
      exact hX_pos _ h1.2 hne_p hne_q
    · by_cases c2 : t ≤ t_p + T₀
      · rw [show t = (t - t_p) + t_p by ring, ← hΦ₀_add, hstep_p0]; exact hγ₀_pos (t - t_p) ⟨by linarith only [c1], by linarith only [c2]⟩
      · have h1 := hfq_seg 0 (by rw [norm_zero]; positivity) (t - (t_p + T₀)) ⟨by linarith only [c2], by linarith only [ht.2]⟩
        rw [show t = (t - (t_p + T₀)) + (T₀ + t_p) by ring, ← hΦ₀_add, ← hΦ₀_add, hstep_p0, hγ₀_end]
        have hcb1 : insertCoord k (expScale4 k (t - (t_p + T₀)) 0, Real.exp (-2 * (t - (t_p + T₀))) * s_q) ∈ Metric.closedBall (0 : Euc5) r_q := by
          rw [show expScale4 k _ 0 = 0 by simp [expScale4], Metric.mem_closedBall, dist_zero_right]
          refine (norm_insertCoord_le k 0 _).trans ?_
          rw [norm_zero, zero_add, abs_of_pos (mul_pos (Real.exp_pos _) hsq)]
          have he : Real.exp (-2 * (t - (t_p + T₀))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [c2])
          nlinarith only [he, hsq, hsq_lt, hrq]
        have hne_q : Φ₀ (t - (t_p + T₀)) (φ_q.symm (insertCoord k (0, s_q))) ≠ q := by
          rw [h1.1, ← hq_zero]; intro hEq
          have hy := φ_q.symm.injOn (hcb_q hcb1) (hcb_q (Metric.mem_closedBall_self hrq.le)) hEq
          have hk := congrArg (fun v : Euc5 => v k) hy
          rw [insertCoord_apply_same] at hk; exact (mul_pos (Real.exp_pos _) hsq).ne' hk
        have hne_p : Φ₀ (t - (t_p + T₀)) (φ_q.symm (insertCoord k (0, s_q))) ≠ p := by
          rw [h1.1]; intro hEq
          exact Set.disjoint_left.mp hφpq_disj ⟨0, Metric.mem_closedBall_self hrp.le, hp_zero.trans hEq.symm⟩ ⟨_, hcb1, rfl⟩
        exact hX_pos _ h1.2 hne_p hne_q
  · intro P' τ' L_P' r_P' hrP'_pos hP'0 hτ'0 hP'_fd hP'_hit w hwU hwV
    -- Conjugate `(P', τ', L_P')` back to `(s_p, s_q, T₀)` via diagonal `expScale4CLE`!
    let Ep : Euc4 ≃L[ℝ] Euc4 :=
      { toFun := expScale4 k (-t_p), invFun := expScale4 k t_p,
        map_add' := fun a b => by dsimp [expScale4]; simp only [map_add, smul_add]; abel,
        map_smul' := fun r a => by dsimp [expScale4]; simp only [RingHom.id_apply, map_smul, smul_add]; rw [smul_comm r (Real.exp _), smul_comm r (Real.exp _)],
        left_inv := fun a => by rw [expScale4_add, add_neg_cancel, expScale4_zero],
        right_inv := fun a => by rw [expScale4_add, neg_add_cancel, expScale4_zero],
        continuous_toFun := (contDiff_expScale4 k).continuous.comp (continuous_const.prodMk continuous_id),
        continuous_invFun := (contDiff_expScale4 k).continuous.comp (continuous_const.prodMk continuous_id) }
    let Eq : Euc4 ≃L[ℝ] Euc4 :=
      { toFun := expScale4 k (-t_q), invFun := expScale4 k t_q,
        map_add' := fun a b => by dsimp [expScale4]; simp only [map_add, smul_add]; abel,
        map_smul' := fun r a => by dsimp [expScale4]; simp only [RingHom.id_apply, map_smul, smul_add]; rw [smul_comm r (Real.exp _), smul_comm r (Real.exp _)],
        left_inv := fun a => by rw [expScale4_add, add_neg_cancel, expScale4_zero],
        right_inv := fun a => by rw [expScale4_add, neg_add_cancel, expScale4_zero],
        continuous_toFun := (contDiff_expScale4 k).continuous.comp (continuous_const.prodMk continuous_id),
        continuous_invFun := (contDiff_expScale4 k).continuous.comp (continuous_const.prodMk continuous_id) }
    let P : Euc4 → Euc4 := fun u => Eq (P' (Ep u))
    let τ : Euc4 → ℝ := fun u => τ' (Ep u) - t_p - t_q
    let L_P : Euc4 ≃L[ℝ] Euc4 := (Ep.trans L_P').trans Eq
    have hP0 : P 0 = 0 := by dsimp [P]; rw [map_zero, hP'0, map_zero]
    have hτ0 : τ 0 = T₀ := by dsimp [τ]; rw [map_zero, hτ'0]; ring
    have hP_fd : HasFDerivAt P L_P.toContinuousLinearMap 0 := by
      have h1 : HasFDerivAt (fun u => P' (Ep u)) (L_P'.toContinuousLinearMap.comp Ep.toContinuousLinearMap) 0 := by
        have := hP'_fd; rw [← map_zero Ep] at this; exact this.comp 0 Ep.hasFDerivAt
      exact Eq.hasFDerivAt.comp 0 h1
    have hP_cont : ContinuousAt (fun u => P' (Ep u)) 0 := (hP'_fd.continuousAt.comp (by rw [map_zero]; exact Ep.continuous.continuousAt))
    have hball_ev : ∀ᶠ u in 𝓝 (0 : Euc4), Ep u ∈ Metric.ball (0 : Euc4) r_P' ∧
        ‖Ep u‖ ≤ r_p / 4 * Real.exp (-2 * t_p) ∧ ‖Eq (P' (Ep u))‖ ≤ r_q / 4 * Real.exp (-2 * t_q) := by
      have h1 : ∀ᶠ u in 𝓝 (0 : Euc4), Ep u ∈ Metric.ball (0 : Euc4) r_P' :=
        Ep.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP'_pos))
      have h2 : ∀ᶠ u in 𝓝 (0 : Euc4), ‖Ep u‖ < r_p / 4 * Real.exp (-2 * t_p) :=
        (continuous_norm.continuousAt.comp Ep.continuous.continuousAt).preimage_mem_nhds
          (isOpen_Iio.mem_nhds (by change ‖Ep 0‖ < _; rw [map_zero, norm_zero]; positivity))
      have h3 : ∀ᶠ u in 𝓝 (0 : Euc4), ‖Eq (P' (Ep u))‖ < r_q / 4 * Real.exp (-2 * t_q) :=
        (continuous_norm.continuousAt.comp (Eq.continuous.continuousAt.comp hP_cont)).preimage_mem_nhds
          (isOpen_Iio.mem_nhds (by change ‖Eq (P' (Ep 0))‖ < _; rw [map_zero, hP'0, map_zero, norm_zero]; positivity))
      filter_upwards [h1, h2, h3] with u a1 a2 a3 using ⟨a1, a2.le, a3.le⟩
    obtain ⟨r_P, hrP_pos, hrP_sub⟩ := Metric.eventually_nhds_iff.mp hball_ev
    have hP_hit : ∀ u ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ u) (φ_p.symm (insertCoord k (u, s_p))) = φ_q.symm (insertCoord k (P u, s_q)) := by
      intro u hu
      obtain ⟨hEp_b, hEp_n, hEq_n⟩ := hrP_sub (by simpa [Metric.mem_ball] using hu)
      have h1 := (hfp_seg (Ep u) hEp_n t_p ⟨htp_nn, le_rfl⟩).1
      rw [show expScale4 k t_p (Ep u) = u from Ep.right_inv u, hexp_tp, div_mul_cancel₀ _ hsp'.ne'] at h1
      have h2 := hP'_hit (Ep u) hEp_b
      have h3 := (hfq_seg (Eq (P' (Ep u))) hEq_n t_q ⟨htq_nn, le_rfl⟩).1
      have hinv : Real.exp (-2 * t_q) = s_q' / s_q := by rw [show -2 * t_q = -(2 * t_q) by ring, Real.exp_neg, hexp_tq, inv_div]
      rw [show expScale4 k t_q (Eq (P' (Ep u))) = P' (Ep u) from Eq.right_inv _, hinv, div_mul_cancel₀ _ hsq.ne'] at h3
      have h4 : Φ₀ (τ u + t_q) (φ_p.symm (insertCoord k (u, s_p))) = φ_q.symm (insertCoord k (P' (Ep u), s_q')) := by
        rw [← h1, hΦ₀_add, show τ u + t_q + t_p = τ' (Ep u) by dsimp [τ]; ring]; exact h2
      rw [← h3] at h4
      have h5 := congrArg (Φ₀ (-t_q)) h4
      rw [hΦ₀_add, hΦ₀_add, show -t_q + (τ u + t_q) = τ u by ring, neg_add_cancel, hΦ₀0] at h5
      exact h5
    have huU : projU4 k (Ep.symm w) = 0 := by
      change projU4 k (expScale4 k t_p w) = 0
      dsimp [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, hwU, smul_zero, smul_zero, add_zero]
    have huV : projV4 k (L_P (Ep.symm w)) = 0 := by
      have hL : L_P (Ep.symm w) = Eq (L_P' w) := by dsimp [L_P]; simp
      rw [hL]; change projV4 k (expScale4 k (-t_q) (L_P' w)) = 0
      dsimp [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, hwV, smul_zero, smul_zero, add_zero]
    have h0 := htrans P τ L_P r_P hrP_pos hP0 hτ0 hP_fd hP_hit (Ep.symm w) huU huV
    exact (Ep.symm.map_eq_zero_iff).mp h0

set_option maxHeartbeats 1200000 in
/-- **Local 5D Milnor First Cancellation Theorem (`exists_local_milnor_cancellation_5d`)**:
Given a `(k, k + 1)` Morse pair `(p, q)` (`k : Fin 5`, ALL indices `0..4`) in an open isolating
region `W₀`, connected by a unique transverse `Φ₀`-orbit `γ₀` leaving `p` along `+e_k` and entering
`q` along `+e_k`, with all non-connecting spheres `S^u(p) \ γ₀`, `S^u(q)` transiting forward to
`{b < F}` and `S^s(q) \ γ₀`, `S^s(p)` transiting backward to `{F < a}` inside `W₀`, produces globally
`C^∞` `(F_new, X_new)` agreeing with `(F, X)` outside a compact `K_supp ⊆ W₀ ∩ {a < F < b}` such
that `0 < X_new.lieDeriv F_new` (hence ZERO critical points!) on ALL of `W₀`! -/
theorem exists_local_milnor_cancellation_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M}
    {W₀ K_cut₀ : Set M} (hW₀_open : IsOpen W₀) (hKcut₀_cpt : IsCompact K_cut₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    (hXcut₀_van : ∀ x ∉ K_cut₀, X_cut₀.toFun x = 0)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x)
    (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {a b r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hT₀ : 0 < T₀)
    (hFa_p : a < F p - r_p ^ 2)
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2)
    (hFq_b : F q + r_q ^ 2 < b)
    (hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x ∈ W₀, x ≠ p → x ≠ q → 0 < X.lieDeriv F x)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hp_zero : φ_p.symm 0 = p) (hq_zero : φ_q.symm 0 = q)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y)
    (hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad (k.1 + 1) 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ W₀)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (insertCoord k (0, s_p))) = φ_q.symm (insertCoord k (0, s_q)))
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))))
    (htrans : ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ w) (φ_p.symm (insertCoord k (w, s_p))) = φ_q.symm (insertCoord k (P w, s_q))) →
      ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      projU4 k (dropCoord k y) = 0 → ¬ (dropCoord k y = 0 ∧ 0 < y k) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_p.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_p.symm y)))
    (hSu_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      projU4 k (dropCoord k y) = 0 → y k = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_q.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_q.symm y)))
    (hSs_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      projV4 k (dropCoord k y) = 0 → ¬ (dropCoord k y = 0 ∧ 0 < y k) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_q.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_q.symm y)) < a)
    (hSs_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      projV4 k (dropCoord k y) = 0 → y k = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a) :
    ∃ (F_new : M → ℝ) (X_new : SmoothVectorField 5 M) (K_supp : Set M),
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      IsCompact K_supp ∧
      K_supp ⊆ W₀ ∧
      K_supp ⊆ {x : M | a < F x ∧ F x < b} ∧
      (∀ x ∉ K_supp, F_new x = F x) ∧
      (∀ x ∉ K_supp, X_new.toFun x = X.toFun x) ∧
      (∀ x ∈ W₀, 0 < X_new.lieDeriv F_new x) ∧
      (∀ x ∈ W₀, ¬ IsCriticalPt 5 F_new x) ∧
      (∀ x ∉ K_supp, X_new.lieDeriv F_new x = X.lieDeriv F x) ∧
      (∀ x : M, 0 ≤ X.lieDeriv F x → 0 ≤ X_new.lieDeriv F_new x) ∧
      (∀ x : M, (∀ z : M, 0 < X.lieDeriv F z ↔ ¬ IsCriticalPt 5 F z) →
        (0 < X_new.lieDeriv F_new x ↔ ¬ IsCriticalPt 5 F_new x)) ∧
      (IsMorse 5 F → IsMorse 5 F_new) := by
  classical
  -- Step 1: Compactness thickening of `S^u(q)` and `S^s(p)` to get `ε_uq, ε_sp > 0`!
  obtain ⟨ε_uq, hεuq_pos, hεuq_tr⟩ : ∃ ε_uq > 0,
      ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * r_q / 8),
        ‖projV4 k (dropCoord k y)‖ = 3 * r_q / 4 →
        ‖projU4 k (dropCoord k y)‖ ≤ ε_uq → |y k| ≤ ε_uq →
        ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_q.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_q.symm y)) := by
    let S_uq : Set Euc5 := {y : Euc5 | ‖y‖ = 3 * r_q / 4 ∧ projU4 k (dropCoord k y) = 0 ∧ y k = 0}
    have hSuq_cpt : IsCompact S_uq := by
      have hcl : IsClosed S_uq :=
        (isClosed_eq continuous_norm continuous_const).inter
          ((isClosed_eq ((projU4 k).continuous.comp (dropCoord k).continuous) continuous_const).inter
            (isClosed_eq (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous continuous_const))
      exact (isCompact_closedBall (0 : Euc5) (3 * r_q / 4)).of_isClosed_subset hcl fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right, hy.1]
    have hloc : ∀ y ∈ S_uq, ∃ (V : Set Euc5) (T : ℝ), IsOpen V ∧ y ∈ V ∧ 0 < T ∧
        V ⊆ Metric.ball (0 : Euc5) r_q ∧
        ∀ z ∈ V, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_q.symm z) ∈ W₀) ∧ b < F (Φ₀ T (φ_q.symm z)) := by
      intro y hy
      obtain ⟨T, hT_pos, hT_W₀, hT_Fb⟩ := hSu_q_transit y (by rw [Metric.mem_sphere, dist_zero_right]; exact hy.1) hy.2.1 hy.2.2
      have hO_prod : IsOpen ((Function.uncurry Φ₀) ⁻¹' W₀) := hW₀_open.preimage hΦ₀_sm.continuous
      obtain ⟨U_t, U₁, _, hU₁_open, hI_Ut, hy₁, hU₁_sub⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO_prod
        (by rintro ⟨t, w⟩ ⟨ht, hw⟩; rw [Set.mem_singleton_iff] at hw; subst hw; exact hT_W₀ t ht)
      have hOb : IsOpen {w : M | b < F (Φ₀ T w)} :=
        isOpen_Ioi.preimage (hF.continuous.comp (hΦ₀_sm.continuous.comp (continuous_const.prodMk continuous_id)))
      let U₂ : Set M := U₁ ∩ {w | b < F (Φ₀ T w)}
      have hO_euc : IsOpen (Metric.ball (0 : Euc5) r_q ∩ φ_q.symm ⁻¹' U₂) :=
        (φ_q.continuousOn_symm.mono (Metric.ball_subset_closedBall.trans hcb_q)).isOpen_inter_preimage
          Metric.isOpen_ball (hU₁_open.inter hOb)
      refine ⟨Metric.ball (0 : Euc5) r_q ∩ φ_q.symm ⁻¹' U₂, T, hO_euc,
        ⟨by rw [Metric.mem_ball, dist_zero_right, hy.1]; linarith only [hrq], hy₁ rfl, hT_Fb⟩,
        hT_pos, Set.inter_subset_left, fun z hz => ⟨fun t ht => hU₁_sub ⟨hI_Ut ht, hz.2.1⟩, hz.2.2⟩⟩
    choose V_y T_y hVy_open hy_Vy hTy_pos _ hVy_prop using fun y : S_uq => hloc y.1 y.2
    obtain ⟨S, hS_cov⟩ := hSuq_cpt.elim_finite_subcover (fun y : S_uq => V_y y) hVy_open
      fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hy_Vy ⟨z, hz⟩⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := hSuq_cpt.exists_thickening_subset_open (isOpen_biUnion fun y _ => hVy_open y) hS_cov
    refine ⟨ε / 3, by positivity, fun y _ hv hu hk => ?_⟩
    let y₀ : Euc5 := insertCoord k (projV4 k (dropCoord k y), 0)
    have hy₀_S : y₀ ∈ S_uq := by
      refine ⟨?_, ?_, insertCoord_apply_same k _ 0⟩
      · have hsq' : ‖y₀‖ ^ 2 = ‖projV4 k (dropCoord k y)‖ ^ 2 := by
          dsimp [y₀]; rw [norm_sq_insertCoord, zero_pow (by norm_num), add_zero]
        rw [hv] at hsq'; nlinarith only [hsq', norm_nonneg y₀, hrq]
      · dsimp [y₀]; rw [dropCoord_insertCoord, projU4_projV4]
    have hy_th : y ∈ Metric.thickening ε S_uq := by
      rw [Metric.mem_thickening_iff]; refine ⟨y₀, hy₀_S, ?_⟩
      rw [dist_eq_norm]
      have hdiff : y - y₀ = insertCoord k (projU4 k (dropCoord k y), y k) := by
        dsimp [y₀]; rw [← insertCoord_dropCoord k y]
        ext i; by_cases hik : i = k
        · subst hik; simp [insertCoord_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          simp [insertCoord_apply_succAbove]
          have hadd := congrArg (fun v : Euc4 => v j) (projU4_add_projV4 k (dropCoord k y))
          change projU4 k (dropCoord k y) j + projV4 k (dropCoord k y) j = dropCoord k y j at hadd
          linarith only [hadd]
      rw [hdiff]; exact (norm_insertCoord_le k _ _).trans_lt (by linarith only [hu, hk, hε_pos])
    obtain ⟨y₁, _, hyV⟩ := Set.mem_iUnion₂.mp (hε_sub hy_th)
    exact ⟨T_y y₁, hTy_pos y₁, hVy_prop y₁ y hyV⟩
  obtain ⟨ε_sp, hεsp_pos, hεsp_tr⟩ : ∃ ε_sp > 0,
      ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * r_p / 8),
        ‖projU4 k (dropCoord k y)‖ = 3 * r_p / 4 →
        ‖projV4 k (dropCoord k y)‖ ≤ ε_sp → |y k| ≤ ε_sp →
        ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a := by
    let S_sp : Set Euc5 := {y : Euc5 | ‖y‖ = 3 * r_p / 4 ∧ projV4 k (dropCoord k y) = 0 ∧ y k = 0}
    have hSsp_cpt : IsCompact S_sp := by
      have hcl : IsClosed S_sp :=
        (isClosed_eq continuous_norm continuous_const).inter
          ((isClosed_eq ((projV4 k).continuous.comp (dropCoord k).continuous) continuous_const).inter
            (isClosed_eq (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous continuous_const))
      exact (isCompact_closedBall (0 : Euc5) (3 * r_p / 4)).of_isClosed_subset hcl fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right, hy.1]
    have hloc : ∀ y ∈ S_sp, ∃ (V : Set Euc5) (T : ℝ), IsOpen V ∧ y ∈ V ∧ 0 < T ∧
        V ⊆ Metric.ball (0 : Euc5) r_p ∧
        ∀ z ∈ V, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm z) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm z)) < a := by
      intro y hy
      obtain ⟨T, hT_pos, hT_W₀, hT_Fa⟩ := hSs_p_transit y (by rw [Metric.mem_sphere, dist_zero_right]; exact hy.1) hy.2.1 hy.2.2
      have hO_prod : IsOpen ((Function.uncurry Φ₀) ⁻¹' W₀) := hW₀_open.preimage hΦ₀_sm.continuous
      obtain ⟨U_t, U₁, _, hU₁_open, hI_Ut, hy₁, hU₁_sub⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO_prod
        (by rintro ⟨t, w⟩ ⟨ht, hw⟩; rw [Set.mem_singleton_iff] at hw; subst hw; exact hT_W₀ t ht)
      have hOa : IsOpen {w : M | F (Φ₀ (-T) w) < a} :=
        isOpen_Iio.preimage (hF.continuous.comp (hΦ₀_sm.continuous.comp (continuous_const.prodMk continuous_id)))
      let U₂ : Set M := U₁ ∩ {w | F (Φ₀ (-T) w) < a}
      have hO_euc : IsOpen (Metric.ball (0 : Euc5) r_p ∩ φ_p.symm ⁻¹' U₂) :=
        (φ_p.continuousOn_symm.mono (Metric.ball_subset_closedBall.trans hcb_p)).isOpen_inter_preimage
          Metric.isOpen_ball (hU₁_open.inter hOa)
      refine ⟨Metric.ball (0 : Euc5) r_p ∩ φ_p.symm ⁻¹' U₂, T, hO_euc,
        ⟨by rw [Metric.mem_ball, dist_zero_right, hy.1]; linarith only [hrp], hy₁ rfl, hT_Fa⟩,
        hT_pos, Set.inter_subset_left, fun z hz => ⟨fun t ht => hU₁_sub ⟨hI_Ut ht, hz.2.1⟩, hz.2.2⟩⟩
    choose V_y T_y hVy_open hy_Vy hTy_pos _ hVy_prop using fun y : S_sp => hloc y.1 y.2
    obtain ⟨S, hS_cov⟩ := hSsp_cpt.elim_finite_subcover (fun y : S_sp => V_y y) hVy_open
      fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hy_Vy ⟨z, hz⟩⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := hSsp_cpt.exists_thickening_subset_open (isOpen_biUnion fun y _ => hVy_open y) hS_cov
    refine ⟨ε / 3, by positivity, fun y _ hu hv hk => ?_⟩
    let y₀ : Euc5 := insertCoord k (projU4 k (dropCoord k y), 0)
    have hy₀_S : y₀ ∈ S_sp := by
      refine ⟨?_, ?_, insertCoord_apply_same k _ 0⟩
      · have hsq' : ‖y₀‖ ^ 2 = ‖projU4 k (dropCoord k y)‖ ^ 2 := by
          dsimp [y₀]; rw [norm_sq_insertCoord, zero_pow (by norm_num), add_zero]
        rw [hu] at hsq'; nlinarith only [hsq', norm_nonneg y₀, hrp]
      · dsimp [y₀]; rw [dropCoord_insertCoord, projV4_projU4]
    have hy_th : y ∈ Metric.thickening ε S_sp := by
      rw [Metric.mem_thickening_iff]; refine ⟨y₀, hy₀_S, ?_⟩
      rw [dist_eq_norm]
      have hdiff : y - y₀ = insertCoord k (projV4 k (dropCoord k y), y k) := by
        dsimp [y₀]; rw [← insertCoord_dropCoord k y]
        ext i; by_cases hik : i = k
        · subst hik; simp [insertCoord_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          simp [insertCoord_apply_succAbove]
          have hadd := congrArg (fun v : Euc4 => v j) (projU4_add_projV4 k (dropCoord k y))
          change projU4 k (dropCoord k y) j + projV4 k (dropCoord k y) j = dropCoord k y j at hadd
          linarith only [hadd]
      rw [hdiff]; exact (norm_insertCoord_le k _ _).trans_lt (by linarith only [hv, hk, hε_pos])
    obtain ⟨y₁, _, hyV⟩ := Set.mem_iUnion₂.mp (hε_sub hy_th)
    exact ⟨T_y y₁, hTy_pos y₁, hVy_prop y₁ y hyV⟩
  -- Step 2: Shrink `(s_p, s_q) ↦ (s_p', s_q')` inside `(ε_sp / 2, ε_uq / 2)` and build `(D, B)` + Möbius chart `ψ_ch`!
  let s_p' : ℝ := min s_p (ε_sp / 2)
  let s_q' : ℝ := min s_q (ε_uq / 2)
  have hsp'_pos : 0 < s_p' := lt_min hsp (half_pos hεsp_pos)
  have hsq'_pos : 0 < s_q' := lt_min hsq (half_pos hεuq_pos)
  have hsp'_lt : s_p' < r_p / 4 := (min_le_left _ _).trans_lt hsp_lt
  have hsq'_lt : s_q' < r_q / 5 := (min_le_left _ _).trans_lt hsq_lt
  obtain ⟨T₀', hT₀'_pos, hγ₀'_W₀, hγ₀'_end, hγ₀'_pos, htrans'⟩ :=
    shrink_connect_sections_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq
      hsp hsp_lt hsp'_pos (min_le_left _ _) hsq hsq_lt hsq'_pos (min_le_left _ _) hT₀
      hX_pos hφp_ma hφq_ma hcb_p hcb_q hp_zero hq_zero hφp_W₀ hφq_W₀ hφpq_disj hφp_X hφq_X
      hγ₀_W₀ hγ₀_end hγ₀_pos htrans
  obtain ⟨⟨D, B⟩⟩ := build_four_band_data_5d hF hW₀_open hKcut₀_cpt hXcut₀_eq hXcut₀_van
    hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt hT₀'_pos
    hφp_ma hφq_ma hcb_p hcb_q hφp_W₀ hφq_W₀ hφpq_disj hφq_F hφp_X hφq_X hγ₀'_W₀ hγ₀'_end hγ₀'_pos htrans'
  obtain ⟨ψ_ch, R_ch, δ_x, hRch_pos, hδx_pos, hδx_lt, hψ_ma, hψ_tgt, hψ_W₀, hp_ch, hq_ch, hψ_P, hψ_Q, hψ_X⟩ :=
    exists_mobius_cancel_chart_of_fourBand_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
      hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt hφp_ma hφq_ma hcb_p hcb_q hp_zero hq_zero
      hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφp_X hφq_X hFpq_lt hγ₀'_pos D
  let T_big : ℝ := D.T_base + D.t_in
  have hTbig_pos : 0 < T_big := add_pos D.hTbase_pos D.htin_pos
  have hXstr_nn : ∀ x ∈ W₀, 0 ≤ D.X_str.lieDeriv F x := fun x hxW => by
    rcases eq_or_lt_of_le (hX_nn x hxW) with h0 | hpos
    · rw [D.hXstr_zero x h0.symm]
    · exact (D.hXstr_pos x hpos).le
  -- Transfer `hεuq_tr` across `signFlip5` to `D.φ_q'`:
  have hU_uq_transit : ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * r_q / 8),
      ‖projV4 k (dropCoord k y)‖ = 3 * r_q / 4 →
      ‖projU4 k (dropCoord k y)‖ ≤ D.R_cap → |y k| ≤ s_q' →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (D.φ_q'.symm y) ∈ W₀) ∧ b < F (Φ₀ T (D.φ_q'.symm y)) := by
    intro y hy hv hu hk
    let y' : Euc5 := (signFlip5 k D.su D.sv).symm y
    have hy'_norm : ‖y'‖ = ‖y‖ := by
      have hsq' : ‖y'‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [y']
        change ‖if i.1 = 0 ∧ D.su ∧ 0 < k.1 then -y i else if i.1 = 4 ∧ D.sv ∧ k.1 < 4 then -y i else y i‖ ^ 2 = ‖y i‖ ^ 2
        split_ifs <;> simp
      nlinarith only [hsq', norm_nonneg y', norm_nonneg y]
    have hy'_V : ‖projV4 k (dropCoord k y')‖ = 3 * r_q / 4 := by
      have hsq' : ‖projV4 k (dropCoord k y')‖ ^ 2 = ‖projV4 k (dropCoord k y)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [projV4, dropCoord, y']
        split_ifs with hge
        · change ‖if (k.succAbove j).1 = 0 ∧ D.su ∧ 0 < k.1 then -y (k.succAbove j) else if (k.succAbove j).1 = 4 ∧ D.sv ∧ k.1 < 4 then -y (k.succAbove j) else y (k.succAbove j)‖ ^ 2 = ‖y (k.succAbove j)‖ ^ 2
          split_ifs <;> simp
        · rfl
      rw [hv] at hsq'; nlinarith only [hsq', norm_nonneg (projV4 k (dropCoord k y')), hrq]
    have hy'_U : ‖projU4 k (dropCoord k y')‖ ≤ ε_uq := by
      have hsq' : ‖projU4 k (dropCoord k y')‖ ^ 2 = ‖projU4 k (dropCoord k y)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [projU4, dropCoord, y']
        split_ifs with hlt
        · change ‖if (k.succAbove j).1 = 0 ∧ D.su ∧ 0 < k.1 then -y (k.succAbove j) else if (k.succAbove j).1 = 4 ∧ D.sv ∧ k.1 < 4 then -y (k.succAbove j) else y (k.succAbove j)‖ ^ 2 = ‖y (k.succAbove j)‖ ^ 2
          split_ifs <;> simp
        · rfl
      have hEq : ‖projU4 k (dropCoord k y')‖ = ‖projU4 k (dropCoord k y)‖ := by
        nlinarith only [hsq', norm_nonneg (projU4 k (dropCoord k y')), norm_nonneg (projU4 k (dropCoord k y))]
      rw [hEq]
      have h1 : s_q' ≤ ε_uq / 2 := min_le_right _ _
      linarith only [hu, B.hRcap_bounds.1, h1, hεuq_pos]
    have hy'_k : |y' k| ≤ ε_uq := by
      have hEq : y' k = y k := by
        dsimp [y']; change (if k.1 = 0 ∧ D.su ∧ 0 < k.1 then _ else if k.1 = 4 ∧ D.sv ∧ k.1 < 4 then _ else y k) = y k
        simp [lt_irrefl]
      rw [hEq]; have h1 : s_q' ≤ ε_uq / 2 := min_le_right _ _; linarith only [hk, h1, hεuq_pos]
    rw [D.hφq'_symm]
    exact hεuq_tr y' (by rw [Metric.mem_closedBall, dist_zero_right, hy'_norm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy) hy'_V hy'_U hy'_k
  have hU_sp_transit : ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * r_p / 8),
      ‖projU4 k (dropCoord k y)‖ = 3 * r_p / 4 →
      ‖projV4 k (dropCoord k y)‖ ≤ s_p' → |y k| ≤ s_p' →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a := fun y hy hu hv hk =>
    hεsp_tr y hy hu (hv.trans ((min_le_right _ _).trans (by linarith only [hεsp_pos])))
      (hk.trans ((min_le_right _ _).trans (by linarith only [hεsp_pos])))
  -- Step 3: Choose `η`, then `δ_hi ≤ δ_x / 2`, then `R_out`, then `δ_box ≤ δ_hi`!
  let η : ℝ := min (r_p ^ 2 / 4) (r_q ^ 2 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hba_4η : 4 * η < b - a := by
    have h1 : η ≤ r_p ^ 2 / 4 := min_le_left _ _
    have h2 : η ≤ r_q ^ 2 / 4 := min_le_right _ _
    linarith only [h1, h2, hFa_p, hFpq_lt, hFq_b]
  have hFp_gt : a + 2 * η < F p := by have : η ≤ r_p ^ 2 / 4 := min_le_left _ _; linarith only [this, hFa_p, hrp]
  have hFq_lt : F q < b - 2 * η := by have : η ≤ r_q ^ 2 / 4 := min_le_right _ _; linarith only [this, hFq_b, hrq]
  -- Pick `δ_hi ∈ (0, δ_x / 2]` so `|mobiusSP (-(1+δ_hi))| < s_p' / 2` and `|mobiusSQ (1+δ_hi)| < s_q' / 10`!
  let δ_hi : ℝ := min (δ_x / 2) (min (Real.exp (-T_big) / 4) (Real.exp (-T_big) / 20))
  have hδhi_pos : 0 < δ_hi := lt_min (half_pos hδx_pos) (lt_min (by positivity) (by positivity))
  have hδhi_le : δ_hi ≤ δ_x / 2 := min_le_left _ _
  have hmobSP_hi : ∀ x ∈ Set.Icc (-(1 + δ_hi)) (-1 : ℝ), |mobiusSP s_p' T_big x| < s_p' / 2 := fun x hx => by
    have hnp : mobiusSP s_p' T_big x ≤ 0 := by
      dsimp [mobiusSP]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.2]) (by linarith only [hx.2]))
    rw [abs_of_nonpos hnp]; dsimp [mobiusSP]
    have h1 : -(1 + x) ≤ δ_hi := by linarith only [hx.1]
    have h2 : (2 : ℝ) ≤ 1 - x := by linarith only [hx.2]
    have h3 : (-(1 + x)) / (1 - x) ≤ δ_hi / 2 := by rw [div_le_div_iff₀ (by linarith only [h2]) (by norm_num)]; nlinarith only [h1, h2, hδhi_pos]
    have h4 : δ_hi ≤ Real.exp (-T_big) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h5 : Real.exp T_big * (δ_hi / 2) ≤ 1 / 8 := by
      have hprod : Real.exp T_big * Real.exp (-T_big) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp T_big * (δ_hi / 2) ≤ Real.exp T_big * (Real.exp (-T_big) / 8) := mul_le_mul_of_nonneg_left (by linarith only [h4]) (Real.exp_pos _).le
        _ = 1 / 8 := by linarith only [hprod]
    have h6 : -(s_p' * Real.exp T_big * ((1 + x) / (1 - x))) = s_p' * (Real.exp T_big * ((-(1 + x)) / (1 - x))) := by ring
    rw [h6]
    have h7 : Real.exp T_big * ((-(1 + x)) / (1 - x)) ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans h5
    nlinarith only [h7, hsp'_pos]
  have hmobSQ_hi : ∀ x ∈ Set.Icc (1 : ℝ) (1 + δ_hi), |mobiusSQ (s_q' / 5) T_big x| < s_q' / 10 := fun x hx => by
    have hnp : mobiusSQ (s_q' / 5) T_big x ≤ 0 := by
      dsimp [mobiusSQ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.1]) (by linarith only [hx.1]))
    rw [abs_of_nonpos hnp]; dsimp [mobiusSQ]
    have h1 : x - 1 ≤ δ_hi := by linarith only [hx.2]
    have h2 : (2 : ℝ) ≤ 1 + x := by linarith only [hx.1]
    have h3 : (x - 1) / (1 + x) ≤ δ_hi / 2 := by rw [div_le_div_iff₀ (by linarith only [h2]) (by norm_num)]; nlinarith only [h1, h2, hδhi_pos]
    have h4 : δ_hi ≤ Real.exp (-T_big) / 20 := (min_le_right _ _).trans (min_le_right _ _)
    have h5 : Real.exp T_big * (δ_hi / 2) ≤ 1 / 40 := by
      have hprod : Real.exp T_big * Real.exp (-T_big) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp T_big * (δ_hi / 2) ≤ Real.exp T_big * (Real.exp (-T_big) / 40) := mul_le_mul_of_nonneg_left (by linarith only [h4]) (Real.exp_pos _).le
        _ = 1 / 40 := by linarith only [hprod]
    have h6 : -(s_q' / 5 * Real.exp T_big * ((1 - x) / (1 + x))) = (s_q' / 5) * (Real.exp T_big * ((x - 1) / (1 + x))) := by ring
    rw [h6]
    have h7 : Real.exp T_big * ((x - 1) / (1 + x)) ≤ 1 / 40 :=
      (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans h5
    nlinarith only [h7, hsq'_pos]
  -- Check `spine_disjoint_of_transit_5d` at `δ_hi` (which ALSO gives spine `F` bounds on `[-(1+δ_hi), 1+δ_hi]`!)
  obtain ⟨hγ₀'_str, hspine_le_Fq, hspine_ge_Fp, hspine_ge_sp, hspine_le_sq⟩ :=
    spine_disjoint_of_transit_5d hF hXcut₀_eq hX_nn hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
      hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt hRch_pos hδhi_pos (by linarith only [hδhi_le, hδx_pos]) hδx_lt
      hφp_ma hcb_p hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφp_X D hψ_ma hψ_tgt hψ_W₀ hψ_P hψ_Q hψ_X
      ((hmobSP_hi _ ⟨by linarith only [hδhi_pos], by linarith only [hδhi_pos]⟩).trans (by linarith only [hsp'_lt]))
      ((hmobSQ_hi _ ⟨by linarith only [hδhi_pos], by linarith only [hδhi_pos]⟩).trans (by linarith only [hsq'_lt]))
  have hdrop0 : ∀ x : ℝ, dropCoord k (EuclideanSpace.single k x) = 0 := fun x => by
    ext j; dsimp [dropCoord]; rw [EuclideanSpace.single_apply, if_neg (k.succAbove_ne j)]
  have hexp0 : ∀ s : ℝ, expScale4 k s 0 = 0 := fun s => by simp [expScale4]
  have hsingle_tgt : ∀ x : ℝ, |x| < 1 + δ_x → EuclideanSpace.single k x ∈ ψ_ch.target := fun x hx => by
    rw [hψ_tgt, hdrop0, norm_zero]; exact ⟨hRch_pos, by simpa [EuclideanSpace.single_apply] using hx⟩
  -- Check spine `F` bounds on `[-(1 + δ_hi), 1 + δ_hi]` to extract `R_out > 0` by compactness!
  have hspine_ht : ∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi),
      a + 2 * η < F (ψ_ch.symm (EuclideanSpace.single k x)) ∧
      F (ψ_ch.symm (EuclideanSpace.single k x)) < b - 2 * η := by
    intro x hx
    by_cases h1 : x ≤ -1
    · have htgt := hsingle_tgt x (by rw [abs_le]; exact ⟨by linarith only [hx.1, hδhi_le, hδx_pos], by linarith only [h1, hδx_pos]⟩)
      have hlt_xp : x < -Real.tanh (T_big / 2) := h1.trans_lt (tanh_ratio_identities T_big).1.1
      rw [hψ_P _ htgt (by simpa [EuclideanSpace.single_apply] using hlt_xp), hdrop0, hexp0, EuclideanSpace.single_apply, if_pos rfl]
      have hmb := hmobSP_hi x ⟨hx.1, h1⟩
      have hcb : insertCoord k (0, mobiusSP s_p' T_big x) ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hmb, hsp'_lt, hrp])
      rw [hφp_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp only [lt_irrefl, ↓reduceIte, insertCoord_apply_same]
      have hsq_lt' : (mobiusSP s_p' T_big x) ^ 2 < r_p ^ 2 := by
        rw [← sq_abs (mobiusSP s_p' T_big x)]
        have : |mobiusSP s_p' T_big x| < r_p := by linarith only [hmb, hsp'_lt, hrp]
        nlinarith only [this, abs_nonneg (mobiusSP s_p' T_big x), hrp]
      exact ⟨by nlinarith only [hFp_gt, sq_nonneg (mobiusSP s_p' T_big x)], by linarith only [hsq_lt', hFpq_lt, hFq_lt, hrq]⟩
    · push Not at h1
      by_cases h2 : x < 1
      · have hle := hspine_le_Fq x ⟨h1, by linarith only [h2, hδhi_pos]⟩ 0 le_rfl
        have hge := hspine_ge_Fp x ⟨by linarith only [h1, hδhi_pos], h2⟩ 0 le_rfl
        rw [D.hΦs0] at hle hge
        exact ⟨by linarith only [hFp_gt, hge], by linarith only [hle, hFq_lt]⟩
      · push Not at h2
        have htgt := hsingle_tgt x (by rw [abs_le]; exact ⟨by linarith only [h2, hδx_pos], by linarith only [hx.2, hδhi_le, hδx_pos]⟩)
        have hgt_xq : Real.tanh (T_big / 2) < x := (tanh_ratio_identities T_big).2.1.2.trans_le h2
        rw [hψ_Q _ htgt (by simpa [EuclideanSpace.single_apply] using hgt_xq), hdrop0, hexp0, EuclideanSpace.single_apply, if_pos rfl]
        have hmb := hmobSQ_hi x ⟨h2, hx.2⟩
        have hcb : insertCoord k (0, mobiusSQ (s_q' / 5) T_big x) ∈ Metric.closedBall (0 : Euc5) r_q := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hmb, hsq'_lt, hrq])
        rw [D.hφq'_F _ hcb]; rw [morseQuad_eq_sum_ite]
        rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
        simp only [Nat.lt_succ_self, ↓reduceIte, insertCoord_apply_same]
        have hsq_lt' : (mobiusSQ (s_q' / 5) T_big x) ^ 2 < r_q ^ 2 := by
          rw [← sq_abs (mobiusSQ (s_q' / 5) T_big x)]
          have : |mobiusSQ (s_q' / 5) T_big x| < r_q := by linarith only [hmb, hsq'_lt, hrq]
          nlinarith only [this, abs_nonneg (mobiusSQ (s_q' / 5) T_big x), hrq]
        exact ⟨by linarith only [hsq_lt', hFpq_lt, hFp_gt, hrp], by nlinarith only [hFq_lt, sq_nonneg (mobiusSQ (s_q' / 5) T_big x)]⟩
  have hspine_hi_p : ∀ x ∈ Set.Icc (-Real.tanh (T_big / 2)) (1 + δ_hi),
      F p + s_p' ^ 2 / 2 < F (ψ_ch.symm (EuclideanSpace.single k x)) := by
    intro x hx
    by_cases h1 : x < 1
    · have := hspine_ge_sp x ⟨hx.1, h1⟩; nlinarith only [this, hsp'_pos]
    · push Not at h1
      have htgt := hsingle_tgt x (by rw [abs_le]; exact ⟨by linarith only [h1, hδx_pos], by linarith only [hx.2, hδhi_le, hδx_pos]⟩)
      have hgt_xq : Real.tanh (T_big / 2) < x := (tanh_ratio_identities T_big).2.1.2.trans_le h1
      rw [hψ_Q _ htgt (by simpa [EuclideanSpace.single_apply] using hgt_xq), hdrop0, hexp0, EuclideanSpace.single_apply, if_pos rfl]
      have hmb := hmobSQ_hi x ⟨h1, hx.2⟩
      have hcb : insertCoord k (0, mobiusSQ (s_q' / 5) T_big x) ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hmb, hsq'_lt, hrq])
      rw [D.hφq'_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp only [Nat.lt_succ_self, ↓reduceIte, insertCoord_apply_same]
      have hsq_lt' : (mobiusSQ (s_q' / 5) T_big x) ^ 2 < r_q ^ 2 := by
        rw [← sq_abs (mobiusSQ (s_q' / 5) T_big x)]
        have : |mobiusSQ (s_q' / 5) T_big x| < r_q := by linarith only [hmb, hsq'_lt, hrq]
        nlinarith only [this, abs_nonneg (mobiusSQ (s_q' / 5) T_big x), hrq]
      nlinarith only [hsq_lt', hFpq_lt, hsp'_pos, hsp'_lt, hrp]
  have hspine_lo_q : ∀ x ∈ Set.Icc (-(1 + δ_hi)) (Real.tanh (T_big / 2)),
      F (ψ_ch.symm (EuclideanSpace.single k x)) < F q - (s_q' / 5) ^ 2 / 2 := by
    intro x hx
    by_cases h1 : -1 < x
    · have := hspine_le_sq x ⟨h1, hx.2⟩; nlinarith only [this, hsq'_pos]
    · push Not at h1
      have htgt := hsingle_tgt x (by rw [abs_le]; exact ⟨by linarith only [hx.1, hδhi_le, hδx_pos], by linarith only [h1, hδx_pos]⟩)
      have hlt_xp : x < -Real.tanh (T_big / 2) := h1.trans_lt (tanh_ratio_identities T_big).1.1
      rw [hψ_P _ htgt (by simpa [EuclideanSpace.single_apply] using hlt_xp), hdrop0, hexp0, EuclideanSpace.single_apply, if_pos rfl]
      have hmb := hmobSP_hi x ⟨hx.1, h1⟩
      have hcb : insertCoord k (0, mobiusSP s_p' T_big x) ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hmb, hsp'_lt, hrp])
      rw [hφp_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp only [lt_irrefl, ↓reduceIte, insertCoord_apply_same]
      have hsq_lt' : (mobiusSP s_p' T_big x) ^ 2 < r_p ^ 2 := by
        rw [← sq_abs (mobiusSP s_p' T_big x)]
        have : |mobiusSP s_p' T_big x| < r_p := by linarith only [hmb, hsp'_lt, hrp]
        nlinarith only [this, abs_nonneg (mobiusSP s_p' T_big x), hrp]
      nlinarith only [hsq_lt', hFpq_lt, hsq'_pos, hsq'_lt, hrq]
  -- Extract `R_out > 0` by `metric_tube_Icc_zero` on `Euc4 × ℝ`!
  have hFψ_cont : ContinuousOn (fun p : Euc4 × ℝ => F (ψ_ch.symm (insertCoord k p)))
      (Metric.ball (0 : Euc4) R_ch ×ˢ Set.Ioo (-(1 + δ_x)) (1 + δ_x)) := by
    refine (hF.continuous.comp_continuousOn (ψ_ch.continuousOn_symm.comp (insertCoord k).continuous.continuousOn ?_))
    rintro ⟨w, x⟩ ⟨hw, hx⟩; rw [hψ_tgt, dropCoord_insertCoord, insertCoord_apply_same]
    exact ⟨by rwa [Metric.mem_ball, dist_zero_right] at hw, abs_lt.mpr hx⟩
  have hFψ_at : ∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi), ContinuousAt (fun p : Euc4 × ℝ => F (ψ_ch.symm (insertCoord k p))) (0, x) := fun x hx =>
    hFψ_cont.continuousAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
      ⟨Metric.mem_ball_self hRch_pos, by linarith only [hx.1, hδhi_le, hδx_pos], by linarith only [hx.2, hδhi_le, hδx_pos]⟩)
  have h0_ins : ∀ x : ℝ, insertCoord k (0, x) = EuclideanSpace.single k x := fun x => by
    ext i; by_cases hik : i = k
    · subst hik; simp [insertCoord_apply_same, EuclideanSpace.single_apply]
    · simp [insertCoord_apply_ne k hik, EuclideanSpace.single_apply, hik]
  have htube_ht_lo : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi), a + 2 * η < F (ψ_ch.symm (insertCoord k (w, x))) :=
    metric_tube_Icc_zero (f := fun p => -(F (ψ_ch.symm (insertCoord k p)))) (c := -(a + 2 * η))
      (fun x hx => (hFψ_at x hx).neg) (fun x hx => by dsimp only; rw [h0_ins]; linarith only [(hspine_ht x hx).1])
      |>.mono fun w hw x hx => by linarith only [hw x hx]
  have htube_ht_hi : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi), F (ψ_ch.symm (insertCoord k (w, x))) < b - 2 * η :=
    metric_tube_Icc_zero (f := fun p => F (ψ_ch.symm (insertCoord k p))) (c := b - 2 * η)
      hFψ_at (fun x hx => by dsimp only; rw [h0_ins]; exact (hspine_ht x hx).2)
  have htube_p : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ x ∈ Set.Icc (-Real.tanh (T_big / 2)) (1 + δ_hi),
      F p + s_p' ^ 2 / 2 < F (ψ_ch.symm (insertCoord k (w, x))) :=
    metric_tube_Icc_zero (f := fun p => -(F (ψ_ch.symm (insertCoord k p)))) (c := -(F p + s_p' ^ 2 / 2))
      (fun x hx => (hFψ_at x ⟨by linarith only [hx.1, (tanh_ratio_identities T_big).1.1, hδhi_pos], hx.2⟩).neg)
      (fun x hx => by dsimp only; rw [h0_ins]; linarith only [hspine_hi_p x hx])
      |>.mono fun w hw x hx => by linarith only [hw x hx]
  have htube_q : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ x ∈ Set.Icc (-(1 + δ_hi)) (Real.tanh (T_big / 2)),
      F (ψ_ch.symm (insertCoord k (w, x))) < F q - (s_q' / 5) ^ 2 / 2 :=
    metric_tube_Icc_zero (f := fun p => F (ψ_ch.symm (insertCoord k p))) (c := F q - (s_q' / 5) ^ 2 / 2)
      (fun x hx => hFψ_at x ⟨hx.1, by linarith only [hx.2, (tanh_ratio_identities T_big).2.1.2, hδhi_pos]⟩)
      (fun x hx => by dsimp only; rw [h0_ins]; exact hspine_lo_q x hx)
  obtain ⟨r_tube, hrtube_pos, hrtube_sub⟩ := Metric.eventually_nhds_iff.mp
    (htube_ht_lo.and (htube_ht_hi.and (htube_p.and htube_q)))
  let R_out : ℝ := min (r_tube / 2) (min (R_ch / 4) (min (Real.exp (-T_big) * r_p / 8) (Real.exp (-T_big) * r_q / 8)))
  have hRout_pos : 0 < R_out := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hRout_lt_Rch : 2 * R_out < R_ch := by
    have : R_out ≤ R_ch / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith only [this, hRch_pos]
  have hRout_rp : Real.exp T_big * R_out ≤ r_p / 8 := by
    have h1 : R_out ≤ Real.exp (-T_big) * r_p / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hprod : Real.exp T_big * Real.exp (-T_big) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp T_big * R_out ≤ Real.exp T_big * (Real.exp (-T_big) * r_p / 8) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (Real.exp T_big * Real.exp (-T_big)) * (r_p / 8) := by ring
      _ = r_p / 8 := by rw [hprod, one_mul]
  have hRout_rq : Real.exp T_big * R_out ≤ r_q / 8 := by
    have h1 : R_out ≤ Real.exp (-T_big) * r_q / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hprod : Real.exp T_big * Real.exp (-T_big) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp T_big * R_out ≤ Real.exp T_big * (Real.exp (-T_big) * r_q / 8) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (Real.exp T_big * Real.exp (-T_big)) * (r_q / 8) := by ring
      _ = r_q / 8 := by rw [hprod, one_mul]
  have hRout_props : ∀ w : Euc4, ‖w‖ ≤ R_out →
      (∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi), a + 2 * η < F (ψ_ch.symm (insertCoord k (w, x))) ∧ F (ψ_ch.symm (insertCoord k (w, x))) < b - 2 * η) ∧
      (∀ x ∈ Set.Icc (-Real.tanh (T_big / 2)) (1 + δ_hi), F p + s_p' ^ 2 / 2 < F (ψ_ch.symm (insertCoord k (w, x)))) ∧
      (∀ x ∈ Set.Icc (-(1 + δ_hi)) (Real.tanh (T_big / 2)), F (ψ_ch.symm (insertCoord k (w, x))) < F q - (s_q' / 5) ^ 2 / 2) := fun w hw => by
    have hlt : dist w 0 < r_tube := by rw [dist_zero_right]; have : R_out ≤ r_tube / 2 := min_le_left _ _; linarith only [hw, this, hrtube_pos]
    obtain ⟨h1, h2, h3, h4⟩ := hrtube_sub hlt
    exact ⟨fun x hx => ⟨h1 x hx, h2 x hx⟩, h3, h4⟩
  -- Now choose `δ_box ∈ (0, δ_hi]` TINY so `|mobiusSP (-(1+3δ/4))| < min (s_p'/2) (e^{T_big} R_out / 2)`
  -- and `|mobiusSQ (1+3δ/4)| < min (s_q'/10) (e^{T_big} R_out / 2)`!
  let c_mob : ℝ := min (min (s_p' / 2) (s_q' / 10)) (Real.exp T_big * R_out / 2)
  have hcmob_pos : 0 < c_mob := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let δ_box : ℝ := min δ_hi (min (c_mob / (s_p' * Real.exp T_big)) (c_mob / ((s_q' / 5) * Real.exp T_big)))
  have hδbox_pos : 0 < δ_box := lt_min hδhi_pos (lt_min (div_pos hcmob_pos (by positivity)) (div_pos hcmob_pos (by positivity)))
  have hδbox_le_hi : δ_box ≤ δ_hi := min_le_left _ _
  have hδbox_le_x : δ_box ≤ δ_x := hδbox_le_hi.trans (by linarith only [hδhi_le, hδx_pos])
  have hmobSP_box : |mobiusSP s_p' T_big (-(1 + 3 * δ_box / 4))| < c_mob := by
    have hnp : mobiusSP s_p' T_big (-(1 + 3 * δ_box / 4)) ≤ 0 := by
      dsimp [mobiusSP]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hδbox_pos]) (by linarith only [hδbox_pos]))
    rw [abs_of_nonpos hnp]; dsimp [mobiusSP]
    have h1 : -(s_p' * Real.exp T_big * ((1 + -(1 + 3 * δ_box / 4)) / (1 - -(1 + 3 * δ_box / 4)))) =
        (s_p' * Real.exp T_big) * ((3 * δ_box / 4) / (2 + 3 * δ_box / 4)) := by ring
    rw [h1]
    have h2 : (3 * δ_box / 4) / (2 + 3 * δ_box / 4) < δ_box / 2 := by
      rw [div_lt_div_iff₀ (by linarith only [hδbox_pos]) (by norm_num)]; nlinarith only [hδbox_pos]
    have h3 : δ_box ≤ c_mob / (s_p' * Real.exp T_big) := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : (s_p' * Real.exp T_big) * (δ_box / 2) ≤ c_mob / 2 := by
      have hm := mul_le_mul_of_nonneg_left h3 (show 0 ≤ s_p' * Real.exp T_big by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at hm; linarith only [hm]
    have h5 := mul_lt_mul_of_pos_left h2 (show 0 < s_p' * Real.exp T_big by positivity)
    linarith only [h5, h4, hcmob_pos]
  have hmobSQ_box : |mobiusSQ (s_q' / 5) T_big (1 + 3 * δ_box / 4)| < c_mob := by
    have hnp : mobiusSQ (s_q' / 5) T_big (1 + 3 * δ_box / 4) ≤ 0 := by
      dsimp [mobiusSQ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hδbox_pos]) (by linarith only [hδbox_pos]))
    rw [abs_of_nonpos hnp]; dsimp [mobiusSQ]
    have h1 : -(s_q' / 5 * Real.exp T_big * ((1 - (1 + 3 * δ_box / 4)) / (1 + (1 + 3 * δ_box / 4)))) =
        ((s_q' / 5) * Real.exp T_big) * ((3 * δ_box / 4) / (2 + 3 * δ_box / 4)) := by ring
    rw [h1]
    have h2 : (3 * δ_box / 4) / (2 + 3 * δ_box / 4) < δ_box / 2 := by
      rw [div_lt_div_iff₀ (by linarith only [hδbox_pos]) (by norm_num)]; nlinarith only [hδbox_pos]
    have h3 : δ_box ≤ c_mob / ((s_q' / 5) * Real.exp T_big) := (min_le_right _ _).trans (min_le_right _ _)
    have h4 : ((s_q' / 5) * Real.exp T_big) * (δ_box / 2) ≤ c_mob / 2 := by
      have hm := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (s_q' / 5) * Real.exp T_big by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at hm; linarith only [hm]
    have h5 := mul_lt_mul_of_pos_left h2 (show 0 < (s_q' / 5) * Real.exp T_big by positivity)
    linarith only [h5, h4, hcmob_pos]
  -- Helper: `D.Φ_str` along `modelMorseVF k` inside `ψ_ch` on `(-1, 1)` when `‖expScale4 k s w‖ ≤ R_out`!
  let rk : ℝ → ℝ → ℝ := fun x₀ t =>
    ((1 + x₀) * Real.exp (2 * t) - (1 - x₀)) / ((1 + x₀) * Real.exp (2 * t) + (1 - x₀))
  have hflow_ψ_mid : ∀ (w : Euc4) (x₀ a_t b_t : ℝ), x₀ ∈ Set.Ioo (-1 : ℝ) 1 → a_t ≤ 0 → 0 ≤ b_t →
      (∀ s ∈ Set.Icc a_t b_t, ‖expScale4 k s w‖ ≤ R_out) →
      ∀ t ∈ Set.Icc a_t b_t,
        D.Φ_str t (ψ_ch.symm (insertCoord k (w, x₀))) = ψ_ch.symm (insertCoord k (expScale4 k t w, rk x₀ t)) ∧
        D.Φ_str t (ψ_ch.symm (insertCoord k (w, x₀))) ∈ W₀ ∧ rk x₀ t ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro w x₀ a_t b_t hx₀ ha hb hw_bd
    have hden_pos : ∀ s : ℝ, 0 < (1 + x₀) * Real.exp (2 * s) + (1 - x₀) := fun s => by
      nlinarith only [hx₀.1, hx₀.2, Real.exp_pos (2 * s)]
    have hrk_Ioo : ∀ s : ℝ, rk x₀ s ∈ Set.Ioo (-1 : ℝ) 1 := fun s => by
      have hd := hden_pos s; dsimp [rk]; rw [Set.mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
      exact ⟨by nlinarith only [hx₀.1, Real.exp_pos (2 * s)], by nlinarith only [hx₀.2]⟩
    let γ : ℝ → Euc5 := fun s => insertCoord k (expScale4 k s w, rk x₀ s)
    have hγ0 : γ 0 = insertCoord k (w, x₀) := by
      dsimp [γ, rk]; rw [expScale4_zero, mul_zero, Real.exp_zero, mul_one]; congr 1; congr 1; ring
    have hγ_tgt : ∀ s ∈ Set.Icc a_t b_t, γ s ∈ ψ_ch.target := fun s hs => by
      rw [hψ_tgt]; dsimp [γ]; rw [dropCoord_insertCoord, insertCoord_apply_same]
      exact ⟨(hw_bd s hs).trans_lt (by linarith only [hRout_lt_Rch, hRout_pos]),
        by rw [abs_lt]; exact ⟨by linarith only [(hrk_Ioo s).1, hδx_pos], by linarith only [(hrk_Ioo s).2, hδx_pos]⟩⟩
    have hγ_d : ∀ s : ℝ, HasDerivAt γ (modelMorseVF k (γ s)) s := fun s => by
      have hw_d : HasDerivAt (fun u => expScale4 k u w)
          ((-2 : ℝ) • projU4 k (expScale4 k s w) + (2 : ℝ) • projV4 k (expScale4 k s w)) s := by
        have hu : HasDerivAt (fun u => Real.exp (-2 * u) • projU4 k w) ((-2 * Real.exp (-2 * s)) • projU4 k w) s := by
          convert ((Real.hasDerivAt_exp (-2 * s)).comp s ((hasDerivAt_id s).const_mul (-2))).smul_const (projU4 k w) using 1; congr 1; ring
        have hv : HasDerivAt (fun u => Real.exp (2 * u) • projV4 k w) ((2 * Real.exp (2 * s)) • projV4 k w) s := by
          convert ((Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).smul_const (projV4 k w) using 1; congr 1; ring
        convert hu.add hv using 1
        dsimp [expScale4]; rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          projU4_projU4, projU4_projV4, projV4_projU4, projV4_projV4, smul_zero, smul_zero, add_zero, zero_add, smul_smul, smul_smul]
      have he : HasDerivAt (fun u => (1 + x₀) * Real.exp (2 * u)) (2 * (1 + x₀) * Real.exp (2 * s)) s := by
        convert ((Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).const_mul (1 + x₀) using 1; ring
      have hd1 : HasDerivAt (rk x₀) (1 - (rk x₀ s) ^ 2) s := by
        convert (he.sub_const (1 - x₀)).div (he.add_const (1 - x₀)) (hden_pos s).ne' using 1
        dsimp [rk]; field_simp [(hden_pos s).ne']; ring
      convert (insertCoord k).hasFDerivAt.comp_hasDerivAt s (hw_d.prodMk hd1) using 1
      ext i; by_cases hik : i = k
      · subst hik; simp [γ, modelMorseVF, insertCoord_apply_same, lt_irrefl]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        dsimp [γ, modelMorseVF]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
        by_cases hlt : j.1 < k.1
        · have hj1 : (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; exact hlt
          simp [hj1, projU4, projV4, hlt, not_le.mpr hlt]
        · have hj1 : ¬ (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1); omega
          simp [hj1, k.succAbove_ne j, projU4, projV4, hlt, not_lt.mp hlt]
    have hc_cont : ContinuousOn (fun s => ψ_ch.symm (γ s)) (Set.Icc a_t b_t) :=
      ψ_ch.continuousOn_symm.comp (fun s _ => (hγ_d s).continuousAt.continuousWithinAt) hγ_tgt
    have hc_ic : D.X_str_cut.IsIntegralCurve (fun s => ψ_ch.symm (γ s)) (Set.Ioo a_t b_t) := by
      refine ⟨hc_cont.mono Set.Ioo_subset_Icc_self, fun s hs e he hmem => ?_⟩
      have hsI : s ∈ Set.Icc a_t b_t := ⟨hs.1.le, hs.2.le⟩
      have hψ_cd := contMDiffOn_symm_of_mem_maximalAtlas hψ_ma
      have he_cd := contMDiffOn_of_mem_maximalAtlas he
      have htrans_cd : ContDiffAt ℝ ∞ (e ∘ ψ_ch.symm) (γ s) :=
        ((he_cd.contMDiffAt (e.open_source.mem_nhds hmem)).comp (γ s)
          (hψ_cd.contMDiffAt (ψ_ch.open_target.mem_nhds (hγ_tgt s hsI)))).contDiffAt
      have hd_comp := (htrans_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hγ_d s)
      have hvec : fderiv ℝ (e ∘ ψ_ch.symm) (γ s) (modelMorseVF k (γ s)) = chartVec e D.X_str_cut.toFun (e (ψ_ch.symm (γ s))) := by
        rw [← hψ_X _ (hγ_tgt s hsI)]; dsimp only [chartVec]
        rw [e.left_inv hmem, D.hXstrcut_eq _ (hψ_W₀ (ψ_ch.map_target (hγ_tgt s hsI)))]
        have h1 := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) (γ s) (f := ψ_ch.symm) (g := e)
          ((he_cd.contMDiffAt (e.open_source.mem_nhds hmem)).mdifferentiableAt (by simp))
          ((hψ_cd.contMDiffAt (ψ_ch.open_target.mem_nhds (hγ_tgt s hsI))).mdifferentiableAt (by simp))
        have hmf : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ ψ_ch.symm) (γ s) = fderiv ℝ (e ∘ ψ_ch.symm) _ := mfderiv_model_eq_fderiv _ _
        rw [← hmf, h1, ContinuousLinearMap.comp_apply]
        have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) (ψ_ch.symm (γ s)) (f := ψ_ch) (g := ψ_ch.symm)
          (by rw [ψ_ch.right_inv (hγ_tgt s hsI)]; exact (hψ_cd.contMDiffAt (ψ_ch.open_target.mem_nhds (hγ_tgt s hsI))).mdifferentiableAt (by simp))
          (((contMDiffOn_of_mem_maximalAtlas hψ_ma).contMDiffAt (ψ_ch.open_source.mem_nhds (ψ_ch.map_target (hγ_tgt s hsI)))).mdifferentiableAt (by simp))
        rw [ψ_ch.right_inv (hγ_tgt s hsI)] at hcomp2
        have hev : (ψ_ch.symm ∘ ψ_ch) =ᶠ[𝓝 (ψ_ch.symm (γ s))] id :=
          Filter.eventually_of_mem (ψ_ch.open_source.mem_nhds (ψ_ch.map_target (hγ_tgt s hsI))) fun z hz => ψ_ch.left_inv hz
        have hid : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (ψ_ch.symm ∘ ψ_ch) (ψ_ch.symm (γ s)) = ContinuousLinearMap.id ℝ _ := by
          rw [hev.mfderiv_eq, mfderiv_id]
        rw [hid] at hcomp2
        rw [(congrArg (fun L => L (D.X_str.toFun (ψ_ch.symm (γ s)))) hcomp2).symm]
      simpa [Function.comp_def, hvec] using hd_comp
    rcases eq_or_lt_of_le (ha.trans hb) with h0 | hlt
    · intro t ht; have : t = 0 := le_antisymm (ht.2.trans (by linarith only [ha, hb, h0])) ((by linarith only [ha, hb, h0] : 0 ≤ a_t).trans ht.1)
      subst this; rw [D.hΦs0, expScale4_zero, show rk x₀ 0 = x₀ by dsimp [rk]; rw [mul_zero, Real.exp_zero, mul_one]; ring]
      exact ⟨rfl, hψ_W₀ (ψ_ch.map_target (by simpa [hγ0] using hγ_tgt 0 ht)), hx₀⟩
    · have hflow := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve hlt hc_cont hc_ic
        (t_start := 0) (x := ψ_ch.symm (γ a_t)) (by rw [D.hΦs0])
      have h0eq : D.Φ_str (-a_t) (ψ_ch.symm (γ a_t)) = ψ_ch.symm (insertCoord k (w, x₀)) := by
        have := hflow 0 ⟨ha, hb⟩; rwa [zero_add, zero_sub, hγ0] at this
      have hBa : D.Φ_str a_t (ψ_ch.symm (insertCoord k (w, x₀))) = ψ_ch.symm (γ a_t) := by
        rw [← h0eq, D.hΦs_add, add_neg_cancel, D.hΦs0]
      intro t ht
      have hEq : D.Φ_str t (ψ_ch.symm (insertCoord k (w, x₀))) = ψ_ch.symm (γ t) := by
        calc D.Φ_str t (ψ_ch.symm (insertCoord k (w, x₀))) = D.Φ_str ((t - a_t) + a_t) _ := by congr 1; ring
          _ = D.Φ_str (t - a_t) (D.Φ_str a_t _) := (D.hΦs_add _ _ _).symm
          _ = D.Φ_str (t - a_t) (ψ_ch.symm (γ a_t)) := by rw [hBa]
          _ = ψ_ch.symm (γ t) := by have := hflow t ht; rwa [zero_add] at this
      exact ⟨hEq, hEq ▸ hψ_W₀ (ψ_ch.map_target (hγ_tgt t ht)), hrk_Ioo t⟩
  -- Step 4: Build compact `C_fwd` & `C_bwd` and prove EVERY point transits avoiding `S_core`!
  let L_mod : ℝ := 1 + 3 * δ_box / 4
  let L_box : ℝ := 1 + 2 * δ_box / 3
  let S_core : Set M := ψ_ch.symm '' {y : Euc5 | dropCoord k y = 0 ∧ |y k| ≤ L_box}
  let B_fwd : Set Euc5 := {y : Euc5 | projU4 k (dropCoord k y) = 0 ∧
    ((y k = -L_mod ∧ ‖projV4 k (dropCoord k y)‖ ≤ R_out) ∨
     (‖projV4 k (dropCoord k y)‖ = R_out ∧ |y k| ≤ L_mod))}
  let B_bwd : Set Euc5 := {y : Euc5 | projV4 k (dropCoord k y) = 0 ∧
    ((y k = L_mod ∧ ‖projU4 k (dropCoord k y)‖ ≤ R_out) ∨
     (‖projU4 k (dropCoord k y)‖ = R_out ∧ |y k| ≤ L_mod))}
  have hBfwd_sub : B_fwd ⊆ ψ_ch.target := fun y hy => by
    rw [hψ_tgt]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by
      have h1 : dropCoord k y = projV4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, zero_add]
      rw [h1]; rcases hy.2 with ⟨_, hle⟩ | ⟨heq, _⟩; · exact hle; · exact heq.le
    refine ⟨hdn.trans_lt (by linarith only [hRout_lt_Rch, hRout_pos]), ?_⟩
    rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
    · rw [heq, abs_neg, abs_of_pos (by dsimp [L_mod]; linarith only [hδbox_pos])]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_x]
    · exact hle.trans_lt (by dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_x])
  have hBbwd_sub : B_bwd ⊆ ψ_ch.target := fun y hy => by
    rw [hψ_tgt]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by
      have h1 : dropCoord k y = projU4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, add_zero]
      rw [h1]; rcases hy.2 with ⟨_, hle⟩ | ⟨heq, _⟩; · exact hle; · exact heq.le
    refine ⟨hdn.trans_lt (by linarith only [hRout_lt_Rch, hRout_pos]), ?_⟩
    rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
    · rw [heq, abs_of_pos (by dsimp [L_mod]; linarith only [hδbox_pos])]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_x]
    · exact hle.trans_lt (by dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_x])
  have hBfwd_cpt : IsCompact B_fwd := by
    have hcl : IsClosed B_fwd :=
      (isClosed_eq ((projU4 k).continuous.comp (dropCoord k).continuous) continuous_const).inter
        (((isClosed_eq (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous continuous_const).inter
            (isClosed_le (continuous_norm.comp ((projV4 k).continuous.comp (dropCoord k).continuous)) continuous_const)).union
          ((isClosed_eq (continuous_norm.comp ((projV4 k).continuous.comp (dropCoord k).continuous)) continuous_const).inter
            (isClosed_le (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const)))
    refine (isCompact_closedBall (0 : Euc5) (R_out + L_mod)).of_isClosed_subset hcl fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← insertCoord_dropCoord k y]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by
      have h1 : dropCoord k y = projV4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, zero_add]
      rw [h1]; rcases hy.2 with ⟨_, hle⟩ | ⟨heq, _⟩; · exact hle; · exact heq.le
    have hkn : |y k| ≤ L_mod := by
      rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
      · rw [heq, abs_neg, abs_of_pos (by dsimp [L_mod]; linarith only [hδbox_pos])]
      · exact hle
    exact (norm_insertCoord_le k _ _).trans (by linarith only [hdn, hkn])
  have hBbwd_cpt : IsCompact B_bwd := by
    have hcl : IsClosed B_bwd :=
      (isClosed_eq ((projV4 k).continuous.comp (dropCoord k).continuous) continuous_const).inter
        (((isClosed_eq (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous continuous_const).inter
            (isClosed_le (continuous_norm.comp ((projU4 k).continuous.comp (dropCoord k).continuous)) continuous_const)).union
          ((isClosed_eq (continuous_norm.comp ((projU4 k).continuous.comp (dropCoord k).continuous)) continuous_const).inter
            (isClosed_le (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const)))
    refine (isCompact_closedBall (0 : Euc5) (R_out + L_mod)).of_isClosed_subset hcl fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← insertCoord_dropCoord k y]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by
      have h1 : dropCoord k y = projU4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, add_zero]
      rw [h1]; rcases hy.2 with ⟨_, hle⟩ | ⟨heq, _⟩; · exact hle; · exact heq.le
    have hkn : |y k| ≤ L_mod := by
      rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
      · rw [heq, abs_of_pos (by dsimp [L_mod]; linarith only [hδbox_pos])]
      · exact hle
    exact (norm_insertCoord_le k _ _).trans (by linarith only [hdn, hkn])
  let C_fwd : Set M := ψ_ch.symm '' B_fwd
  let C_bwd : Set M := ψ_ch.symm '' B_bwd
  have hCfwd_cpt : IsCompact C_fwd := hBfwd_cpt.image_of_continuousOn (ψ_ch.continuousOn_symm.mono hBfwd_sub)
  have hCbwd_cpt : IsCompact C_bwd := hBbwd_cpt.image_of_continuousOn (ψ_ch.continuousOn_symm.mono hBbwd_sub)
  -- Helper: `F (ψ_ch.symm y) > F p + (mobiusSP s_p' T_big (-L_box))²` on `B_fwd`,
  -- and `F (ψ_ch.symm y) < F q - (mobiusSQ (s_q'/5) T_big L_box)²` on `B_bwd`!
  have hCfwd_F_gt : ∀ y ∈ B_fwd, ∀ x ∈ Set.Icc (-L_box) (-1 : ℝ),
      F (ψ_ch.symm (EuclideanSpace.single k x)) < F (ψ_ch.symm y) := by
    intro y hy x hx
    have hFx_le : F (ψ_ch.symm (EuclideanSpace.single k x)) ≤ F p + (mobiusSP s_p' T_big (-L_box)) ^ 2 := by
      have htgt := hsingle_tgt x (by rw [abs_le]; exact ⟨by dsimp [L_box] at hx; linarith only [hx.1, hδbox_pos, hδbox_le_x], by linarith only [hx.2, hδx_pos]⟩)
      have hlt_xp : x < -Real.tanh (T_big / 2) := hx.2.trans_lt (tanh_ratio_identities T_big).1.1
      rw [hψ_P _ htgt (by simpa [EuclideanSpace.single_apply] using hlt_xp), hdrop0, hexp0, EuclideanSpace.single_apply, if_pos rfl]
      have hmb := hmobSP_hi x ⟨by dsimp [L_box] at hx; linarith only [hx.1, hδbox_pos, hδbox_le_hi], hx.2⟩
      have hcb : insertCoord k (0, mobiusSP s_p' T_big x) ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hmb, hsp'_lt, hrp])
      rw [hφp_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp only [lt_irrefl, ↓reduceIte, insertCoord_apply_same]
      have hmono : mobiusSP s_p' T_big (-L_box) ≤ mobiusSP s_p' T_big x := by
        dsimp [mobiusSP]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by dsimp [L_box]; linarith only [hδbox_pos]) (by linarith only [hx.2])]; nlinarith only [hx.1]
      have hnp : mobiusSP s_p' T_big x ≤ 0 := by
        dsimp [mobiusSP]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.2]) (by linarith only [hx.2]))
      nlinarith only [hmono, hnp]
    have hFy_gt : F p + (mobiusSP s_p' T_big (-L_box)) ^ 2 < F (ψ_ch.symm y) := by
      have hdn : ‖dropCoord k y‖ ≤ R_out := by
        have h1 : dropCoord k y = projV4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, zero_add]
        rw [h1]; rcases hy.2 with ⟨_, hle⟩ | ⟨heq, _⟩; · exact hle; · exact heq.le
      by_cases hyP : y k < -Real.tanh (T_big / 2)
      · rw [hψ_P y (hBfwd_sub hy) hyP]
        have hev : expScale4 k (T_big / 2) (dropCoord k y) = Real.exp T_big • dropCoord k y := by
          dsimp [expScale4]; rw [hy.1, smul_zero, zero_add]
          have h1 : projV4 k (dropCoord k y) = dropCoord k y := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, zero_add]
          rw [h1]; congr 1; ring
        have hmb_lt : |mobiusSP s_p' T_big (y k)| < s_p' := by
          by_cases hle1 : y k ≤ -1
          · exact (hmobSP_hi (y k) ⟨by
              rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
              · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_hi]
              · linarith only [(abs_le.mp hle).1, hδbox_pos, hδbox_le_hi], hle1⟩).trans (by linarith only [hsp'_pos])
          · push Not at hle1
            have hpos : 0 < mobiusSP s_p' T_big (y k) := by
              dsimp [mobiusSP]; exact mul_pos (by positivity) (div_pos (by linarith only [hle1]) (by linarith only [hyP, (tanh_ratio_identities T_big).1.2]))
            rw [abs_of_pos hpos]; dsimp [mobiusSP]
            have hrat : (1 + y k) / (1 - y k) < Real.exp (-T_big) := by
              rw [← (tanh_ratio_identities T_big).2.2.1]
              have hI := (tanh_ratio_identities T_big).1
              rw [div_lt_div_iff₀ (by linarith only [hyP, hI.2]) (by linarith only [hI.2])]; nlinarith only [hyP]
            have hm := mul_lt_mul_of_pos_left hrat (show 0 < s_p' * Real.exp T_big by positivity)
            rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
        have hcb : insertCoord k (expScale4 k (T_big / 2) (dropCoord k y), mobiusSP s_p' T_big (y k)) ∈ Metric.closedBall (0 : Euc5) r_p := by
          rw [hev, Metric.mem_closedBall, dist_zero_right]
          refine (norm_insertCoord_le k _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have h1 : Real.exp T_big * ‖dropCoord k y‖ ≤ r_p / 8 :=
            (mul_le_mul_of_nonneg_left hdn (Real.exp_pos _).le).trans hRout_rp
          linarith only [h1, hmb_lt, hsp'_lt, hrp]
        rw [hφp_F _ hcb, hev]
        have hmq : morseQuad k.1 5 (insertCoord k (Real.exp T_big • dropCoord k y, mobiusSP s_p' T_big (y k))) =
            Real.exp T_big ^ 2 * ‖dropCoord k y‖ ^ 2 + (mobiusSP s_p' T_big (y k)) ^ 2 := by
          have h1 : morseQuad k.1 5 (insertCoord k (Real.exp T_big • dropCoord k y, mobiusSP s_p' T_big (y k))) =
              ‖insertCoord k (Real.exp T_big • dropCoord k y, mobiusSP s_p' T_big (y k))‖ ^ 2 := by
            rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Real.norm_eq_abs, sq_abs]
            by_cases hi : i.1 < k.1
            · simp only [hi, ↓reduceIte]
              have hik : i ≠ k := Fin.ne_of_lt hi
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
              have hltj : j.1 < k.1 := by
                by_contra hge; push Not at hge
                have : (k.succAbove j).1 = j.1 + 1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact hge)]; rfl
                omega
              have huj := congrArg (fun v : Euc4 => v j) hy.1
              have hproj : projU4 k (dropCoord k y) j = dropCoord k y j := by dsimp [projU4]; exact if_pos hltj
              rw [hproj] at huj; rw [insertCoord_apply_succAbove]; simp [huj]
            · simp [hi]
          rw [h1, norm_sq_insertCoord, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        rw [hmq]
        rcases hy.2 with ⟨heq, _⟩ | ⟨heqR, _⟩
        · have hlt_m : mobiusSP s_p' T_big (-L_mod) < mobiusSP s_p' T_big (-L_box) := by
            dsimp [mobiusSP]; refine mul_lt_mul_of_pos_left ?_ (by positivity)
            rw [div_lt_div_iff₀ (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos])]
            dsimp [L_mod, L_box]; nlinarith only [hδbox_pos]
          have hnp : mobiusSP s_p' T_big (-L_box) < 0 := by
            dsimp [mobiusSP]; exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by dsimp [L_box]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos]))
          rw [heq]; nlinarith only [hlt_m, hnp, sq_nonneg (Real.exp T_big * ‖dropCoord k y‖)]
        · have hdn_eq : ‖dropCoord k y‖ = R_out := by
            have h1 : dropCoord k y = projV4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, zero_add]
            rw [h1, heqR]
          have hlt_m : |mobiusSP s_p' T_big (-L_box)| < Real.exp T_big * R_out / 2 := by
            have hle_m : mobiusSP s_p' T_big (-L_mod) ≤ mobiusSP s_p' T_big (-L_box) := by
              dsimp [mobiusSP]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_div_iff₀ (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos])]
              dsimp [L_mod, L_box]; nlinarith only [hδbox_pos]
            have hnp : mobiusSP s_p' T_big (-L_box) ≤ 0 := by
              dsimp [mobiusSP]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by dsimp [L_box]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos]))
            have hnp2 : mobiusSP s_p' T_big (-L_mod) ≤ 0 := hle_m.trans hnp
            rw [abs_of_nonpos hnp]
            have hc2 : c_mob ≤ Real.exp T_big * R_out / 2 := min_le_right _ _
            rw [abs_of_nonpos hnp2] at hmobSP_box; linarith only [hle_m, hmobSP_box, hc2]
          rw [hdn_eq, ← sq_abs (mobiusSP s_p' T_big (-L_box))]
          nlinarith only [hlt_m, abs_nonneg (mobiusSP s_p' T_big (-L_box)), Real.exp_pos T_big, hRout_pos, sq_nonneg (mobiusSP s_p' T_big (y k))]
      · push Not at hyP
        have hI : y k ∈ Set.Icc (-Real.tanh (T_big / 2)) (1 + δ_hi) := ⟨hyP, by
          rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
          · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδhi_pos]
          · linarith only [(abs_le.mp hle).2, hδbox_pos, hδbox_le_hi]⟩
        have hFgt := (hRout_props (dropCoord k y) hdn).2.1 (y k) hI
        rw [insertCoord_dropCoord] at hFgt
        have hlt_m : |mobiusSP s_p' T_big (-L_box)| < s_p' / 2 := by
          have hle_m : mobiusSP s_p' T_big (-L_mod) ≤ mobiusSP s_p' T_big (-L_box) := by
            dsimp [mobiusSP]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos])]
            dsimp [L_mod, L_box]; nlinarith only [hδbox_pos]
          have hnp : mobiusSP s_p' T_big (-L_box) ≤ 0 := by
            dsimp [mobiusSP]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by dsimp [L_box]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos]))
          rw [abs_of_nonpos hnp]; rw [abs_of_nonpos (hle_m.trans hnp)] at hmobSP_box
          have hc1 : c_mob ≤ s_p' / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith only [hle_m, hmobSP_box, hc1]
        rw [← sq_abs (mobiusSP s_p' T_big (-L_box))]
        nlinarith only [hFgt, hlt_m, abs_nonneg (mobiusSP s_p' T_big (-L_box)), hsp'_pos]
    linarith only [hFx_le, hFy_gt]
  have hCbwd_F_lt : ∀ y ∈ B_bwd, ∀ x ∈ Set.Icc (1 : ℝ) L_box,
      F (ψ_ch.symm y) < F (ψ_ch.symm (EuclideanSpace.single k x)) := by
    intro y hy x hx
    have hFx_ge : F q - (mobiusSQ (s_q' / 5) T_big L_box) ^ 2 ≤ F (ψ_ch.symm (EuclideanSpace.single k x)) := by
      have htgt := hsingle_tgt x (by rw [abs_le]; exact ⟨by linarith only [hx.1, hδx_pos], by dsimp [L_box] at hx; linarith only [hx.2, hδbox_pos, hδbox_le_x]⟩)
      have hgt_xq : Real.tanh (T_big / 2) < x := (tanh_ratio_identities T_big).2.1.2.trans_le hx.1
      rw [hψ_Q _ htgt (by simpa [EuclideanSpace.single_apply] using hgt_xq), hdrop0, hexp0, EuclideanSpace.single_apply, if_pos rfl]
      have hmb := hmobSQ_hi x ⟨hx.1, by dsimp [L_box] at hx; linarith only [hx.2, hδbox_pos, hδbox_le_hi]⟩
      have hcb : insertCoord k (0, mobiusSQ (s_q' / 5) T_big x) ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hmb, hsq'_lt, hrq])
      rw [D.hφq'_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp only [Nat.lt_succ_self, ↓reduceIte, insertCoord_apply_same]
      have hmono : mobiusSQ (s_q' / 5) T_big L_box ≤ mobiusSQ (s_q' / 5) T_big x := by
        dsimp [mobiusSQ]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by dsimp [L_box]; linarith only [hδbox_pos]) (by linarith only [hx.1])]; nlinarith only [hx.2]
      have hnp : mobiusSQ (s_q' / 5) T_big x ≤ 0 := by
        dsimp [mobiusSQ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.1]) (by linarith only [hx.1]))
      nlinarith only [hmono, hnp]
    have hFy_lt : F (ψ_ch.symm y) < F q - (mobiusSQ (s_q' / 5) T_big L_box) ^ 2 := by
      have hdn : ‖dropCoord k y‖ ≤ R_out := by
        have h1 : dropCoord k y = projU4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, add_zero]
        rw [h1]; rcases hy.2 with ⟨_, hle⟩ | ⟨heq, _⟩; · exact hle; · exact heq.le
      by_cases hyQ : Real.tanh (T_big / 2) < y k
      · rw [hψ_Q y (hBbwd_sub hy) hyQ]
        have hev : expScale4 k (-T_big / 2) (dropCoord k y) = Real.exp T_big • dropCoord k y := by
          dsimp [expScale4]; rw [hy.1, smul_zero, add_zero]
          have h1 : projU4 k (dropCoord k y) = dropCoord k y := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, add_zero]
          rw [h1]; congr 1; ring
        have hmb_lt : |mobiusSQ (s_q' / 5) T_big (y k)| < s_q' / 5 := by
          by_cases hge1 : 1 ≤ y k
          · exact (hmobSQ_hi (y k) ⟨hge1, by
              rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
              · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_hi]
              · linarith only [(abs_le.mp hle).2, hδbox_pos, hδbox_le_hi]⟩).trans (by linarith only [hsq'_pos])
          · push Not at hge1
            have hpos : 0 < mobiusSQ (s_q' / 5) T_big (y k) := by
              dsimp [mobiusSQ]; exact mul_pos (by positivity) (div_pos (by linarith only [hge1]) (by linarith only [hyQ, (tanh_ratio_identities T_big).2.1.1]))
            rw [abs_of_pos hpos]; dsimp [mobiusSQ]
            have hrat : (1 - y k) / (1 + y k) < Real.exp (-T_big) := by
              rw [← (tanh_ratio_identities T_big).2.2.2.2]
              have hI := (tanh_ratio_identities T_big).2.1
              rw [div_lt_div_iff₀ (by linarith only [hyQ, hI.1]) (by linarith only [hI.1])]; nlinarith only [hyQ]
            have hm := mul_lt_mul_of_pos_left hrat (show 0 < (s_q' / 5) * Real.exp T_big by positivity)
            rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
        have hcb : insertCoord k (expScale4 k (-T_big / 2) (dropCoord k y), mobiusSQ (s_q' / 5) T_big (y k)) ∈ Metric.closedBall (0 : Euc5) r_q := by
          rw [hev, Metric.mem_closedBall, dist_zero_right]
          refine (norm_insertCoord_le k _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have h1 : Real.exp T_big * ‖dropCoord k y‖ ≤ r_q / 8 :=
            (mul_le_mul_of_nonneg_left hdn (Real.exp_pos _).le).trans hRout_rq
          linarith only [h1, hmb_lt, hsq'_lt, hrq]
        rw [D.hφq'_F _ hcb, hev]
        have hmq : morseQuad (k.1 + 1) 5 (insertCoord k (Real.exp T_big • dropCoord k y, mobiusSQ (s_q' / 5) T_big (y k))) =
            -(Real.exp T_big ^ 2 * ‖dropCoord k y‖ ^ 2 + (mobiusSQ (s_q' / 5) T_big (y k)) ^ 2) := by
          have h1 : morseQuad (k.1 + 1) 5 (insertCoord k (Real.exp T_big • dropCoord k y, mobiusSQ (s_q' / 5) T_big (y k))) =
              -‖insertCoord k (Real.exp T_big • dropCoord k y, mobiusSQ (s_q' / 5) T_big (y k))‖ ^ 2 := by
            rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Real.norm_eq_abs, sq_abs]
            by_cases hi : i.1 < k.1 + 1
            · simp [hi]
            · simp only [hi, ↓reduceIte]
              have hik : i ≠ k := fun h => hi (by subst h; exact Nat.lt_succ_self _)
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
              have hgej : k.1 ≤ j.1 := by
                by_contra hlt; push Not at hlt
                have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
                omega
              have hvj := congrArg (fun v : Euc4 => v j) hy.1
              have hproj : projV4 k (dropCoord k y) j = dropCoord k y j := by rw [projV4_apply, if_neg (not_lt.mpr hgej)]
              rw [hproj] at hvj; rw [insertCoord_apply_succAbove]; simp [hvj]
          rw [h1, norm_sq_insertCoord, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        rw [hmq]
        rcases hy.2 with ⟨heq, _⟩ | ⟨heqR, _⟩
        · have hlt_m : mobiusSQ (s_q' / 5) T_big L_mod < mobiusSQ (s_q' / 5) T_big L_box := by
            dsimp [mobiusSQ]; refine mul_lt_mul_of_pos_left ?_ (by positivity)
            rw [div_lt_div_iff₀ (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos])]
            dsimp [L_mod, L_box]; nlinarith only [hδbox_pos]
          have hnp : mobiusSQ (s_q' / 5) T_big L_box < 0 := by
            dsimp [mobiusSQ]; exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by dsimp [L_box]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos]))
          rw [heq]; nlinarith only [hlt_m, hnp, sq_nonneg (Real.exp T_big * ‖dropCoord k y‖)]
        · have hdn_eq : ‖dropCoord k y‖ = R_out := by
            have h1 : dropCoord k y = projU4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, add_zero]
            rw [h1, heqR]
          have hlt_m : |mobiusSQ (s_q' / 5) T_big L_box| < Real.exp T_big * R_out / 2 := by
            have hle_m : mobiusSQ (s_q' / 5) T_big L_mod ≤ mobiusSQ (s_q' / 5) T_big L_box := by
              dsimp [mobiusSQ]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_div_iff₀ (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos])]
              dsimp [L_mod, L_box]; nlinarith only [hδbox_pos]
            have hnp : mobiusSQ (s_q' / 5) T_big L_box ≤ 0 := by
              dsimp [mobiusSQ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by dsimp [L_box]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos]))
            rw [abs_of_nonpos hnp]; rw [abs_of_nonpos (hle_m.trans hnp)] at hmobSQ_box
            have hc2 : c_mob ≤ Real.exp T_big * R_out / 2 := min_le_right _ _
            linarith only [hle_m, hmobSQ_box, hc2]
          rw [hdn_eq, ← sq_abs (mobiusSQ (s_q' / 5) T_big L_box)]
          nlinarith only [hlt_m, abs_nonneg (mobiusSQ (s_q' / 5) T_big L_box), Real.exp_pos T_big, hRout_pos, sq_nonneg (mobiusSQ (s_q' / 5) T_big (y k))]
      · push Not at hyQ
        have hI : y k ∈ Set.Icc (-(1 + δ_hi)) (Real.tanh (T_big / 2)) := ⟨by
          rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
          · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδhi_pos]
          · linarith only [(abs_le.mp hle).1, hδbox_pos, hδbox_le_hi], hyQ⟩
        have hFlt := (hRout_props (dropCoord k y) hdn).2.2 (y k) hI
        rw [insertCoord_dropCoord] at hFlt
        have hlt_m : |mobiusSQ (s_q' / 5) T_big L_box| < s_q' / 10 := by
          have hle_m : mobiusSQ (s_q' / 5) T_big L_mod ≤ mobiusSQ (s_q' / 5) T_big L_box := by
            dsimp [mobiusSQ]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos])]
            dsimp [L_mod, L_box]; nlinarith only [hδbox_pos]
          have hnp : mobiusSQ (s_q' / 5) T_big L_box ≤ 0 := by
            dsimp [mobiusSQ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by dsimp [L_box]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos]))
          rw [abs_of_nonpos hnp]; rw [abs_of_nonpos (hle_m.trans hnp)] at hmobSQ_box
          have hc1 : c_mob ≤ s_q' / 10 := (min_le_left _ _).trans (min_le_right _ _)
          linarith only [hle_m, hmobSQ_box, hc1]
        rw [← sq_abs (mobiusSQ (s_q' / 5) T_big L_box)]
        nlinarith only [hFlt, hlt_m, abs_nonneg (mobiusSQ (s_q' / 5) T_big L_box), hsq'_pos]
    linarith only [hFx_ge, hFy_lt]
  -- Now prove EVERY `z ∈ C_fwd` transits forward under `D.Φ_str` to `{b < F}` avoiding `S_core`!
  have hCfwd_tr : ∀ z ∈ C_fwd, ∃ T > 0,
      (∀ t ∈ Set.Icc (0 : ℝ) T, D.Φ_str t z ∈ W₀ ∧ D.Φ_str t z ∉ S_core) ∧ b < F (D.Φ_str T z) := by
    rintro _ ⟨y, hy, rfl⟩
    have hdn : ‖dropCoord k y‖ ≤ R_out := by
      have h1 : dropCoord k y = projV4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, zero_add]
      rw [h1]; rcases hy.2 with ⟨_, hle⟩ | ⟨heq, _⟩; · exact hle; · exact heq.le
    -- First obtain `T > 0` with `D.Φ_str ([0, T], ψ_ch.symm y) ⊆ W₀` and `b < F (D.Φ_str T (ψ_ch.symm y))`:
    obtain ⟨T, hT_pos, hT_W₀, hT_Fb⟩ : ∃ T > 0,
        (∀ t ∈ Set.Icc (0 : ℝ) T, D.Φ_str t (ψ_ch.symm y) ∈ W₀) ∧ b < F (D.Φ_str T (ψ_ch.symm y)) := by
      by_cases hyP : y k < -Real.tanh (T_big / 2)
      · rw [hψ_P y (hBfwd_sub hy) hyP]
        have hev : expScale4 k (T_big / 2) (dropCoord k y) = Real.exp T_big • dropCoord k y := by
          dsimp [expScale4]; rw [hy.1, smul_zero, zero_add]
          have h1 : projV4 k (dropCoord k y) = dropCoord k y := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, zero_add]
          rw [h1]; congr 1; ring
        have hmb_lt : |mobiusSP s_p' T_big (y k)| < s_p' := by
          by_cases hle1 : y k ≤ -1
          · exact (hmobSP_hi (y k) ⟨by
              rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
              · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_hi]
              · linarith only [(abs_le.mp hle).1, hδbox_pos, hδbox_le_hi], hle1⟩).trans (by linarith only [hsp'_pos])
          · push Not at hle1
            have hpos : 0 < mobiusSP s_p' T_big (y k) := by
              dsimp [mobiusSP]; exact mul_pos (by positivity) (div_pos (by linarith only [hle1]) (by linarith only [hyP, (tanh_ratio_identities T_big).1.2]))
            rw [abs_of_pos hpos]; dsimp [mobiusSP]
            have hrat : (1 + y k) / (1 - y k) < Real.exp (-T_big) := by
              rw [← (tanh_ratio_identities T_big).2.2.1]
              have hI := (tanh_ratio_identities T_big).1
              rw [div_lt_div_iff₀ (by linarith only [hyP, hI.2]) (by linarith only [hI.2])]; nlinarith only [hyP]
            have hm := mul_lt_mul_of_pos_left hrat (show 0 < s_p' * Real.exp T_big by positivity)
            rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
        let z_p : Euc5 := insertCoord k (Real.exp T_big • dropCoord k y, mobiusSP s_p' T_big (y k))
        rw [hev]
        have hzp_cb : z_p ∈ Metric.closedBall (0 : Euc5) (3 * r_p / 4) := by
          rw [Metric.mem_closedBall, dist_zero_right]; dsimp [z_p]
          refine (norm_insertCoord_le k _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have h1 : Real.exp T_big * ‖dropCoord k y‖ ≤ r_p / 8 := (mul_le_mul_of_nonneg_left hdn (Real.exp_pos _).le).trans hRout_rp
          linarith only [h1, hmb_lt, hsp'_lt, hrp]
        have hzp_u : projU4 k (dropCoord k z_p) = 0 := by
          dsimp [z_p]; rw [dropCoord_insertCoord, map_smul, hy.1, smul_zero]
        have hzp_ne_notγ : z_p ≠ 0 ∧ ¬ (dropCoord k z_p = 0 ∧ 0 < z_p k) := by
          rcases hy.2 with ⟨heq, _⟩ | ⟨heqR, _⟩
          · have hneg : z_p k < 0 := by
              dsimp [z_p]; rw [insertCoord_apply_same, heq]; dsimp [mobiusSP]
              exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_mod]; linarith only [hδbox_pos]))
            exact ⟨fun h0 => hneg.ne (by rw [h0]; rfl), fun ⟨_, hp⟩ => linarith only [hneg, hp]⟩
          · have hne_d : dropCoord k z_p ≠ 0 := by
              dsimp [z_p]; rw [dropCoord_insertCoord]
              intro h0
              have h1 : dropCoord k y = 0 := (smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
              rw [h1, map_zero, norm_zero] at heqR; linarith only [heqR, hRout_pos]
            exact ⟨fun h0 => hne_d (by rw [h0, map_zero]), fun ⟨hd, _⟩ => hne_d hd⟩
        exact transit_forward_Wu_p_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt
          hFpq_lt hFq_b hX_nn hX_pos hφp_ma hφq_ma hcb_p hcb_q hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X D B
          hγ₀'_str hSu_p_transit hU_uq_transit hzp_cb hzp_u hzp_ne_notγ.1 hzp_ne_notγ.2
      · push Not at hyP
        have heqR : ‖projV4 k (dropCoord k y)‖ = R_out := by
          rcases hy.2 with ⟨heq, _⟩ | ⟨hR, _⟩
          · exfalso; rw [heq] at hyP; have := (tanh_ratio_identities T_big).1.1; dsimp [L_mod] at hyP; linarith only [hyP, this, hδbox_pos]
          · exact hR
        by_cases hyQ : Real.tanh (T_big / 2) < y k
        · -- Piece Q with `u = 0, ‖v‖ = R_out`: flow forward in `D.φ_q'` to `U_uq` → `{b < F}`!
          rw [hψ_Q y (hBfwd_sub hy) hyQ]
          have hev : expScale4 k (-T_big / 2) (dropCoord k y) = Real.exp (-T_big) • dropCoord k y := by
            dsimp [expScale4]; rw [hy.1, smul_zero, zero_add]
            have h1 : projV4 k (dropCoord k y) = dropCoord k y := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, zero_add]
            rw [h1]; congr 1; ring
          rw [hev]
          let v_q : Euc4 := Real.exp (-T_big) • dropCoord k y
          let z_k : ℝ := mobiusSQ (s_q' / 5) T_big (y k)
          have hvq_V : projV4 k v_q = v_q := by
            dsimp [v_q]; rw [map_smul]; congr 1; rw [← projU4_add_projV4 k (dropCoord k y), hy.1, zero_add, projV4_projV4]
          have hvq_U : projU4 k v_q = 0 := by dsimp [v_q]; rw [map_smul, hy.1, smul_zero]
          have hvq_norm : ‖v_q‖ = Real.exp (-T_big) * R_out := by
            dsimp [v_q]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have h1 : dropCoord k y = projV4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, zero_add]
            rw [h1, heqR]
          have hvq_pos : 0 < ‖v_q‖ := by rw [hvq_norm]; positivity
          have hvq_lt : ‖v_q‖ < 3 * r_q / 4 := by
            rw [hvq_norm]
            have h1 : Real.exp (-T_big) ≤ Real.exp T_big := Real.exp_le_exp.mpr (by linarith only [hTbig_pos])
            have h2 := (mul_le_mul_of_nonneg_right h1 hRout_pos.le).trans hRout_rq
            linarith only [h2, hrq]
          have hzk_lt : |z_k| < s_q' / 5 := by
            dsimp [z_k]; by_cases hge1 : 1 ≤ y k
            · exact (hmobSQ_hi (y k) ⟨hge1, by rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩; · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_hi]; · linarith only [(abs_le.mp hle).2, hδbox_pos, hδbox_le_hi]⟩).trans (by linarith only [hsq'_pos])
            · push Not at hge1
              have hpos : 0 < mobiusSQ (s_q' / 5) T_big (y k) := by
                dsimp [mobiusSQ]; exact mul_pos (by positivity) (div_pos (by linarith only [hge1]) (by linarith only [hyQ, (tanh_ratio_identities T_big).2.1.1]))
              rw [abs_of_pos hpos]; dsimp [mobiusSQ]
              have hrat : (1 - y k) / (1 + y k) < Real.exp (-T_big) := by
                rw [← (tanh_ratio_identities T_big).2.2.2.2]
                have hI := (tanh_ratio_identities T_big).2.1
                rw [div_lt_div_iff₀ (by linarith only [hyQ, hI.1]) (by linarith only [hI.1])]; nlinarith only [hyQ]
              have hm := mul_lt_mul_of_pos_left hrat (show 0 < (s_q' / 5) * Real.exp T_big by positivity)
              rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
          let t_v : ℝ := (1 / 2 : ℝ) * Real.log ((3 * r_q / 4) / ‖v_q‖)
          have htv_pos : 0 < t_v := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hvq_pos).mpr hvq_lt))
          have hexp_tv : Real.exp (2 * t_v) = (3 * r_q / 4) / ‖v_q‖ := by
            rw [show 2 * t_v = Real.log ((3 * r_q / 4) / ‖v_q‖) by dsimp [t_v]; ring, Real.exp_log (div_pos (by positivity) hvq_pos)]
          let g_q : ℝ → Euc5 := fun t => insertCoord k (Real.exp (2 * t) • v_q, Real.exp (-2 * t) * z_k)
          have hgq_eq : ∀ t, g_q t = WithLp.toLp 2 fun i : Fin 5 =>
              if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (v_q, z_k) i else Real.exp (2 * t) * insertCoord k (v_q, z_k) i := fun t => by
            ext i; by_cases hik : i = k
            · subst hik; simp [g_q, insertCoord_apply_same, Nat.lt_succ_self]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
              dsimp [g_q]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
              by_cases hlt : j.1 < k.1
              · have hj1 : (k.succAbove j).1 < k.1 + 1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; change j.1 < k.1 + 1; omega
                have hv0 : v_q j = 0 := by
                  have := congrArg (fun u : Euc4 => u j) hvq_U
                  have hp : projU4 k v_q j = v_q j := by dsimp [projU4]; exact if_pos hlt
                  rwa [hp] at this
                simp [hj1, hv0]
              · have hj1 : ¬ (k.succAbove j).1 < k.1 + 1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1 + 1); omega
                simp [hj1]
          have hgq_cb : ∀ t ∈ Set.Icc (0 : ℝ) t_v, g_q t ∈ Metric.closedBall (0 : Euc5) (7 * r_q / 8) := fun t ht => by
            rw [Metric.mem_closedBall, dist_zero_right]; dsimp [g_q]
            refine (norm_insertCoord_le k _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, abs_mul, abs_of_pos (Real.exp_pos _)]
            have he1 : Real.exp (2 * t) ≤ (3 * r_q / 4) / ‖v_q‖ := (Real.exp_le_exp.mpr (by linarith only [ht.2])).trans hexp_tv.le
            have h1 : Real.exp (2 * t) * ‖v_q‖ ≤ 3 * r_q / 4 := (mul_le_mul_of_nonneg_right he1 hvq_pos.le).trans (div_mul_cancel₀ _ hvq_pos.ne').le
            have h2 : Real.exp (-2 * t) * |z_k| ≤ s_q' / 5 := (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [ht.1])) (abs_nonneg _)).trans (by linarith only [hzk_lt])
            linarith only [h1, h2, hsq'_lt, hrq]
          have hφq'_W₀ : D.φ_q'.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀ := by rw [D.hφq'_img_cb r_q hrq]; exact hφq_W₀
          have hΦ0_gq := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
            hrq D.hφq'_ma D.hcb_q' hφq'_W₀ D.hφq'_X le_rfl htv_pos.le
            (fun s hs => by rw [← hgq_eq s]; exact Metric.closedBall_subset_closedBall (by linarith only [hrq]) (hgq_cb s hs))
          have hK_zk : ∀ w ∈ D.K_str, ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2), w = D.φ_q'.symm yK ∧ s_q' < yK k := by
            intro w hw; rw [D.hKstr_eq] at hw
            have hband : ∀ {R a' b' : ℝ}, 0 < R → R ≤ D.R_cap → -(1 / 4 : ℝ) < a' → b' < 0 →
                w ∈ D.φ_q'.symm '' (γqMap k s_q' '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a' b'))) →
                ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2), w = D.φ_q'.symm yK ∧ s_q' < yK k := by
              rintro R a' b' hR hRle ha' hb' ⟨yK, ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩, rfl⟩
              refine ⟨_, (D.hγq_tgt_of_band hR hRle ha' hb'.le _ ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩).1, rfl, ?_⟩
              rw [γqMap_joinLastEuc, insertCoord_apply_same]
              nlinarith only [Real.one_lt_exp_iff.mpr (show 0 < -2 * τK by linarith only [hτK.2, hb']), hsq'_pos]
            rcases hw with ((m1 | m2) | m3) | m4
            · rw [D.hK₁_eq'] at m1; exact hband D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) m1
            · rw [D.hK₂_eq] at m2; exact hband D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) m2
            · rw [D.hK₃_eq] at m3; exact hband D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) m3
            · rw [D.hK₄_eq] at m4; exact hband (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) m4
          have hΦstr_gq : ∀ t ∈ Set.Icc (0 : ℝ) t_v, D.Φ_str t (D.φ_q'.symm (insertCoord k (v_q, z_k))) = D.φ_q'.symm (g_q t) := fun t ht => by
            have heq := flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
              D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
              htv_pos.le le_rfl htv_pos.le (hΦ₀0 _) fun s hs => by
              refine ⟨(hΦ0_gq s ⟨hs.1.le, hs.2.le⟩).2, fun hk => ?_⟩
              rw [(hΦ0_gq s ⟨hs.1.le, hs.2.le⟩).1, ← hgq_eq s] at hk
              obtain ⟨yK, hyK_ball, hzEq, hyK_gt⟩ := hK_zk _ hk
              have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' (Metric.closedBall_subset_closedBall (by linarith only [hrq]) (hgq_cb s ⟨hs.1.le, hs.2.le⟩)))
                (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
              have hkEq : Real.exp (-2 * s) * z_k = yK k := by
                have := congrArg (fun u : Euc5 => u k) hy_eq; rwa [insertCoord_apply_same] at this
              have hle_zk : Real.exp (-2 * s) * z_k ≤ s_q' / 5 := by
                calc Real.exp (-2 * s) * z_k ≤ Real.exp (-2 * s) * |z_k| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
                  _ ≤ 1 * (s_q' / 5) := mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [hs.1])) hzk_lt.le (abs_nonneg _) zero_le_one
                  _ = s_q' / 5 := one_mul _
              linarith only [hkEq, hyK_gt, hle_zk, hsq'_pos]
            rw [heq t ht, (hΦ0_gq t ht).1, ← hgq_eq t]
          have hgv_V : ‖projV4 k (dropCoord k (g_q t_v))‖ = 3 * r_q / 4 := by
            dsimp [g_q]; rw [dropCoord_insertCoord, map_smul, hvq_V, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_tv, div_mul_cancel₀ _ hvq_pos.ne']
          have hgv_U : ‖projU4 k (dropCoord k (g_q t_v))‖ ≤ D.R_cap := by
            dsimp [g_q]; rw [dropCoord_insertCoord, map_smul, hvq_U, smul_zero, norm_zero]; exact D.hRcap_pos.le
          have hgv_k : |g_q t_v k| ≤ s_q' := by
            dsimp [g_q]; rw [insertCoord_apply_same, abs_mul, abs_of_pos (Real.exp_pos _)]
            have h1 := mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [htv_pos])) hzk_lt.le (abs_nonneg _) zero_le_one
            linarith only [h1, hsq'_pos]
          obtain ⟨T_u, hTu_pos, hTu_W₀, hTu_Fb⟩ := hU_uq_transit (g_q t_v) (hgq_cb t_v ⟨htv_pos.le, le_rfl⟩) hgv_V hgv_U hgv_k
          have hFg_gt_K : ∀ w ∈ D.K_str, F w < F (D.φ_q'.symm (g_q t_v)) := fun w hw => by
            have hK_hi := B.hX₄_F_bounds.2.2 w hw
            rw [D.hφq'_F _ (Metric.closedBall_subset_closedBall (by linarith only [hrq]) (hgq_cb t_v ⟨htv_pos.le, le_rfl⟩))]
            have hmq : (3 * r_q / 4) ^ 2 - s_q' ^ 2 ≤ morseQuad (k.1 + 1) 5 (g_q t_v) := by
              have hsum : morseQuad (k.1 + 1) 5 (g_q t_v) = (3 * r_q / 4) ^ 2 - (g_q t_v k) ^ 2 := by
                have h1 : ‖Real.exp (2 * t_v) • v_q‖ = 3 * r_q / 4 := by
                  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_tv, div_mul_cancel₀ _ hvq_pos.ne']
                have hu0 : ∀ i : Fin 5, i.1 < k.1 → g_q t_v i = 0 := fun i hi => by
                  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt hi)
                  have hltj : j.1 < k.1 := by
                    by_contra hge; push Not at hge
                    have : (k.succAbove j).1 = j.1 + 1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact hge)]; rfl
                    omega
                  have := congrArg (fun u : Euc4 => u j) hvq_U
                  have hp : projU4 k v_q j = v_q j := by dsimp [projU4]; exact if_pos hltj
                  rw [hp] at this; dsimp [g_q]; rw [insertCoord_apply_succAbove]; simp [this]
                rw [morseQuad_eq_sum_ite]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
                simp only [Nat.lt_succ_self, ↓reduceIte]
                have hrest : ∑ i ∈ Finset.univ.erase k, (if i.1 < k.1 + 1 then -(g_q t_v i) ^ 2 else (g_q t_v i) ^ 2) =
                    ‖Real.exp (2 * t_v) • v_q‖ ^ 2 := by
                  have hnsq : ‖g_q t_v‖ ^ 2 = ‖Real.exp (2 * t_v) • v_q‖ ^ 2 + (g_q t_v k) ^ 2 := by
                    dsimp [g_q]; rw [norm_sq_insertCoord, insertCoord_apply_same]
                  rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hnsq
                  have hEr : ∑ i ∈ Finset.univ.erase k, (if i.1 < k.1 + 1 then -(g_q t_v i) ^ 2 else (g_q t_v i) ^ 2) =
                      ∑ i ∈ Finset.univ.erase k, ‖g_q t_v i‖ ^ 2 := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    rw [Real.norm_eq_abs, sq_abs]
                    have hne : i ≠ k := (Finset.mem_erase.mp hi).1
                    by_cases hilt : i.1 < k.1 + 1
                    · have hi' : i.1 < k.1 := by have := Fin.val_ne_of_ne hne; omega
                      simp [hilt, hu0 i hi']
                    · simp [hilt]
                  rw [hEr]; rw [Real.norm_eq_abs, sq_abs] at hnsq; linarith only [hnsq]
                rw [hrest, h1]; ring
              have hksq : (g_q t_v k) ^ 2 ≤ s_q' ^ 2 := by rw [← sq_abs (g_q t_v k)]; exact pow_le_pow_left₀ (abs_nonneg _) hgv_k 2
              linarith only [hsum, hksq]
            nlinarith only [hK_hi, hmq, D.hRcap_rq, hsq'_lt, hrq, D.hRcap_pos, hsq'_pos]
          have hΦstr_Tu : ∀ t ∈ Set.Icc (0 : ℝ) T_u, D.Φ_str t (D.φ_q'.symm (g_q t_v)) = Φ₀ t (D.φ_q'.symm (g_q t_v)) :=
            flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
              D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
              hTu_pos.le le_rfl hTu_pos.le (hΦ₀0 _) fun s hs => ⟨hTu_W₀ s ⟨hs.1.le, hs.2.le⟩, fun hk => by
                have hle := flow_mono_F_5d hF hXcut₀_eq hX_nn hΦ₀_curve hs.1.le (fun u hu => hTu_W₀ u ⟨hu.1, hu.2.trans hs.2.le⟩)
                rw [hΦ₀0] at hle; linarith only [hle, hFg_gt_K _ hk]⟩
          refine ⟨t_v + T_u, add_pos htv_pos hTu_pos, fun t ht => ?_, ?_⟩
          · by_cases c : t ≤ t_v
            · rw [hΦstr_gq t ⟨ht.1, c⟩]; exact hφq'_W₀ ⟨_, Metric.closedBall_subset_closedBall (by linarith only [hrq]) (hgq_cb t ⟨ht.1, c⟩), rfl⟩
            · rw [show t = (t - t_v) + t_v by ring, ← D.hΦs_add, hΦstr_gq t_v ⟨htv_pos.le, le_rfl⟩, hΦstr_Tu _ ⟨by linarith only [c], by linarith only [ht.2]⟩]
              exact hTu_W₀ _ ⟨by linarith only [c], by linarith only [ht.2]⟩
          · rw [add_comm, ← D.hΦs_add, hΦstr_gq t_v ⟨htv_pos.le, le_rfl⟩, hΦstr_Tu T_u ⟨hTu_pos.le, le_rfl⟩]; exact hTu_Fb
        · -- Middle `[-tanh(T_big/2), tanh(T_big/2)]` with `u = 0, ‖v‖ = R_out`: flow backward inside `ψ_ch` into Piece P → `transit_forward_Wu_p_5d`!
          push Not at hyQ
          have hyIoo : y k ∈ Set.Ioo (-1 : ℝ) 1 := ⟨(tanh_ratio_identities T_big).1.1.trans_le hyP, hyQ.trans_lt (tanh_ratio_identities T_big).2.1.2⟩
          let t_bk : ℝ := max 1 ((1 / 2 : ℝ) * Real.log (((1 + y k) / (1 - y k)) * Real.exp (T_big + 1)))
          have htbk_pos : 0 < t_bk := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hw_bd : ∀ s ∈ Set.Icc (-t_bk) (0 : ℝ), ‖expScale4 k s (dropCoord k y)‖ ≤ R_out := fun s hs => by
            dsimp [expScale4]; rw [hy.1, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, heqR]
            exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [hs.2])) hRout_pos.le).trans (by rw [one_mul])
          have hmid := hflow_ψ_mid (dropCoord k y) (y k) (-t_bk) 0 (by linarith only [htbk_pos]) le_rfl hw_bd
          rw [insertCoord_dropCoord] at hmid
          let y_bk : Euc5 := insertCoord k (expScale4 k (-t_bk) (dropCoord k y), rk (y k) (-t_bk))
          have hybk_lt : y_bk k < -Real.tanh (T_big / 2) := by
            dsimp [y_bk]; rw [insertCoord_apply_same]
            have hrat_pos : 0 < ((1 + y k) / (1 - y k)) * Real.exp (T_big + 1) :=
              mul_pos (div_pos (by linarith only [hyIoo.1]) (by linarith only [hyIoo.2])) (Real.exp_pos _)
            have he_ge : ((1 + y k) / (1 - y k)) * Real.exp (T_big + 1) ≤ Real.exp (2 * t_bk) :=
              (Real.exp_log hrat_pos).symm.trans_le (Real.exp_le_exp.mpr (by have : (1 / 2 : ℝ) * Real.log _ ≤ t_bk := le_max_right _ _; linarith only [this]))
            have hprod : Real.exp (2 * (-t_bk)) * Real.exp (2 * t_bk) = 1 := by rw [← Real.exp_add]; simp
            have hmul : (1 + y k) * Real.exp (2 * (-t_bk)) ≤ (1 - y k) * Real.exp (-(T_big + 1)) := by
              have h1 := mul_le_mul_of_nonneg_left he_ge (show 0 ≤ (1 - y k) * Real.exp (2 * (-t_bk)) * Real.exp (-(T_big + 1)) by positivity)
              have h2 : (1 - y k) * Real.exp (2 * (-t_bk)) * Real.exp (-(T_big + 1)) * (((1 + y k) / (1 - y k)) * Real.exp (T_big + 1)) =
                  (1 + y k) * Real.exp (2 * (-t_bk)) := by
                have hexp1 : Real.exp (-(T_big + 1)) * Real.exp (T_big + 1) = 1 := by rw [← Real.exp_add]; simp
                field_simp [(show 1 - y k ≠ 0 by linarith only [hyIoo.2])]; linear_combination (1 + y k) * Real.exp (2 * (-t_bk)) * hexp1
              have h3 : (1 - y k) * Real.exp (2 * (-t_bk)) * Real.exp (-(T_big + 1)) * Real.exp (2 * t_bk) = (1 - y k) * Real.exp (-(T_big + 1)) := by
                linear_combination (1 - y k) * Real.exp (-(T_big + 1)) * hprod
              linarith only [h1, h2, h3]
            have hden : 0 < (1 + y k) * Real.exp (2 * (-t_bk)) + (1 - y k) := by nlinarith only [hyIoo.1, hyIoo.2, Real.exp_pos (2 * (-t_bk))]
            have hth := (tanh_ratio_identities T_big).2.2.1
            have hI := (tanh_ratio_identities T_big).1
            dsimp [rk]; rw [div_lt_iff₀ hden]
            have h1 : Real.exp (-(T_big + 1)) < (1 + -Real.tanh (T_big / 2)) / (1 - -Real.tanh (T_big / 2)) :=
              (Real.exp_lt_exp.mpr (by linarith)).trans_eq hth.symm
            have h2 := (lt_div_iff₀ (show 0 < 1 - -Real.tanh (T_big / 2) by linarith only [hI.2])).mp h1
            nlinarith only [h2, hmul, hyIoo.2, hI.2]
          have hybk_Ioo := (hmid (-t_bk) ⟨le_rfl, by linarith only [htbk_pos]⟩).2.2
          have hybk_tgt : y_bk ∈ ψ_ch.target := by
            rw [hψ_tgt]; dsimp [y_bk]; rw [dropCoord_insertCoord, insertCoord_apply_same]
            exact ⟨(hw_bd (-t_bk) ⟨le_rfl, by linarith only [htbk_pos]⟩).trans_lt (by linarith only [hRout_lt_Rch, hRout_pos]),
              by rw [abs_lt]; exact ⟨by linarith only [hybk_Ioo.1, hδx_pos], by linarith only [hybk_Ioo.2, hδx_pos]⟩⟩
          have hybk_P : ψ_ch.symm y_bk = φ_p.symm (insertCoord k (Real.exp (T_big - 2 * t_bk) • dropCoord k y, mobiusSP s_p' T_big (y_bk k))) := by
            rw [hψ_P y_bk hybk_tgt hybk_lt]; congr 2; dsimp [y_bk]; rw [dropCoord_insertCoord, expScale4_add]
            dsimp [expScale4]; rw [hy.1, smul_zero, zero_add]
            have h1 : projV4 k (dropCoord k y) = dropCoord k y := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, zero_add]
            rw [h1]; congr 1; ring
          let z_p : Euc5 := insertCoord k (Real.exp (T_big - 2 * t_bk) • dropCoord k y, mobiusSP s_p' T_big (y_bk k))
          have hmb_lt : |mobiusSP s_p' T_big (y_bk k)| < s_p' := by
            have hyk_gt : -1 < y_bk k := by dsimp [y_bk]; rw [insertCoord_apply_same]; exact hybk_Ioo.1
            have hpos : 0 < mobiusSP s_p' T_big (y_bk k) := by
              dsimp [mobiusSP]; exact mul_pos (by positivity) (div_pos (by linarith only [hyk_gt]) (by linarith only [hybk_lt, (tanh_ratio_identities T_big).1.2]))
            rw [abs_of_pos hpos]; dsimp [mobiusSP]
            have hrat : (1 + y_bk k) / (1 - y_bk k) < Real.exp (-T_big) := by
              rw [← (tanh_ratio_identities T_big).2.2.1]
              have hI := (tanh_ratio_identities T_big).1
              rw [div_lt_div_iff₀ (by linarith only [hybk_lt, hI.2]) (by linarith only [hI.2])]; nlinarith only [hybk_lt]
            have hm := mul_lt_mul_of_pos_left hrat (show 0 < s_p' * Real.exp T_big by positivity)
            rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
          have hzp_cb : z_p ∈ Metric.closedBall (0 : Euc5) (3 * r_p / 4) := by
            rw [Metric.mem_closedBall, dist_zero_right]; dsimp [z_p]
            refine (norm_insertCoord_le k _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have he1 : Real.exp (T_big - 2 * t_bk) ≤ Real.exp T_big := Real.exp_le_exp.mpr (by linarith only [htbk_pos])
            have h1 : Real.exp (T_big - 2 * t_bk) * ‖dropCoord k y‖ ≤ r_p / 8 :=
              (mul_le_mul he1 hdn (norm_nonneg _) (Real.exp_pos _).le).trans hRout_rp
            linarith only [h1, hmb_lt, hsp'_lt, hrp]
          have hzp_u : projU4 k (dropCoord k z_p) = 0 := by dsimp [z_p]; rw [dropCoord_insertCoord, map_smul, hy.1, smul_zero]
          have hzp_ne_d : dropCoord k z_p ≠ 0 := by
            dsimp [z_p]; rw [dropCoord_insertCoord]; intro h0
            have h1 := (smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
            rw [h1, map_zero, norm_zero] at heqR; linarith only [heqR, hRout_pos]
          obtain ⟨T_f, hTf_pos, hTf_W₀, hTf_Fb⟩ :=
            transit_forward_Wu_p_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt
              hFpq_lt hFq_b hX_nn hX_pos hφp_ma hφq_ma hcb_p hcb_q hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X D B
              hγ₀'_str hSu_p_transit hU_uq_transit hzp_cb hzp_u (fun h0 => hzp_ne_d (by rw [h0, map_zero])) (fun ⟨hd, _⟩ => hzp_ne_d hd)
          have hStep_bk : D.Φ_str (-t_bk) (ψ_ch.symm y) = φ_p.symm z_p := by
            rw [(hmid (-t_bk) ⟨le_rfl, by linarith only [htbk_pos]⟩).1]; exact hybk_P
          have hFy_lt_b : F (ψ_ch.symm y) < b := by
            have hI : y k ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi) := ⟨by linarith only [hyIoo.1, hδhi_pos], by linarith only [hyIoo.2, hδhi_pos]⟩
            have h2 := ((hRout_props (dropCoord k y) hdn).1 (y k) hI).2
            rw [insertCoord_dropCoord] at h2; linarith only [h2, hη_pos]
          have htbk_lt_Tf : t_bk < T_f := by
            by_contra hge; push Not at hge
            have hle2 := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve (t₁ := T_f - t_bk) (t₂ := 0) (by linarith only [hge])
              (fun s hs => (hmid s ⟨by linarith only [hs.1, hTf_pos], hs.2⟩).2.1)
            rw [D.hΦs0, show T_f - t_bk = T_f + (-t_bk) by ring, ← D.hΦs_add, hStep_bk] at hle2
            linarith only [hle2, hTf_Fb, hFy_lt_b]
          refine ⟨T_f - t_bk, by linarith only [htbk_lt_Tf], fun t ht => ?_, ?_⟩
          · rw [show t = (t + t_bk) + (-t_bk) by ring, ← D.hΦs_add, hStep_bk]
            exact hTf_W₀ (t + t_bk) ⟨by linarith only [ht.1, htbk_pos], by linarith only [ht.2]⟩
          · rw [show T_f - t_bk = T_f + (-t_bk) by ring, ← D.hΦs_add, hStep_bk]; exact hTf_Fb
    -- Now verify `D.Φ_str t (ψ_ch.symm y) ∉ S_core` for ALL `t ∈ [0, T]`!
    refine ⟨T, hT_pos, fun t ht => ⟨hT_W₀ t ht, ?_⟩, hT_Fb⟩
    rintro ⟨y_s, ⟨hd0, hk_s⟩, hEq⟩
    have hy_s_eq : y_s = EuclideanSpace.single k (y_s k) := by
      ext i; by_cases hik : i = k
      · subst hik; simp [EuclideanSpace.single_apply]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        have := congrArg (fun v : Euc4 => v j) hd0
        simpa [dropCoord, EuclideanSpace.single_apply, k.succAbove_ne j] using this
    rw [hy_s_eq] at hEq
    by_cases h1 : y_s k ≤ -1
    · have hFlt := hCfwd_F_gt y hy (y_s k) ⟨(abs_le.mp hk_s).1, h1⟩
      have hmono := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve ht.1 (fun s hs => hT_W₀ s ⟨hs.1, hs.2.trans ht.2⟩)
      rw [D.hΦs0, ← hEq] at hmono; linarith only [hFlt, hmono]
    · push Not at h1
      have hleFq := hspine_le_Fq (y_s k) ⟨h1, by dsimp [L_box] at hk_s; linarith only [(abs_le.mp hk_s).2, hδbox_pos, hδbox_le_hi]⟩ (T - t) (by linarith only [ht.2])
      rw [hEq, D.hΦs_add, sub_add_cancel] at hleFq; linarith only [hleFq, hT_Fb, hFq_b, hrq]
  -- Exact mirror: EVERY `z ∈ C_bwd` transits backward under `D.Φ_str` to `{F < a}` avoiding `S_core`!
  have hCbwd_tr : ∀ z ∈ C_bwd, ∃ T > 0,
      (∀ t ∈ Set.Icc (-T) (0 : ℝ), D.Φ_str t z ∈ W₀ ∧ D.Φ_str t z ∉ S_core) ∧ F (D.Φ_str (-T) z) < a := by
    rintro _ ⟨y, hy, rfl⟩
    have hdn : ‖dropCoord k y‖ ≤ R_out := by
      have h1 : dropCoord k y = projU4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, add_zero]
      rw [h1]; rcases hy.2 with ⟨_, hle⟩ | ⟨heq, _⟩; · exact hle; · exact heq.le
    obtain ⟨T, hT_pos, hT_W₀, hT_Fa⟩ : ∃ T > 0,
        (∀ t ∈ Set.Icc (-T) (0 : ℝ), D.Φ_str t (ψ_ch.symm y) ∈ W₀) ∧ F (D.Φ_str (-T) (ψ_ch.symm y)) < a := by
      by_cases hyQ : Real.tanh (T_big / 2) < y k
      · rw [hψ_Q y (hBbwd_sub hy) hyQ]
        have hev : expScale4 k (-T_big / 2) (dropCoord k y) = Real.exp T_big • dropCoord k y := by
          dsimp [expScale4]; rw [hy.1, smul_zero, add_zero]
          have h1 : projU4 k (dropCoord k y) = dropCoord k y := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, add_zero]
          rw [h1]; congr 1; ring
        have hmb_lt : |mobiusSQ (s_q' / 5) T_big (y k)| < s_q' / 5 := by
          by_cases hge1 : 1 ≤ y k
          · exact (hmobSQ_hi (y k) ⟨hge1, by rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩; · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_hi]; · linarith only [(abs_le.mp hle).2, hδbox_pos, hδbox_le_hi]⟩).trans (by linarith only [hsq'_pos])
          · push Not at hge1
            have hpos : 0 < mobiusSQ (s_q' / 5) T_big (y k) := by
              dsimp [mobiusSQ]; exact mul_pos (by positivity) (div_pos (by linarith only [hge1]) (by linarith only [hyQ, (tanh_ratio_identities T_big).2.1.1]))
            rw [abs_of_pos hpos]; dsimp [mobiusSQ]
            have hrat : (1 - y k) / (1 + y k) < Real.exp (-T_big) := by
              rw [← (tanh_ratio_identities T_big).2.2.2.2]
              have hI := (tanh_ratio_identities T_big).2.1
              rw [div_lt_div_iff₀ (by linarith only [hyQ, hI.1]) (by linarith only [hI.1])]; nlinarith only [hyQ]
            have hm := mul_lt_mul_of_pos_left hrat (show 0 < (s_q' / 5) * Real.exp T_big by positivity)
            rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
        let z_q : Euc5 := insertCoord k (Real.exp T_big • dropCoord k y, mobiusSQ (s_q' / 5) T_big (y k))
        rw [hev]
        have hzq_cb : z_q ∈ Metric.closedBall (0 : Euc5) (3 * r_q / 4) := by
          rw [Metric.mem_closedBall, dist_zero_right]; dsimp [z_q]
          refine (norm_insertCoord_le k _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have h1 : Real.exp T_big * ‖dropCoord k y‖ ≤ r_q / 8 := (mul_le_mul_of_nonneg_left hdn (Real.exp_pos _).le).trans hRout_rq
          linarith only [h1, hmb_lt, hsq'_lt, hrq]
        have hzq_v : projV4 k (dropCoord k z_q) = 0 := by dsimp [z_q]; rw [dropCoord_insertCoord, map_smul, hy.1, smul_zero]
        have hzq_ne_notγ : z_q ≠ 0 ∧ ¬ (dropCoord k z_q = 0 ∧ 0 < z_q k) := by
          rcases hy.2 with ⟨heq, _⟩ | ⟨heqR, _⟩
          · have hneg : z_q k < 0 := by
              dsimp [z_q]; rw [insertCoord_apply_same, heq]; dsimp [mobiusSQ]
              exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_mod]; linarith only [hδbox_pos]))
            exact ⟨fun h0 => hneg.ne (by rw [h0]; rfl), fun ⟨_, hp⟩ => linarith only [hneg, hp]⟩
          · have hne_d : dropCoord k z_q ≠ 0 := by
              dsimp [z_q]; rw [dropCoord_insertCoord]; intro h0
              have h1 : dropCoord k y = 0 := (smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
              rw [h1, map_zero, norm_zero] at heqR; linarith only [heqR, hRout_pos]
            exact ⟨fun h0 => hne_d (by rw [h0, map_zero]), fun ⟨hd, _⟩ => hne_d hd⟩
        exact transit_backward_Ws_q_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt
          hFpq_lt hX_nn hφp_ma hφq_ma hcb_p hcb_q hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X D B
          hSs_q_transit hU_sp_transit hzq_cb hzq_v hzq_ne_notγ.1 hzq_ne_notγ.2 (by dsimp [z_q]; rw [insertCoord_apply_same]; exact (le_abs_self _).trans hmb_lt.le)
      · push Not at hyQ
        have heqR : ‖projU4 k (dropCoord k y)‖ = R_out := by
          rcases hy.2 with ⟨heq, _⟩ | ⟨hR, _⟩
          · exfalso; rw [heq] at hyQ; have := (tanh_ratio_identities T_big).2.1.2; dsimp [L_mod] at hyQ; linarith only [hyQ, this, hδbox_pos]
          · exact hR
        by_cases hyP : y k < -Real.tanh (T_big / 2)
        · -- Piece P with `v = 0, ‖u‖ = R_out`: flow backward in `φ_p` to `U_sp` → `{F < a}`!
          rw [hψ_P y (hBbwd_sub hy) hyP]
          have hev : expScale4 k (T_big / 2) (dropCoord k y) = Real.exp (-T_big) • dropCoord k y := by
            dsimp [expScale4]; rw [hy.1, smul_zero, add_zero]
            have h1 : projU4 k (dropCoord k y) = dropCoord k y := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, add_zero]
            rw [h1]; congr 1; ring
          rw [hev]
          let u_p : Euc4 := Real.exp (-T_big) • dropCoord k y
          let z_k : ℝ := mobiusSP s_p' T_big (y k)
          have hup_U : projU4 k u_p = u_p := by
            dsimp [u_p]; rw [map_smul]; congr 1; rw [← projU4_add_projV4 k (dropCoord k y), hy.1, add_zero, projU4_projU4]
          have hup_V : projV4 k u_p = 0 := by dsimp [u_p]; rw [map_smul, hy.1, smul_zero]
          have hup_norm : ‖u_p‖ = Real.exp (-T_big) * R_out := by
            dsimp [u_p]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have h1 : dropCoord k y = projU4 k (dropCoord k y) := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, add_zero]
            rw [h1, heqR]
          have hup_pos : 0 < ‖u_p‖ := by rw [hup_norm]; positivity
          have hup_lt : ‖u_p‖ < 3 * r_p / 4 := by
            rw [hup_norm]
            have h1 : Real.exp (-T_big) ≤ Real.exp T_big := Real.exp_le_exp.mpr (by linarith only [hTbig_pos])
            have h2 := (mul_le_mul_of_nonneg_right h1 hRout_pos.le).trans hRout_rp
            linarith only [h2, hrp]
          have hzk_lt : |z_k| < s_p' := by
            dsimp [z_k]; by_cases hle1 : y k ≤ -1
            · exact (hmobSP_hi (y k) ⟨by rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩; · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_hi]; · linarith only [(abs_le.mp hle).1, hδbox_pos, hδbox_le_hi], hle1⟩).trans (by linarith only [hsp'_pos])
            · push Not at hle1
              have hpos : 0 < mobiusSP s_p' T_big (y k) := by
                dsimp [mobiusSP]; exact mul_pos (by positivity) (div_pos (by linarith only [hle1]) (by linarith only [hyP, (tanh_ratio_identities T_big).1.2]))
              rw [abs_of_pos hpos]; dsimp [mobiusSP]
              have hrat : (1 + y k) / (1 - y k) < Real.exp (-T_big) := by
                rw [← (tanh_ratio_identities T_big).2.2.1]
                have hI := (tanh_ratio_identities T_big).1
                rw [div_lt_div_iff₀ (by linarith only [hyP, hI.2]) (by linarith only [hI.2])]; nlinarith only [hyP]
              have hm := mul_lt_mul_of_pos_left hrat (show 0 < s_p' * Real.exp T_big by positivity)
              rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
          let t_u : ℝ := (1 / 2 : ℝ) * Real.log ((3 * r_p / 4) / ‖u_p‖)
          have htu_pos : 0 < t_u := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hup_pos).mpr hup_lt))
          have hexp_tu : Real.exp (2 * t_u) = (3 * r_p / 4) / ‖u_p‖ := by
            rw [show 2 * t_u = Real.log ((3 * r_p / 4) / ‖u_p‖) by dsimp [t_u]; ring, Real.exp_log (div_pos (by positivity) hup_pos)]
          let g_p : ℝ → Euc5 := fun t => insertCoord k (Real.exp (-2 * t) • u_p, Real.exp (2 * t) * z_k)
          have hgp_eq : ∀ t, g_p t = WithLp.toLp 2 fun i : Fin 5 =>
              if i.1 < k.1 then Real.exp (-2 * t) * insertCoord k (u_p, z_k) i else Real.exp (2 * t) * insertCoord k (u_p, z_k) i := fun t => by
            ext i; by_cases hik : i = k
            · subst hik; simp [g_p, insertCoord_apply_same, lt_irrefl]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
              dsimp [g_p]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
              by_cases hlt : j.1 < k.1
              · have hj1 : (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; exact hlt
                simp [hj1]
              · have hj1 : ¬ (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1); omega
                have hu0 : u_p j = 0 := by
                  have := congrArg (fun v : Euc4 => v j) hup_V
                  have hp : projV4 k u_p j = u_p j := by dsimp [projV4]; exact if_pos (not_lt.mp hlt)
                  rwa [hp] at this
                simp [hj1, hu0]
          have hgp_cb : ∀ t ∈ Set.Icc (-t_u) (0 : ℝ), g_p t ∈ Metric.closedBall (0 : Euc5) (7 * r_p / 8) := fun t ht => by
            rw [Metric.mem_closedBall, dist_zero_right]; dsimp [g_p]
            refine (norm_insertCoord_le k _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, abs_mul, abs_of_pos (Real.exp_pos _)]
            have he1 : Real.exp (-2 * t) ≤ (3 * r_p / 4) / ‖u_p‖ := (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans hexp_tu.le
            have h1 : Real.exp (-2 * t) * ‖u_p‖ ≤ 3 * r_p / 4 := (mul_le_mul_of_nonneg_right he1 hup_pos.le).trans (div_mul_cancel₀ _ hup_pos.ne').le
            have h2 : Real.exp (2 * t) * |z_k| ≤ s_p' := (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [ht.2])) (abs_nonneg _)).trans (by linarith only [hzk_lt])
            linarith only [h1, h2, hsp'_lt, hrp]
          have hφp_Xstr : ∀ z ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p D.X_str.toFun z = morseGrad2 k.1 z := fun z hz => by
            have hnotK : φ_p.symm z ∉ D.K_str := fun hk =>
              Set.disjoint_left.mp hφpq_disj ⟨z, hz, rfl⟩
                (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) (D.hKstr_ball hk))
            have hEq : chartVec φ_p D.X_str.toFun z = chartVec φ_p X.toFun z := by dsimp only [chartVec]; rw [D.hXstr_out _ hnotK]
            rw [hEq, hφp_X z hz]
          have hΦstr_gp := flow_morseGrad2_chart_5d D.hXstrcut_eq D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
            hrp hφp_ma hcb_p hφp_W₀ hφp_Xstr (by linarith only [htu_pos]) le_rfl
            (fun s hs => by rw [← hgp_eq s]; exact Metric.closedBall_subset_closedBall (by linarith only [hrp]) (hgp_cb s hs))
          have hgpu_U : ‖projU4 k (dropCoord k (g_p (-t_u)))‖ = 3 * r_p / 4 := by
            dsimp [g_p]; rw [dropCoord_insertCoord, map_smul, hup_U, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
              show -2 * (-t_u) = 2 * t_u by ring, hexp_tu, div_mul_cancel₀ _ hup_pos.ne']
          have hgpu_V : ‖projV4 k (dropCoord k (g_p (-t_u)))‖ ≤ s_p' := by
            dsimp [g_p]; rw [dropCoord_insertCoord, map_smul, hup_V, smul_zero, norm_zero]; exact hsp'_pos.le
          have hgpu_k : |g_p (-t_u) k| ≤ s_p' := by
            dsimp [g_p]; rw [insertCoord_apply_same, abs_mul, abs_of_pos (Real.exp_pos _)]
            have h1 := mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [htu_pos])) hzk_lt.le (abs_nonneg _) zero_le_one
            linarith only [h1]
          obtain ⟨T_p, hTp_pos, hTp_W₀, hTp_Fa⟩ := hU_sp_transit (g_p (-t_u)) (hgp_cb (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩) hgpu_U hgpu_V hgpu_k
          have hFp_lt_K : ∀ w ∈ D.K_str, F (φ_p.symm (g_p (-t_u))) < F w := fun w hw => by
            have hK_lo := B.hX₄_F_bounds.2.1 w hw
            rw [hφp_F _ (Metric.closedBall_subset_closedBall (by linarith only [hrp]) (hgp_cb (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩))]
            have hmq_le : morseQuad k.1 5 (g_p (-t_u)) ≤ r_p ^ 2 := by
              have h1 : morseQuad k.1 5 (g_p (-t_u)) ≤ ‖g_p (-t_u)‖ ^ 2 := by
                rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun i _ => ?_
                rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> nlinarith only [sq_nonneg (g_p (-t_u) i)]
              have h2 : ‖g_p (-t_u)‖ ≤ 7 * r_p / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hgp_cb (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩
              nlinarith only [h1, h2, norm_nonneg (g_p (-t_u)), hrp]
            have hexp64 : Real.exp (64 / 100 : ℝ) < 2 := by
              have h1 := Real.exp_bound (x := (64 / 100 : ℝ)) (by norm_num) (n := 4) (by norm_num)
              rw [abs_le] at h1; norm_num [Finset.sum_range_succ, Nat.factorial] at h1; linarith only [h1.2]
            have hsq2 : s_q' ^ 2 * Real.exp (64 / 100) < 2 * (r_q / 5) ^ 2 := by nlinarith only [hexp64, hsq'_pos, hsq'_lt]
            nlinarith only [hK_lo, hmq_le, hFpq_lt, hsq2, D.hRcap_rq, D.hRcap_pos, hrq]
          have hΦstr_Tp : ∀ t ∈ Set.Icc (-T_p) (0 : ℝ), D.Φ_str t (φ_p.symm (g_p (-t_u))) = Φ₀ t (φ_p.symm (g_p (-t_u))) :=
            flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
              D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
              (by linarith only [hTp_pos]) (by linarith only [hTp_pos]) le_rfl (hΦ₀0 _) fun s hs =>
              ⟨hTp_W₀ s ⟨hs.1.le, hs.2.le⟩, fun hk => by
                have hle := flow_mono_F_5d hF hXcut₀_eq hX_nn hΦ₀_curve hs.2.le (fun u hu => hTp_W₀ u ⟨hs.1.le.trans hu.1, hu.2⟩)
                rw [hΦ₀0] at hle; linarith only [hle, hFp_lt_K _ hk]⟩
          have hStep_gp : D.Φ_str (-t_u) (φ_p.symm (insertCoord k (u_p, z_k))) = φ_p.symm (g_p (-t_u)) := by
            have := (hΦstr_gp (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩).1; rwa [← hgp_eq (-t_u)] at this
          refine ⟨t_u + T_p, add_pos htu_pos hTp_pos, fun t ht => ?_, ?_⟩
          · by_cases c : -t_u ≤ t
            · exact (hΦstr_gp t ⟨c, ht.2⟩).2
            · rw [show t = (t + t_u) + (-t_u) by ring, ← D.hΦs_add, hStep_gp, hΦstr_Tp _ ⟨by linarith only [ht.1], by linarith only [c]⟩]
              exact hTp_W₀ _ ⟨by linarith only [ht.1], by linarith only [c]⟩
          · rw [show -(t_u + T_p) = (-T_p) + (-t_u) by ring, ← D.hΦs_add, hStep_gp, hΦstr_Tp (-T_p) ⟨le_rfl, by linarith only [hTp_pos]⟩]; exact hTp_Fa
        · -- Middle `[-tanh(T_big/2), tanh(T_big/2)]` with `v = 0, ‖u‖ = R_out`: flow forward inside `ψ_ch` into Piece Q → `transit_backward_Ws_q_5d`!
          push Not at hyP
          have hyIoo : y k ∈ Set.Ioo (-1 : ℝ) 1 := ⟨(tanh_ratio_identities T_big).1.1.trans_le hyP, hyQ.trans_lt (tanh_ratio_identities T_big).2.1.2⟩
          let t_fw : ℝ := max 1 ((1 / 2 : ℝ) * Real.log (((1 - y k) / (1 + y k)) * Real.exp (T_big + 1)))
          have htfw_pos : 0 < t_fw := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hw_bd : ∀ s ∈ Set.Icc (0 : ℝ) t_fw, ‖expScale4 k s (dropCoord k y)‖ ≤ R_out := fun s hs => by
            dsimp [expScale4]; rw [hy.1, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, heqR]
            exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [hs.1])) hRout_pos.le).trans (by rw [one_mul])
          have hmid := hflow_ψ_mid (dropCoord k y) (y k) 0 t_fw le_rfl htfw_pos.le hw_bd
          rw [insertCoord_dropCoord] at hmid
          let y_fw : Euc5 := insertCoord k (expScale4 k t_fw (dropCoord k y), rk (y k) t_fw)
          have hyfw_gt : Real.tanh (T_big / 2) < y_fw k := by
            dsimp [y_fw]; rw [insertCoord_apply_same]
            have hrat_pos : 0 < ((1 - y k) / (1 + y k)) * Real.exp (T_big + 1) :=
              mul_pos (div_pos (by linarith only [hyIoo.2]) (by linarith only [hyIoo.1])) (Real.exp_pos _)
            have he_ge : ((1 - y k) / (1 + y k)) * Real.exp (T_big + 1) ≤ Real.exp (2 * t_fw) :=
              (Real.exp_log hrat_pos).symm.trans_le (Real.exp_le_exp.mpr (by have : (1 / 2 : ℝ) * Real.log _ ≤ t_fw := le_max_right _ _; linarith only [this]))
            have hmul : (1 - y k) * Real.exp (T_big + 1) ≤ (1 + y k) * Real.exp (2 * t_fw) := by
              have h1 := mul_le_mul_of_nonneg_left he_ge (show 0 ≤ 1 + y k by linarith only [hyIoo.1])
              convert h1 using 1; field_simp [(show 1 + y k ≠ 0 by linarith only [hyIoo.1])]
            have hden : 0 < (1 + y k) * Real.exp (2 * t_fw) + (1 - y k) := by nlinarith only [hyIoo.1, hyIoo.2, Real.exp_pos (2 * t_fw)]
            have hth := (tanh_ratio_identities T_big).2.2.2.1
            have hI := (tanh_ratio_identities T_big).2.1
            dsimp [rk]; rw [lt_div_iff₀ hden]
            have h1 : (1 + Real.tanh (T_big / 2)) / (1 - Real.tanh (T_big / 2)) < Real.exp (T_big + 1) :=
              hth.trans_lt (Real.exp_lt_exp.mpr (by linarith))
            have h2 := (div_lt_iff₀ (show 0 < 1 - Real.tanh (T_big / 2) by linarith only [hI.2])).mp h1
            nlinarith only [h2, hmul, hyIoo.2, hI.2]
          have hyfw_Ioo := (hmid t_fw ⟨htfw_pos.le, le_rfl⟩).2.2
          have hyfw_tgt : y_fw ∈ ψ_ch.target := by
            rw [hψ_tgt]; dsimp [y_fw]; rw [dropCoord_insertCoord, insertCoord_apply_same]
            exact ⟨(hw_bd t_fw ⟨htfw_pos.le, le_rfl⟩).trans_lt (by linarith only [hRout_lt_Rch, hRout_pos]),
              by rw [abs_lt]; exact ⟨by linarith only [hyfw_Ioo.1, hδx_pos], by linarith only [hyfw_Ioo.2, hδx_pos]⟩⟩
          have hyfw_Q : ψ_ch.symm y_fw = D.φ_q'.symm (insertCoord k (Real.exp (T_big - 2 * t_fw) • dropCoord k y, mobiusSQ (s_q' / 5) T_big (y_fw k))) := by
            rw [hψ_Q y_fw hyfw_tgt hyfw_gt]; congr 2; dsimp [y_fw]; rw [dropCoord_insertCoord, expScale4_add]
            dsimp [expScale4]; rw [hy.1, smul_zero, add_zero]
            have h1 : projU4 k (dropCoord k y) = dropCoord k y := by rw [← projU4_add_projV4 k (dropCoord k y), hy.1, add_zero]
            rw [h1]; congr 1; ring
          let z_q : Euc5 := insertCoord k (Real.exp (T_big - 2 * t_fw) • dropCoord k y, mobiusSQ (s_q' / 5) T_big (y_fw k))
          have hmb_lt : |mobiusSQ (s_q' / 5) T_big (y_fw k)| < s_q' / 5 := by
            have hyk_lt : y_fw k < 1 := by dsimp [y_fw]; rw [insertCoord_apply_same]; exact hyfw_Ioo.2
            have hpos : 0 < mobiusSQ (s_q' / 5) T_big (y_fw k) := by
              dsimp [mobiusSQ]; exact mul_pos (by positivity) (div_pos (by linarith only [hyk_lt]) (by linarith only [hyfw_gt, (tanh_ratio_identities T_big).2.1.1]))
            rw [abs_of_pos hpos]; dsimp [mobiusSQ]
            have hrat : (1 - y_fw k) / (1 + y_fw k) < Real.exp (-T_big) := by
              rw [← (tanh_ratio_identities T_big).2.2.2.2]
              have hI := (tanh_ratio_identities T_big).2.1
              rw [div_lt_div_iff₀ (by linarith only [hyfw_gt, hI.1]) (by linarith only [hI.1])]; nlinarith only [hyfw_gt]
            have hm := mul_lt_mul_of_pos_left hrat (show 0 < (s_q' / 5) * Real.exp T_big by positivity)
            rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
          have hzq_cb : z_q ∈ Metric.closedBall (0 : Euc5) (3 * r_q / 4) := by
            rw [Metric.mem_closedBall, dist_zero_right]; dsimp [z_q]
            refine (norm_insertCoord_le k _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have he1 : Real.exp (T_big - 2 * t_fw) ≤ Real.exp T_big := Real.exp_le_exp.mpr (by linarith only [htfw_pos])
            have h1 : Real.exp (T_big - 2 * t_fw) * ‖dropCoord k y‖ ≤ r_q / 8 :=
              (mul_le_mul he1 hdn (norm_nonneg _) (Real.exp_pos _).le).trans hRout_rq
            linarith only [h1, hmb_lt, hsq'_lt, hrq]
          have hzq_v : projV4 k (dropCoord k z_q) = 0 := by dsimp [z_q]; rw [dropCoord_insertCoord, map_smul, hy.1, smul_zero]
          have hzq_ne_d : dropCoord k z_q ≠ 0 := by
            dsimp [z_q]; rw [dropCoord_insertCoord]; intro h0
            have h1 := (smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
            rw [h1, map_zero, norm_zero] at heqR; linarith only [heqR, hRout_pos]
          obtain ⟨T_b, hTb_pos, hTb_W₀, hTb_Fa⟩ :=
            transit_backward_Ws_q_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt
              hFpq_lt hX_nn hφp_ma hφq_ma hcb_p hcb_q hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X D B
              hSs_q_transit hU_sp_transit hzq_cb hzq_v (fun h0 => hzq_ne_d (by rw [h0, map_zero])) (fun ⟨hd, _⟩ => hzq_ne_d hd)
              (by dsimp [z_q]; rw [insertCoord_apply_same]; exact (le_abs_self _).trans hmb_lt.le)
          have hStep_fw : D.Φ_str t_fw (ψ_ch.symm y) = D.φ_q'.symm z_q := by
            rw [(hmid t_fw ⟨htfw_pos.le, le_rfl⟩).1]; exact hyfw_Q
          have hFy_gt_a : a < F (ψ_ch.symm y) := by
            have hI : y k ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi) := ⟨by linarith only [hyIoo.1, hδhi_pos], by linarith only [hyIoo.2, hδhi_pos]⟩
            have h1 := ((hRout_props (dropCoord k y) hdn).1 (y k) hI).1
            rw [insertCoord_dropCoord] at h1; linarith only [h1, hη_pos]
          have htfw_lt_Tb : t_fw < T_b := by
            by_contra hge; push Not at hge
            have hle2 := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve (t₁ := 0) (t₂ := t_fw - T_b) (by linarith only [hge])
              (fun s hs => (hmid s ⟨hs.1, by linarith only [hs.2, hTb_pos]⟩).2.1)
            rw [D.hΦs0, show t_fw - T_b = (-T_b) + t_fw by ring, ← D.hΦs_add, hStep_fw] at hle2
            linarith only [hle2, hTb_Fa, hFy_gt_a]
          refine ⟨T_b - t_fw, by linarith only [htfw_lt_Tb], fun t ht => ?_, ?_⟩
          · rw [show t = (t - t_fw) + t_fw by ring, ← D.hΦs_add, hStep_fw]
            exact hTb_W₀ (t - t_fw) ⟨by linarith only [ht.1], by linarith only [ht.2, htfw_pos]⟩
          · rw [show -(T_b - t_fw) = (-T_b) + t_fw by ring, ← D.hΦs_add, hStep_fw]; exact hTb_Fa
    -- Verify `D.Φ_str t (ψ_ch.symm y) ∉ S_core` for ALL `t ∈ [-T, 0]`!
    refine ⟨T, hT_pos, fun t ht => ⟨hT_W₀ t ht, ?_⟩, hT_Fa⟩
    rintro ⟨y_s, ⟨hd0, hk_s⟩, hEq⟩
    have hy_s_eq : y_s = EuclideanSpace.single k (y_s k) := by
      ext i; by_cases hik : i = k
      · subst hik; simp [EuclideanSpace.single_apply]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        have := congrArg (fun v : Euc4 => v j) hd0
        simpa [dropCoord, EuclideanSpace.single_apply, k.succAbove_ne j] using this
    rw [hy_s_eq] at hEq
    by_cases h1 : 1 ≤ y_s k
    · have hFlt := hCbwd_F_lt y hy (y_s k) ⟨h1, (abs_le.mp hk_s).2⟩
      have hmono := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve ht.2 (fun s hs => hT_W₀ s ⟨ht.1.trans hs.1, hs.2⟩)
      rw [D.hΦs0, ← hEq] at hmono; linarith only [hFlt, hmono]
    · push Not at h1
      have hgeFp := hspine_ge_Fp (y_s k) ⟨by dsimp [L_box] at hk_s; linarith only [(abs_le.mp hk_s).1, hδbox_pos, hδbox_le_hi], h1⟩ (-T - t) (by linarith only [ht.1])
      rw [hEq, D.hΦs_add, sub_add_cancel] at hgeFp; linarith only [hgeFp, hT_Fa, hFa_p, hrp]
  -- Step 5: Apply `exists_open_avoiding_spine_of_compact_5d` to `C_fwd` and `C_bwd`, then choose `ρ > 0`!
  obtain ⟨U_fwd, ρ_fwd, hUfwd_open, hCfwd_U, hρfwd_pos, _, hUfwd_tr⟩ :=
    exists_open_avoiding_spine_of_compact_5d hF.continuous hW₀_open hCfwd_cpt D.hΦs_sm.continuous
      hRch_pos hδbox_pos hδbox_le_x hψ_tgt (isOpen_Ioi.preimage hF.continuous) true hCfwd_tr
  obtain ⟨U_bwd, ρ_bwd, hUbwd_open, hCbwd_U, hρbwd_pos, _, hUbwd_tr⟩ :=
    exists_open_avoiding_spine_of_compact_5d hF.continuous hW₀_open hCbwd_cpt D.hΦs_sm.continuous
      hRch_pos hδbox_pos hδbox_le_x hψ_tgt (isOpen_Iio.preimage hF.continuous) false hCbwd_tr
  have hO_fwd_euc : IsOpen (ψ_ch.target ∩ ψ_ch.symm ⁻¹' U_fwd) :=
    ψ_ch.continuousOn_symm.isOpen_inter_preimage ψ_ch.open_target hUfwd_open
  have hO_bwd_euc : IsOpen (ψ_ch.target ∩ ψ_ch.symm ⁻¹' U_bwd) :=
    ψ_ch.continuousOn_symm.isOpen_inter_preimage ψ_ch.open_target hUbwd_open
  obtain ⟨ε_f, hεf_pos, hεf_sub⟩ := hBfwd_cpt.exists_thickening_subset_open hO_fwd_euc
    (fun y hy => ⟨hBfwd_sub hy, hCfwd_U ⟨y, hy, rfl⟩⟩)
  obtain ⟨ε_b, hεb_pos, hεb_sub⟩ := hBbwd_cpt.exists_thickening_subset_open hO_bwd_euc
    (fun y hy => ⟨hBbwd_sub hy, hCbwd_U ⟨y, hy, rfl⟩⟩)
  let ρ : ℝ := min (min ρ_fwd ρ_bwd) (min (R_out / 4) (min (ε_f / 2) (ε_b / 2)))
  have hρ_pos : 0 < ρ := lt_min (lt_min hρfwd_pos hρbwd_pos) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hρ_lt_Rout : 2 * ρ < R_out := by
    have : ρ ≤ R_out / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith only [this, hRout_pos]
  have hρ_lt_Rch : 2 * ρ < R_ch := by linarith only [hρ_lt_Rout, hRout_lt_Rch, hRout_pos]
  -- Step 6: Install `modelCancelVF k δ_box ρ` in `ψ_ch`, build global flow `Φ_cancel`!
  obtain ⟨X_cancel, K_box, hKbox_eq, hKbox_cpt, hKbox_src, hXcancel_out, hψ_Xcancel⟩ :=
    install_modelCancelVF_in_chart_5d hRch_pos hδbox_pos hδbox_le_x hρ_pos hρ_lt_Rch hψ_ma hψ_tgt hψ_X
  let X_diff : SmoothVectorField 5 M := X_cancel.add (X.smul (fun _ => (-1 : ℝ)) contMDiff_const)
  let X_cancel_cut : SmoothVectorField 5 M := X_cut₀.add X_diff
  have hXc_cut_eq : ∀ x ∈ W₀, X_cancel_cut.toFun x = X_cancel.toFun x := fun x hx => by
    change X_cut₀.toFun x + (X_cancel.toFun x + (-1 : ℝ) • X.toFun x) = X_cancel.toFun x
    rw [hXcut₀_eq x hx, neg_one_smul]; abel
  have hXc_cut_van : ∀ x ∉ K_cut₀ ∪ (D.K_str ∪ K_box), X_cancel_cut.toFun x = 0 := fun x hx => by
    have hx1 : x ∉ K_cut₀ := fun h => hx (Or.inl h)
    have hx2 : x ∉ D.K_str := fun h => hx (Or.inr (Or.inl h))
    have hx3 : x ∉ K_box := fun h => hx (Or.inr (Or.inr h))
    change X_cut₀.toFun x + (X_cancel.toFun x + (-1 : ℝ) • X.toFun x) = 0
    rw [hXcut₀_van x hx1, hXcancel_out x hx3, D.hXstr_out x hx2, zero_add, neg_one_smul, add_neg_cancel]
  obtain ⟨Φ_cancel, hΦc0, hΦc_add, _, hΦc_sm, hΦc_curve, _⟩ :=
    SmoothVectorField.exists_global_smooth_flow_compact_support X_cancel_cut
      (hKcut₀_cpt.union (D.hKstr_cpt.union hKbox_cpt)) hXc_cut_van
  -- Step 7: Verify EVERY `x ∈ K_mod := ψ_ch.symm '' B_mod` transits under `Φ_cancel` inside `W₀`!
  let B_mod : Set Euc5 := {y : Euc5 | cancelUSq k y ≤ (5 * ρ / 4) ^ 2 ∧ cancelVSq k y ≤ (5 * ρ / 4) ^ 2 ∧ |y k| ≤ L_mod}
  let K_mod : Set M := ψ_ch.symm '' B_mod
  have hBmod_sub : B_mod ⊆ ψ_ch.target := fun y hy => by
    rw [hψ_tgt]
    have hnsq : ‖dropCoord k y‖ ^ 2 ≤ 2 * (5 * ρ / 4) ^ 2 := by
      have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
      have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
      have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
      nlinarith only [h1, hu, hv, hy.1, hy.2.1]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by nlinarith only [hnsq, norm_nonneg (dropCoord k y), hρ_pos, hρ_lt_Rout]
    exact ⟨hdn.trans_lt (by linarith only [hRout_lt_Rch, hRout_pos]), hy.2.2.trans_lt (by dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_x])⟩
  have hBmod_cpt : IsCompact B_mod := by
    have hcl : IsClosed B_mod :=
      (isClosed_le (contDiff_cancelUSq k).continuous continuous_const).inter
        ((isClosed_le (contDiff_cancelVSq k).continuous continuous_const).inter
          (isClosed_le (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const))
    refine (isCompact_closedBall (0 : Euc5) (R_out + L_mod)).of_isClosed_subset hcl fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← insertCoord_dropCoord k y]
    have hnsq : ‖dropCoord k y‖ ^ 2 ≤ 2 * (5 * ρ / 4) ^ 2 := by
      have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
      have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
      have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
      nlinarith only [h1, hu, hv, hy.1, hy.2.1]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by nlinarith only [hnsq, norm_nonneg (dropCoord k y), hρ_pos, hρ_lt_Rout]
    exact (norm_insertCoord_le k _ _).trans (by linarith only [hdn, hy.2.2])
  have hKmod_cpt : IsCompact K_mod := hBmod_cpt.image_of_continuousOn (ψ_ch.continuousOn_symm.mono hBmod_sub)
  have hKmod_W₀ : K_mod ⊆ W₀ := fun _ ⟨y, hy, hEq⟩ => hEq ▸ hψ_W₀ (ψ_ch.map_target (hBmod_sub hy))
  have hKbox_int : K_box ⊆ interior K_mod := by
    let B_open : Set Euc5 := {y : Euc5 | cancelUSq k y < (5 * ρ / 4) ^ 2 ∧ cancelVSq k y < (5 * ρ / 4) ^ 2 ∧ |y k| < L_mod}
    have hBo_open : IsOpen B_open :=
      (isOpen_lt (contDiff_cancelUSq k).continuous continuous_const).inter
        ((isOpen_lt (contDiff_cancelVSq k).continuous continuous_const).inter
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const))
    have hBo_sub : B_open ⊆ B_mod := fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
    have hKopen : IsOpen (ψ_ch.symm '' B_open) := by
      have hEq : ψ_ch.symm '' B_open = ψ_ch.source ∩ ψ_ch ⁻¹' B_open := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩
          have hyt := hBmod_sub (hBo_sub hy)
          exact ⟨ψ_ch.map_target hyt, by change ψ_ch (ψ_ch.symm y) ∈ B_open; rwa [ψ_ch.right_inv hyt]⟩
        · rintro ⟨hz, hzb⟩; exact ⟨ψ_ch z, hzb, ψ_ch.left_inv hz⟩
      rw [hEq]; exact ψ_ch.continuousOn.isOpen_inter_preimage ψ_ch.open_source hBo_open
    have hKbox_Bo : K_box ⊆ ψ_ch.symm '' B_open := by
      rw [hKbox_eq]; rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, ⟨by nlinarith only [hy.1, hρ_pos], by nlinarith only [hy.2.1, hρ_pos], by dsimp [L_mod]; linarith only [hy.2.2, hδbox_pos]⟩, rfl⟩
    exact hKbox_Bo.trans (interior_maximal (Set.image_mono hBo_sub) hKopen)
  have hKmod_ht : ∀ x ∈ K_mod, a + 2 * η < F x ∧ F x < b - 2 * η := by
    rintro _ ⟨y, hy, rfl⟩
    have hnsq : ‖dropCoord k y‖ ^ 2 ≤ 2 * (5 * ρ / 4) ^ 2 := by
      have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
      have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
      have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
      nlinarith only [h1, hu, hv, hy.1, hy.2.1]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by nlinarith only [hnsq, norm_nonneg (dropCoord k y), hρ_pos, hρ_lt_Rout]
    have hI : y k ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi) := by
      have := abs_le.mp hy.2.2; dsimp [L_mod] at this
      exact ⟨by linarith only [this.1, hδbox_pos, hδbox_le_hi], by linarith only [this.2, hδbox_pos, hδbox_le_hi]⟩
    have h := (hRout_props (dropCoord k y) hdn).1 (y k) hI
    rwa [insertCoord_dropCoord] at h
  have hlat := modelMorseVF_exit_lateral_5d hXc_cut_eq hΦc0 hΦc_add hΦc_sm.continuous hΦc_curve
    hRch_pos hδbox_pos hδbox_le_x hRout_pos hRout_lt_Rch hρ_pos hρ_lt_Rout hψ_ma hψ_tgt hψ_W₀ hψ_Xcancel
  have hKmod_transit : ∀ x ∈ K_mod, ∃ t_a t_b : ℝ, t_a < 0 ∧ 0 < t_b ∧
      F (Φ_cancel t_a x) < a ∧ b < F (Φ_cancel t_b x) ∧
      ∀ s ∈ Set.Icc t_a t_b, Φ_cancel s x ∈ W₀ := by
    rintro _ ⟨y₀, hy₀, rfl⟩
    obtain ⟨⟨t₁, ht1_nn, ht1_stay, y₁, hy₁_B, hy₁_eq, hy₁_face⟩,
            ⟨t₀, ht0_np, ht0_stay, y_in, hyin_B, hyin_eq, hyin_face⟩⟩ :=
      modelCancelVF_box_mod_exit_5d hXc_cut_eq hΦc0 hΦc_sm.continuous hΦc_curve
        hRch_pos hδbox_pos hδbox_le_x hρ_pos hρ_lt_Rch hψ_ma hψ_tgt hψ_W₀ hψ_Xcancel hy₀
    -- Forward transit from `ψ_ch.symm y₀`:
    obtain ⟨t_f, htf_pos, htf_W₀, htf_Fb⟩ : ∃ t_f > 0, (∀ s ∈ Set.Icc (0 : ℝ) t_f, Φ_cancel s (ψ_ch.symm y₀) ∈ W₀) ∧ b < F (Φ_cancel t_f (ψ_ch.symm y₀)) := by
      -- Reach a point `ψ_ch.symm y_e ∈ U_fwd` at time `t_1e ≥ t₁`!
      obtain ⟨t_1e, ht1e_nn, ht1e_W₀, y_e, hye_U, hye_eq⟩ : ∃ t_1e ≥ 0,
          (∀ s ∈ Set.Icc (0 : ℝ) t_1e, Φ_cancel s (ψ_ch.symm y₁) ∈ W₀) ∧
          ∃ y_e : Euc5, ψ_ch.symm y_e ∈ U_fwd ∧ Φ_cancel t_1e (ψ_ch.symm y₁) = ψ_ch.symm y_e := by
        have hmem_Ufwd : ∀ y_e : Euc5, ‖projU4 k (dropCoord k y_e)‖ ≤ 5 * ρ / 4 →
            ((y_e k = -L_mod ∧ ‖projV4 k (dropCoord k y_e)‖ ≤ R_out) ∨ (‖projV4 k (dropCoord k y_e)‖ = R_out ∧ |y_e k| ≤ L_mod)) →
            ψ_ch.symm y_e ∈ U_fwd := fun y_e hu_e hcond => by
          let y_0 : Euc5 := insertCoord k (projV4 k (dropCoord k y_e), y_e k)
          have hy0_B : y_0 ∈ B_fwd := ⟨by dsimp [y_0]; rw [dropCoord_insertCoord, projU4_projV4], by
            dsimp [y_0]; rw [dropCoord_insertCoord, insertCoord_apply_same, projV4_projV4]; exact hcond⟩
          have hth : y_e ∈ Metric.thickening ε_f B_fwd := by
            rw [Metric.mem_thickening_iff]; refine ⟨y_0, hy0_B, ?_⟩
            rw [dist_eq_norm]
            have hdiff : y_e - y_0 = insertCoord k (projU4 k (dropCoord k y_e), 0) := by
              dsimp [y_0]; rw [← insertCoord_dropCoord k y_e]
              ext i; by_cases hik : i = k
              · subst hik; simp [insertCoord_apply_same]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
                simp [insertCoord_apply_succAbove]
                have hadd := congrArg (fun v : Euc4 => v j) (projU4_add_projV4 k (dropCoord k y_e))
                change projU4 k (dropCoord k y_e) j + projV4 k (dropCoord k y_e) j = dropCoord k y_e j at hadd
                linarith only [hadd]
            rw [hdiff]
            have h1 : ‖insertCoord k (projU4 k (dropCoord k y_e), 0)‖ ≤ 5 * ρ / 4 :=
              (norm_insertCoord_le k _ 0).trans (by rw [abs_zero, add_zero]; exact hu_e)
            have h2 : ρ ≤ ε_f / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
            linarith only [h1, h2, hεf_pos, hρ_pos]
          exact (hεf_sub hth).2
        rcases hy₁_face with hv_eq | hk_eq
        · obtain ⟨t_e, hte_nn, hte_W₀, y_e, _, hye_eq, hu_e, hcond⟩ := hlat.1 y₁ hy₁_B.1 hv_eq hy₁_B.2.2
          exact ⟨t_e, hte_nn, hte_W₀, y_e, hmem_Ufwd y_e hu_e hcond, hye_eq⟩
        · have hu1 : ‖projU4 k (dropCoord k y₁)‖ ≤ 5 * ρ / 4 := by
            have h1 : cancelUSq k y₁ = ‖projU4 k (dropCoord k y₁)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y₁) (y₁ k)
            nlinarith only [h1, hy₁_B.1, norm_nonneg (projU4 k (dropCoord k y₁)), hρ_pos]
          have hv1 : ‖projV4 k (dropCoord k y₁)‖ ≤ R_out := by
            have h1 : cancelVSq k y₁ = ‖projV4 k (dropCoord k y₁)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y₁) (y₁ k)
            nlinarith only [h1, hy₁_B.2.1, norm_nonneg (projV4 k (dropCoord k y₁)), hρ_pos, hρ_lt_Rout]
          exact ⟨0, le_rfl, fun s hs => by have : s = 0 := le_antisymm hs.2 hs.1; subst this; rw [hΦc0]; exact hψ_W₀ (ψ_ch.map_target (hBmod_sub hy₁_B)),
            y₁, hmem_Ufwd y₁ hu1 (Or.inl ⟨hk_eq, hv1⟩), hΦc0 _⟩
      obtain ⟨T_u, hTu_pos, hTu_stay, hTu_Fb⟩ := hUfwd_tr ρ hρ_pos ((min_le_left _ _).trans (min_le_left _ _)) (ψ_ch.symm y_e) hye_U
      have hΦc_eq_str : ∀ s ∈ Set.Icc (0 : ℝ) T_u, Φ_cancel s (ψ_ch.symm y_e) = D.Φ_str s (ψ_ch.symm y_e) :=
        flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [hXc_cut_eq x hxW, hXcancel_out x hxK, D.hXstrcut_eq x hxW])
          hΦc0 hΦc_add D.hΦs_sm.continuous hΦc_sm.continuous D.hΦs_curve hΦc_curve
          hTu_pos.le le_rfl hTu_pos.le (D.hΦs0 _) fun s hs => by
          have h := hTu_stay s ⟨hs.1.le, hs.2.le⟩
          exact ⟨h.1, by rw [hKbox_eq]; exact h.2⟩
      refine ⟨t₁ + t_1e + T_u, by linarith only [ht1_nn, ht1e_nn, hTu_pos], fun s hs => ?_, ?_⟩
      · by_cases c1 : s ≤ t₁
        · exact hKmod_W₀ (ht1_stay s ⟨hs.1, c1⟩)
        · by_cases c2 : s ≤ t₁ + t_1e
          · rw [show s = (s - t₁) + t₁ by ring, ← hΦc_add, hy₁_eq]; exact ht1e_W₀ (s - t₁) ⟨by linarith only [c1], by linarith only [c2]⟩
          · rw [show s = (s - (t₁ + t_1e)) + (t_1e + t₁) by ring, ← hΦc_add, ← hΦc_add, hy₁_eq, hye_eq,
              hΦc_eq_str _ ⟨by linarith only [c2], by linarith only [hs.2]⟩]
            exact (hTu_stay _ ⟨by linarith only [c2], by linarith only [hs.2]⟩).1
      · rw [show t₁ + t_1e + T_u = T_u + (t_1e + t₁) by ring, ← hΦc_add, ← hΦc_add, hy₁_eq, hye_eq,
          hΦc_eq_str T_u ⟨hTu_pos.le, le_rfl⟩]
        exact hTu_Fb
    -- Backward transit from `ψ_ch.symm y₀`:
    obtain ⟨t_b, htb_pos, htb_W₀, htb_Fa⟩ : ∃ t_b > 0, (∀ s ∈ Set.Icc (-t_b) (0 : ℝ), Φ_cancel s (ψ_ch.symm y₀) ∈ W₀) ∧ F (Φ_cancel (-t_b) (ψ_ch.symm y₀)) < a := by
      obtain ⟨t_0e, ht0e_np, ht0e_W₀, y_e, hye_U, hye_eq⟩ : ∃ t_0e ≤ 0,
          (∀ s ∈ Set.Icc t_0e (0 : ℝ), Φ_cancel s (ψ_ch.symm y_in) ∈ W₀) ∧
          ∃ y_e : Euc5, ψ_ch.symm y_e ∈ U_bwd ∧ Φ_cancel t_0e (ψ_ch.symm y_in) = ψ_ch.symm y_e := by
        have hmem_Ubwd : ∀ y_e : Euc5, ‖projV4 k (dropCoord k y_e)‖ ≤ 5 * ρ / 4 →
            ((y_e k = L_mod ∧ ‖projU4 k (dropCoord k y_e)‖ ≤ R_out) ∨ (‖projU4 k (dropCoord k y_e)‖ = R_out ∧ |y_e k| ≤ L_mod)) →
            ψ_ch.symm y_e ∈ U_bwd := fun y_e hv_e hcond => by
          let y_0 : Euc5 := insertCoord k (projU4 k (dropCoord k y_e), y_e k)
          have hy0_B : y_0 ∈ B_bwd := ⟨by dsimp [y_0]; rw [dropCoord_insertCoord, projV4_projU4], by
            dsimp [y_0]; rw [dropCoord_insertCoord, insertCoord_apply_same, projU4_projU4]; exact hcond⟩
          have hth : y_e ∈ Metric.thickening ε_b B_bwd := by
            rw [Metric.mem_thickening_iff]; refine ⟨y_0, hy0_B, ?_⟩
            rw [dist_eq_norm]
            have hdiff : y_e - y_0 = insertCoord k (projV4 k (dropCoord k y_e), 0) := by
              dsimp [y_0]; rw [← insertCoord_dropCoord k y_e]
              ext i; by_cases hik : i = k
              · subst hik; simp [insertCoord_apply_same]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
                simp [insertCoord_apply_succAbove]
                have hadd := congrArg (fun v : Euc4 => v j) (projU4_add_projV4 k (dropCoord k y_e))
                change projU4 k (dropCoord k y_e) j + projV4 k (dropCoord k y_e) j = dropCoord k y_e j at hadd
                linarith only [hadd]
            rw [hdiff]
            have h1 : ‖insertCoord k (projV4 k (dropCoord k y_e), 0)‖ ≤ 5 * ρ / 4 :=
              (norm_insertCoord_le k _ 0).trans (by rw [abs_zero, add_zero]; exact hv_e)
            have h2 : ρ ≤ ε_b / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
            linarith only [h1, h2, hεb_pos, hρ_pos]
          exact (hεb_sub hth).2
        rcases hyin_face with hu_eq | hk_eq
        · obtain ⟨t_e, hte_np, hte_W₀, y_e, _, hye_eq, hv_e, hcond⟩ := hlat.2 y_in hu_eq hyin_B.2.1 hyin_B.2.2
          exact ⟨t_e, hte_np, hte_W₀, y_e, hmem_Ubwd y_e hv_e hcond, hye_eq⟩
        · have hv1 : ‖projV4 k (dropCoord k y_in)‖ ≤ 5 * ρ / 4 := by
            have h1 : cancelVSq k y_in = ‖projV4 k (dropCoord k y_in)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y_in) (y_in k)
            nlinarith only [h1, hyin_B.2.1, norm_nonneg (projV4 k (dropCoord k y_in)), hρ_pos]
          have hu1 : ‖projU4 k (dropCoord k y_in)‖ ≤ R_out := by
            have h1 : cancelUSq k y_in = ‖projU4 k (dropCoord k y_in)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y_in) (y_in k)
            nlinarith only [h1, hyin_B.1, norm_nonneg (projU4 k (dropCoord k y_in)), hρ_pos, hρ_lt_Rout]
          exact ⟨0, le_rfl, fun s hs => by have : s = 0 := le_antisymm hs.2 hs.1; subst this; rw [hΦc0]; exact hψ_W₀ (ψ_ch.map_target (hBmod_sub hyin_B)),
            y_in, hmem_Ubwd y_in hv1 (Or.inl ⟨hk_eq, hu1⟩), hΦc0 _⟩
      obtain ⟨T_u, hTu_pos, hTu_stay, hTu_Fa⟩ := hUbwd_tr ρ hρ_pos ((min_le_left _ _).trans (min_le_right _ _)) (ψ_ch.symm y_e) hye_U
      have hΦc_eq_str : ∀ s ∈ Set.Icc (-T_u) (0 : ℝ), Φ_cancel s (ψ_ch.symm y_e) = D.Φ_str s (ψ_ch.symm y_e) :=
        flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [hXc_cut_eq x hxW, hXcancel_out x hxK, D.hXstrcut_eq x hxW])
          hΦc0 hΦc_add D.hΦs_sm.continuous hΦc_sm.continuous D.hΦs_curve hΦc_curve
          (by linarith only [hTu_pos]) (by linarith only [hTu_pos]) le_rfl (D.hΦs0 _) fun s hs => by
          have h := hTu_stay s ⟨hs.1.le, hs.2.le⟩
          exact ⟨h.1, by rw [hKbox_eq]; exact h.2⟩
      refine ⟨-t₀ + (-t_0e) + T_u, by linarith only [ht0_np, ht0e_np, hTu_pos], fun s hs => ?_, ?_⟩
      · by_cases c1 : t₀ ≤ s
        · exact hKmod_W₀ (ht0_stay s ⟨c1, hs.2⟩)
        · by_cases c2 : t₀ + t_0e ≤ s
          · rw [show s = (s - t₀) + t₀ by ring, ← hΦc_add, hyin_eq]; exact ht0e_W₀ (s - t₀) ⟨by linarith only [c2], by linarith only [c1]⟩
          · rw [show s = (s - (t₀ + t_0e)) + (t_0e + t₀) by ring, ← hΦc_add, ← hΦc_add, hyin_eq, hye_eq,
              hΦc_eq_str _ ⟨by linarith only [hs.1], by linarith only [c2]⟩]
            exact (hTu_stay _ ⟨by linarith only [hs.1], by linarith only [c2]⟩).1
      · rw [show -(-t₀ + -t_0e + T_u) = (-T_u) + (t_0e + t₀) by ring, ← hΦc_add, ← hΦc_add, hyin_eq, hye_eq,
          hΦc_eq_str (-T_u) ⟨le_rfl, by linarith only [hTu_pos]⟩]
        exact hTu_Fa
    refine ⟨-t_b, t_f, by linarith only [htb_pos], htf_pos, htb_Fa, htf_Fb, fun s hs => ?_⟩
    rcases le_total s 0 with hle | hge
    · exact htb_W₀ s ⟨hs.1, hle⟩
    · exact htf_W₀ s ⟨hge, hs.2⟩
  -- Step 8: Reconstruct zero-free cobordism height `F_new` via `exists_cancel_height_from_transiting_5d`!
  have hXcancel_pos : ∀ x ∈ W₀, x ∉ K_box → 0 < X_cancel.lieDeriv F x := by
    intro x hxW hxnot
    have hlie_eq : X_cancel.lieDeriv F x = D.X_str.lieDeriv F x := by
      let e := chartAt Euc5 x
      have he_ma := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x
      have hsrc := mem_chart_source Euc5 x
      rw [lieDeriv_chart_src X_cancel hF he_ma hsrc, lieDeriv_chart_src D.X_str hF he_ma hsrc]
      congr 1; dsimp only [chartVec]; rw [e.left_inv hsrc, hXcancel_out x hxnot]
    rw [hlie_eq]
    have hnep : x ≠ p := fun hp => hxnot (by
      subst hp; rw [hKbox_eq]; refine ⟨EuclideanSpace.single k (-1 : ℝ), ⟨?_, ?_, ?_⟩, hp_ch⟩
      · have : cancelUSq k (EuclideanSpace.single k (-1 : ℝ)) = 0 := by
          unfold cancelUSq; refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i.1 < k.1
          · simp [hi, EuclideanSpace.single_apply, Fin.ne_of_lt hi]
          · simp [hi]
        rw [this]; positivity
      · have : cancelVSq k (EuclideanSpace.single k (-1 : ℝ)) = 0 := by
          unfold cancelVSq; refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : k.1 < i.1
          · simp [hi, EuclideanSpace.single_apply, (Fin.ne_of_lt hi).symm]
          · simp [hi]
        rw [this]; positivity
      · simp only [EuclideanSpace.single_apply, ↓reduceIte, abs_neg, abs_one]; linarith only [hδbox_pos])
    have hneq : x ≠ q := fun hq => hxnot (by
      subst hq; rw [hKbox_eq]; refine ⟨EuclideanSpace.single k (1 : ℝ), ⟨?_, ?_, ?_⟩, hq_ch⟩
      · have : cancelUSq k (EuclideanSpace.single k (1 : ℝ)) = 0 := by
          unfold cancelUSq; refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i.1 < k.1
          · simp [hi, EuclideanSpace.single_apply, Fin.ne_of_lt hi]
          · simp [hi]
        rw [this]; positivity
      · have : cancelVSq k (EuclideanSpace.single k (1 : ℝ)) = 0 := by
          unfold cancelVSq; refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : k.1 < i.1
          · simp [hi, EuclideanSpace.single_apply, (Fin.ne_of_lt hi).symm]
          · simp [hi]
        rw [this]; positivity
      · simp only [EuclideanSpace.single_apply, ↓reduceIte, abs_one]; linarith only [hδbox_pos])
    exact D.hXstr_pos x (hX_pos x hxW hnep hneq)
  obtain ⟨F_new, K_sat, hFnew_sm, hKsat_cpt, hKsat_W₀, hKsat_ht, hFnew_out, hFnew_pos⟩ :=
    exists_cancel_height_from_transiting_5d hF hη_pos hba_4η hW₀_open hKbox_cpt hKmod_cpt
      hKbox_int hKmod_W₀ hKmod_ht hXc_cut_eq hXcancel_pos hΦc0 hΦc_sm.continuous hΦc_curve hKmod_transit
  let K_supp : Set M := K_sat ∪ D.K_str ∪ K_box
  have hKsupp_cpt : IsCompact K_supp := (hKsat_cpt.union D.hKstr_cpt).union hKbox_cpt
  have hKstr_W₀ : D.K_str ⊆ W₀ := D.hKstr_ball.trans (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) |>.trans hφq_W₀)
  have hKsupp_W₀ : K_supp ⊆ W₀ := Set.union_subset (Set.union_subset hKsat_W₀ hKstr_W₀) (hKbox_src.trans hψ_W₀)
  have hKsupp_ab : K_supp ⊆ {x : M | a < F x ∧ F x < b} := by
    rintro x ((hx | hx) | hx)
    · have h := hKsat_ht hx; exact ⟨by linarith only [h.1, hη_pos], by linarith only [h.2, hη_pos]⟩
    · rcases D.hKstr_ball hx with ⟨y, hy, rfl⟩
      have hcb : y ∈ Metric.closedBall (0 : Euc5) r_q := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hy)
      rw [hφq_F y hcb]
      have hbn : ‖y‖ < r_q / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hy
      have hmq_abs : |morseQuad (k.1 + 1) 5 y| ≤ ‖y‖ ^ 2 := by
        rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> simp [abs_sq]
      have hmq_lt : |morseQuad (k.1 + 1) 5 y| < r_q ^ 2 := by nlinarith only [hmq_abs, hbn, norm_nonneg y, hrq]
      rw [abs_lt] at hmq_lt
      exact ⟨by linarith only [hmq_lt.1, hFpq_lt, hFa_p, hrp], by linarith only [hmq_lt.2, hFq_b]⟩
    · have h := hKmod_ht x (interior_subset (hKbox_int hx))
      exact ⟨by linarith only [h.1, hη_pos], by linarith only [h.2, hη_pos]⟩
  have hFnew_out' : ∀ x ∉ K_supp, F_new x = F x := fun x hx => hFnew_out x fun h => hx (Or.inl (Or.inl h))
  have hXnew_out' : ∀ x ∉ K_supp, X_cancel.toFun x = X.toFun x := fun x hx => by
    rw [hXcancel_out x (fun h => hx (Or.inr h)), D.hXstr_out x (fun h => hx (Or.inl (Or.inr h)))]
  have hlie_out : ∀ x ∉ K_supp, X_cancel.lieDeriv F_new x = X.lieDeriv F x := fun x hx => by
    let e := chartAt Euc5 x
    have he_ma := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x
    have hsrc := mem_chart_source Euc5 x
    rw [lieDeriv_chart_src X_cancel hFnew_sm he_ma hsrc, lieDeriv_chart_src X hF he_ma hsrc]
    have hO : IsOpen (e.target ∩ e.symm ⁻¹' K_suppᶜ) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hKsupp_cpt.isClosed.isOpen_compl
    have hev : (F_new ∘ e.symm) =ᶠ[𝓝 (e x)] (F ∘ e.symm) :=
      Filter.eventually_of_mem (hO.mem_nhds ⟨e.map_source hsrc, by change e.symm (e x) ∉ K_supp; rw [e.left_inv hsrc]; exact hx⟩)
        fun y hy => hFnew_out' (e.symm y) hy.2
    rw [hev.fderiv_eq]; congr 1; dsimp only [chartVec]; rw [e.left_inv hsrc, hXnew_out' x hx]
  have hnot_crit_W₀ : ∀ x ∈ W₀, ¬ IsCriticalPt 5 F_new x := fun x hx hcrit => by
    have hpos := hFnew_pos x hx
    unfold SmoothVectorField.lieDeriv mfderivReal at hpos
    rw [show mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F_new x = 0 from hcrit] at hpos
    simp at hpos
  refine ⟨F_new, X_cancel, K_supp, hFnew_sm, hKsupp_cpt, hKsupp_W₀, hKsupp_ab,
    hFnew_out', hXnew_out', hFnew_pos, hnot_crit_W₀, hlie_out, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxK : x ∈ K_supp
    · exact (hFnew_pos x (hKsupp_W₀ hxK)).le
    · rw [hlie_out x hxK]; exact hx
  · intro x hiff
    by_cases hxW : x ∈ W₀
    · exact ⟨fun _ => hnot_crit_W₀ x hxW, fun _ => hFnew_pos x hxW⟩
    · have hxK : x ∉ K_supp := fun h => hxW (hKsupp_W₀ h)
      have hev : F_new =ᶠ[𝓝 x] F :=
        Filter.eventually_of_mem (hKsupp_cpt.isClosed.isOpen_compl.mem_nhds hxK) fun z hz => hFnew_out' z hz
      have hcrit_iff : IsCriticalPt 5 F_new x ↔ IsCriticalPt 5 F x := by
        unfold IsCriticalPt; rw [hev.mfderiv_eq]
      rw [hlie_out x hxK, hcrit_iff]; exact hiff x
  · intro hMorse x _ hcrit
    have hxW : x ∉ W₀ := fun h => hnot_crit_W₀ x h hcrit
    have hxK : x ∉ K_supp := fun h => hxW (hKsupp_W₀ h)
    have hev : F_new =ᶠ[𝓝 x] F :=
      Filter.eventually_of_mem (hKsupp_cpt.isClosed.isOpen_compl.mem_nhds hxK) fun z hz => hFnew_out' z hz
    exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
      (hMorse x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hcrit))

/-- **Rotated Local 5D Milnor Cancellation (`exists_local_milnor_cancellation_rotated_5d`)**:
Convenience wrapper around `exists_local_milnor_cancellation_5d` when the unique connecting orbit
`γ₀` leaves `p` along an arbitrary unit unstable direction `v_p` (`∀ i < k, v_p i = 0`) and enters
`q` along an arbitrary unit stable direction `v_q` (`∀ i > k, v_q i = 0`). Rotates `φ_p` and `φ_q`
via the Householder reflections `orthoAlignRay5 k v_p` and `orthoAlignRay5 k v_q` without modifying `X`! -/
theorem exists_local_milnor_cancellation_rotated_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M}
    {W₀ K_cut₀ : Set M} (hW₀_open : IsOpen W₀) (hKcut₀_cpt : IsCompact K_cut₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    (hXcut₀_van : ∀ x ∉ K_cut₀, X_cut₀.toFun x = 0)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x)
    (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {a b r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hT₀ : 0 < T₀)
    (hFa_p : a < F p - r_p ^ 2)
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2)
    (hFq_b : F q + r_q ^ 2 < b)
    (hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x ∈ W₀, x ≠ p → x ≠ q → 0 < X.lieDeriv F x)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hp_zero : φ_p.symm 0 = p) (hq_zero : φ_q.symm 0 = q)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y)
    (hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad (k.1 + 1) 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    {v_p v_q : Euc5} (hvp_norm : ‖v_p‖ = 1) (hvq_norm : ‖v_q‖ = 1)
    (hvp_block : ∀ i : Fin 5, i.1 < k.1 → v_p i = 0)
    (hvq_block : ∀ i : Fin 5, k.1 < i.1 → v_q i = 0)
    (hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (s_p • v_p)) ∈ W₀)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (s_p • v_p)) = φ_q.symm (s_q • v_q))
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (s_p • v_p))))
    (htrans : ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ w) (φ_p.symm ((orthoAlignRay5 k v_p).symm (insertCoord k (w, s_p)))) =
          φ_q.symm ((orthoAlignRay5 k v_q).symm (insertCoord k (P w, s_q)))) →
      ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      (∀ i : Fin 5, i.1 < k.1 → y i = 0) → y ≠ (3 * r_p / 4) • v_p →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_p.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_p.symm y)))
    (hSu_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      (∀ i : Fin 5, i.1 < k.1 + 1 → y i = 0) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_q.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_q.symm y)))
    (hSs_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      (∀ i : Fin 5, k.1 < i.1 → y i = 0) → y ≠ (3 * r_q / 4) • v_q →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_q.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_q.symm y)) < a)
    (hSs_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      (∀ i : Fin 5, k.1 ≤ i.1 → y i = 0) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a) :
    ∃ (F_new : M → ℝ) (X_new : SmoothVectorField 5 M) (K_supp : Set M),
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      IsCompact K_supp ∧
      K_supp ⊆ W₀ ∧
      K_supp ⊆ {x : M | a < F x ∧ F x < b} ∧
      (∀ x ∉ K_supp, F_new x = F x) ∧
      (∀ x ∉ K_supp, X_new.toFun x = X.toFun x) ∧
      (∀ x ∈ W₀, 0 < X_new.lieDeriv F_new x) ∧
      (∀ x ∈ W₀, ¬ IsCriticalPt 5 F_new x) ∧
      (∀ x ∉ K_supp, X_new.lieDeriv F_new x = X.lieDeriv F x) ∧
      (∀ x : M, 0 ≤ X.lieDeriv F x → 0 ≤ X_new.lieDeriv F_new x) ∧
      (∀ x : M, (∀ z : M, 0 < X.lieDeriv F z ↔ ¬ IsCriticalPt 5 F z) →
        (0 < X_new.lieDeriv F_new x ↔ ¬ IsCriticalPt 5 F_new x)) ∧
      (IsMorse 5 F → IsMorse 5 F_new) := by
  let O_p := orthoAlignRay5 k v_p
  let O_q := orthoAlignRay5 k v_q
  obtain ⟨hOp_norm, hOp_vp, hOp_mq, hOp_mg⟩ := orthoAlignRay5_props k true hvp_norm (by simpa using hvp_block)
  obtain ⟨hOq_norm, hOq_vq, hOq_mq, hOq_mg⟩ := orthoAlignRay5_props k false hvq_norm (by simpa using hvq_block)
  have hOp_snorm : ∀ y, ‖O_p.symm y‖ = ‖y‖ := fun y => by rw [← hOp_norm (O_p.symm y), O_p.apply_symm_apply]
  have hOq_snorm : ∀ y, ‖O_q.symm y‖ = ‖y‖ := fun y => by rw [← hOq_norm (O_q.symm y), O_q.apply_symm_apply]
  let φ_p' := φ_p.trans O_p.toHomeomorph.toOpenPartialHomeomorph
  let φ_q' := φ_q.trans O_q.toHomeomorph.toOpenPartialHomeomorph
  obtain ⟨hφp'_ma, _, hφp'_tgt, _, hφp'_symm, hφp'_cv⟩ := compose_chart_cle_5d φ_p hφp_ma O_p
  obtain ⟨hφq'_ma, _, hφq'_tgt, _, hφq'_symm, hφq'_cv⟩ := compose_chart_cle_5d φ_q hφq_ma O_q
  have hcb_p' : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p'.target := fun y hy => by
    rw [hφp'_tgt]; refine ⟨O_p.symm y, hcb_p ?_, O_p.apply_symm_apply y⟩
    rw [Metric.mem_closedBall, dist_zero_right, hOp_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy
  have hcb_q' : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q'.target := fun y hy => by
    rw [hφq'_tgt]; refine ⟨O_q.symm y, hcb_q ?_, O_q.apply_symm_apply y⟩
    rw [Metric.mem_closedBall, dist_zero_right, hOq_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy
  have hφp'_img : φ_p'.symm '' Metric.closedBall (0 : Euc5) r_p = φ_p.symm '' Metric.closedBall (0 : Euc5) r_p := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; rw [hφp'_symm]
      exact ⟨O_p.symm y, by rw [Metric.mem_closedBall, dist_zero_right, hOp_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨O_p y, by rw [Metric.mem_closedBall, dist_zero_right, hOp_norm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy, ?_⟩
      rw [hφp'_symm, O_p.symm_apply_apply]
  have hφq'_img : φ_q'.symm '' Metric.closedBall (0 : Euc5) r_q = φ_q.symm '' Metric.closedBall (0 : Euc5) r_q := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; rw [hφq'_symm]
      exact ⟨O_q.symm y, by rw [Metric.mem_closedBall, dist_zero_right, hOq_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨O_q y, by rw [Metric.mem_closedBall, dist_zero_right, hOq_norm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy, ?_⟩
      rw [hφq'_symm, O_q.symm_apply_apply]
  have hOp_symm_ek : O_p.symm (EuclideanSpace.single k (1 : ℝ)) = v_p := by rw [← hOp_vp, O_p.symm_apply_apply]
  have hOq_symm_ek : O_q.symm (EuclideanSpace.single k (1 : ℝ)) = v_q := by rw [← hOq_vq, O_q.symm_apply_apply]
  have hins_sp : insertCoord k (0, s_p) = s_p • EuclideanSpace.single k (1 : ℝ) := by
    ext i; by_cases hik : i = k; · subst hik; simp [insertCoord_apply_same, EuclideanSpace.single_apply]
    · simp [insertCoord_apply_ne k hik, EuclideanSpace.single_apply, hik]
  have hins_sq : insertCoord k (0, s_q) = s_q • EuclideanSpace.single k (1 : ℝ) := by
    ext i; by_cases hik : i = k; · subst hik; simp [insertCoord_apply_same, EuclideanSpace.single_apply]
    · simp [insertCoord_apply_ne k hik, EuclideanSpace.single_apply, hik]
  have hγp_eq : φ_p'.symm (insertCoord k (0, s_p)) = φ_p.symm (s_p • v_p) := by
    rw [hφp'_symm, hins_sp, map_smul, hOp_symm_ek]
  have hγq_eq : φ_q'.symm (insertCoord k (0, s_q)) = φ_q.symm (s_q • v_q) := by
    rw [hφq'_symm, hins_sq, map_smul, hOq_symm_ek]
  -- Helper: `O_p` preserves `{∀ i < k, y i = 0}` and `O_q` preserves `{∀ i > k, y i = 0}` (via `morseGrad2` eigenspace!)
  have hOp_fix_lt : ∀ y : Euc5, (∀ i : Fin 5, i.1 < k.1 → y i = 0) → ∀ i : Fin 5, i.1 < k.1 → O_p.symm y i = 0 := by
    intro y hy i hi
    have h1 := hOp_mg (O_p.symm y)
    rw [O_p.apply_symm_apply] at h1
    have h2 : O_p (morseGrad2 k.1 (O_p.symm y)) = morseGrad2 k.1 y := h1
    have h3 : morseGrad2 k.1 (O_p.symm y) = O_p.symm (morseGrad2 k.1 y) := by
      rw [← h2, O_p.symm_apply_apply]
    have hmg_y : morseGrad2 k.1 y = (2 : ℝ) • y := by
      ext j; dsimp [morseGrad2, morseGradVec]; by_cases hj : j.1 < k.1; · simp [hj, hy j hj]; · simp [hj]
    rw [hmg_y, map_smul] at h3
    have hi_eq := congrArg (fun u : Euc5 => u i) h3
    dsimp [morseGrad2, morseGradVec] at hi_eq; simp only [hi, ↓reduceIte] at hi_eq
    linarith only [hi_eq]
  have hOp_fix_ge : ∀ y : Euc5, (∀ i : Fin 5, k.1 ≤ i.1 → y i = 0) → ∀ i : Fin 5, k.1 ≤ i.1 → O_p.symm y i = 0 := by
    intro y hy i hi
    have h1 := hOp_mg (O_p.symm y)
    rw [O_p.apply_symm_apply] at h1
    have h3 : morseGrad2 k.1 (O_p.symm y) = O_p.symm (morseGrad2 k.1 y) := by rw [← h1, O_p.symm_apply_apply]
    have hmg_y : morseGrad2 k.1 y = (-2 : ℝ) • y := by
      ext j; dsimp [morseGrad2, morseGradVec]; by_cases hj : j.1 < k.1; · simp [hj]; · simp [hj, hy j (not_lt.mp hj)]
    rw [hmg_y, map_smul] at h3
    have hi_eq := congrArg (fun u : Euc5 => u i) h3
    dsimp [morseGrad2, morseGradVec] at hi_eq; simp only [not_lt.mpr hi, ↓reduceIte] at hi_eq
    linarith only [hi_eq]
  have hOq_fix_gt : ∀ y : Euc5, (∀ i : Fin 5, k.1 < i.1 → y i = 0) → ∀ i : Fin 5, k.1 < i.1 → O_q.symm y i = 0 := by
    intro y hy i hi
    have h1 := hOq_mg (O_q.symm y)
    rw [O_q.apply_symm_apply] at h1
    have h3 : morseGrad2 (k.1 + 1) (O_q.symm y) = O_q.symm (morseGrad2 (k.1 + 1) y) := by rw [← h1, O_q.symm_apply_apply]
    have hmg_y : morseGrad2 (k.1 + 1) y = (-2 : ℝ) • y := by
      ext j; dsimp [morseGrad2, morseGradVec]; by_cases hj : j.1 < k.1 + 1; · simp [hj]; · simp [hj, hy j (by omega)]
    rw [hmg_y, map_smul] at h3
    have hi_eq := congrArg (fun u : Euc5 => u i) h3
    dsimp [morseGrad2, morseGradVec] at hi_eq; simp only [show ¬ (i.1 < k.1 + 1) by omega, ↓reduceIte] at hi_eq
    linarith only [hi_eq]
  have hOq_fix_le : ∀ y : Euc5, (∀ i : Fin 5, i.1 < k.1 + 1 → y i = 0) → ∀ i : Fin 5, i.1 < k.1 + 1 → O_q.symm y i = 0 := by
    intro y hy i hi
    have h1 := hOq_mg (O_q.symm y)
    rw [O_q.apply_symm_apply] at h1
    have h3 : morseGrad2 (k.1 + 1) (O_q.symm y) = O_q.symm (morseGrad2 (k.1 + 1) y) := by rw [← h1, O_q.symm_apply_apply]
    have hmg_y : morseGrad2 (k.1 + 1) y = (2 : ℝ) • y := by
      ext j; dsimp [morseGrad2, morseGradVec]; by_cases hj : j.1 < k.1 + 1; · simp [hj, hy j hj]; · simp [hj]
    rw [hmg_y, map_smul] at h3
    have hi_eq := congrArg (fun u : Euc5 => u i) h3
    dsimp [morseGrad2, morseGradVec] at hi_eq; simp only [hi, ↓reduceIte] at hi_eq
    linarith only [hi_eq]
  exact exists_local_milnor_cancellation_5d hF hW₀_open hKcut₀_cpt hXcut₀_eq hXcut₀_van
    hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp hsp_lt hsq hsq_lt hT₀ hFa_p hFpq_lt hFq_b hX_nn hX_pos
    hφp'_ma hφq'_ma hcb_p' hcb_q' (by rw [hφp'_symm, map_zero, hp_zero]) (by rw [hφq'_symm, map_zero, hq_zero])
    (hφp'_img ▸ hφp_W₀) (hφq'_img ▸ hφq_W₀) (by rw [hφp'_img, hφq'_img]; exact hφpq_disj)
    (fun y hy => by rw [hφp'_symm, hφp_F (O_p.symm y) (by rw [Metric.mem_closedBall, dist_zero_right, hOp_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy), ← hOp_mq (O_p.symm y), O_p.apply_symm_apply])
    (fun y hy => by rw [hφq'_symm, hφq_F (O_q.symm y) (by rw [Metric.mem_closedBall, dist_zero_right, hOq_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy), ← hOq_mq (O_q.symm y), O_q.apply_symm_apply])
    (fun y hy => by
      have hcb1 : O_p.symm y ∈ Metric.closedBall (0 : Euc5) r_p := by rw [Metric.mem_closedBall, dist_zero_right, hOp_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy
      rw [hφp'_cv X.toFun y (hcb_p hcb1), hφp_X _ hcb1, hOp_mg, O_p.apply_symm_apply])
    (fun y hy => by
      have hcb1 : O_q.symm y ∈ Metric.closedBall (0 : Euc5) r_q := by rw [Metric.mem_closedBall, dist_zero_right, hOq_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy
      rw [hφq'_cv X.toFun y (hcb_q hcb1), hφq_X _ hcb1, hOq_mg, O_q.apply_symm_apply])
    (by simpa [hγp_eq] using hγ₀_W₀) (by simpa [hγp_eq, hγq_eq] using hγ₀_end) (by simpa [hγp_eq] using hγ₀_pos)
    (fun P τ L_P r_P hrP hP0 hτ0 hPfd hPhit => htrans P τ L_P r_P hrP hP0 hτ0 hPfd fun w hw => by
      simpa [hφp'_symm, hφq'_symm] using hPhit w hw)
    (fun y hy hu hnot => by
      rw [hφp'_symm]
      refine hSu_p_transit (O_p.symm y) (by rw [Metric.mem_sphere, dist_zero_right, hOp_snorm]; rwa [Metric.mem_sphere, dist_zero_right] at hy)
        (hOp_fix_lt y fun i hi => by
          have := congrArg (fun w : Euc4 => w ⟨i.1, by omega⟩) hu
          have hp : projU4 k (dropCoord k y) ⟨i.1, by omega⟩ = y i := by
            dsimp [projU4, dropCoord]; rw [if_pos hi]; congr 1
            rw [Fin.succAbove_of_castSucc_lt k ⟨i.1, by omega⟩ (by exact hi)]; ext; rfl
          rwa [hp] at this)
        fun hEq => hnot ?_
      have hyEq : y = (3 * r_p / 4) • EuclideanSpace.single k (1 : ℝ) := by
        have := congrArg O_p hEq; rw [O_p.apply_symm_apply, map_smul, hOp_vp] at this; exact this
      rw [hyEq]; exact ⟨by ext j; simp [dropCoord, EuclideanSpace.single_apply, k.succAbove_ne j], by simp [EuclideanSpace.single_apply]; positivity⟩)
    (fun y hy hu hk => by
      rw [hφq'_symm]
      refine hSu_q_transit (O_q.symm y) (by rw [Metric.mem_sphere, dist_zero_right, hOq_snorm]; rwa [Metric.mem_sphere, dist_zero_right] at hy)
        (hOq_fix_le y fun i hi => by
          by_cases hik : i = k
          · exact hik ▸ hk
          · have hilt : i.1 < k.1 := by have := Fin.val_ne_of_ne hik; omega
            have := congrArg (fun w : Euc4 => w ⟨i.1, by omega⟩) hu
            have hp : projU4 k (dropCoord k y) ⟨i.1, by omega⟩ = y i := by
              dsimp [projU4, dropCoord]; rw [if_pos hilt]; congr 1
              rw [Fin.succAbove_of_castSucc_lt k ⟨i.1, by omega⟩ (by exact hilt)]; ext; rfl
            rwa [hp] at this))
    (fun y hy hv hnot => by
      rw [hφq'_symm]
      refine hSs_q_transit (O_q.symm y) (by rw [Metric.mem_sphere, dist_zero_right, hOq_snorm]; rwa [Metric.mem_sphere, dist_zero_right] at hy)
        (hOq_fix_gt y fun i hi => by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt hi).symm
          have hge : k.1 ≤ j.1 := by
            by_contra hlt; push Not at hlt
            have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
            omega
          have := congrArg (fun w : Euc4 => w j) hv
          have hp : projV4 k (dropCoord k y) j = y (k.succAbove j) := by rw [projV4_apply, if_neg (not_lt.mpr hge)]; rfl
          rwa [hp] at this)
        fun hEq => hnot ?_
      have hyEq : y = (3 * r_q / 4) • EuclideanSpace.single k (1 : ℝ) := by
        have := congrArg O_q hEq; rw [O_q.apply_symm_apply, map_smul, hOq_vq] at this; exact this
      rw [hyEq]; exact ⟨by ext j; simp [dropCoord, EuclideanSpace.single_apply, k.succAbove_ne j], by simp [EuclideanSpace.single_apply]; positivity⟩)
    (fun y hy hv hk => by
      rw [hφp'_symm]
      refine hSs_p_transit (O_p.symm y) (by rw [Metric.mem_sphere, dist_zero_right, hOp_snorm]; rwa [Metric.mem_sphere, dist_zero_right] at hy)
        (hOp_fix_ge y fun i hi => by
          by_cases hik : i = k
          · exact hik ▸ hk
          · have higt : k.1 < i.1 := by have := Fin.val_ne_of_ne hik; omega
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
            have hge : k.1 ≤ j.1 := by
              by_contra hlt; push Not at hlt
              have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
              omega
            have := congrArg (fun w : Euc4 => w j) hv
            have hp : projV4 k (dropCoord k y) j = y (k.succAbove j) := by rw [projV4_apply, if_neg (not_lt.mpr hge)]; rfl
            rwa [hp] at this))

end Part4LocalMilnorCancel

/-! ## Part 5 — Simultaneous Locally Finite 5D Milnor Cancellation (`exists_simultaneous_milnor_cancellation_5d`) -/

section Part5SimultaneousMilnorCancel

/-- **Simultaneous Locally Finite 5D Milnor Cancellation (`exists_simultaneous_milnor_cancellation_5d`)**:
Given ANY pairwise-disjoint locally finite family of open isolating neighborhoods `W₀ i` (`i : ι`)
each containing a transverse `(k i, k i + 1)` Morse pair `(p i, q i)` satisfying the hypotheses of
`exists_local_milnor_cancellation_5d`, simultaneously cancels ALL pairs across `ι`, returning globally
`C^∞` `(F_new, X_new)` agreeing with `(F, X)` outside `⋃ i, K_supp i` (`K_supp i ⊆ W₀ i ∩ {a i < F < b i}`),
with `0 < X_new.lieDeriv F_new` and `¬ IsCriticalPt 5 F_new` on ALL of `⋃ i, W₀ i`! -/
theorem exists_simultaneous_milnor_cancellation_5d
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos_global : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    (W₀ K_cut₀ : ι → Set M) (hW₀_open : ∀ i, IsOpen (W₀ i)) (hKcut₀_cpt : ∀ i, IsCompact (K_cut₀ i))
    (hW₀_pw : Pairwise (Disjoint on W₀))
    (hW₀_lf : LocallyFinite W₀)
    (X_cut₀ : ι → SmoothVectorField 5 M)
    (hXcut₀_eq : ∀ i, ∀ x ∈ W₀ i, (X_cut₀ i).toFun x = X.toFun x)
    (hXcut₀_van : ∀ i, ∀ x ∉ K_cut₀ i, (X_cut₀ i).toFun x = 0)
    (Φ₀ : ι → ℝ → M → M)
    (hΦ₀0 : ∀ i x, Φ₀ i 0 x = x)
    (hΦ₀_add : ∀ i s t x, Φ₀ i s (Φ₀ i t x) = Φ₀ i (s + t) x)
    (hΦ₀_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ₀ i)))
    (hΦ₀_curve : ∀ i x, (X_cut₀ i).IsIntegralCurve (fun t => Φ₀ i t x) Set.univ)
    (k : ι → Fin 5) (p q : ι → M) (a b r_p r_q s_p s_q T₀ : ι → ℝ)
    (hrp : ∀ i, 0 < r_p i) (hrq : ∀ i, 0 < r_q i)
    (hsp : ∀ i, 0 < s_p i) (hsp_lt : ∀ i, s_p i < r_p i / 4)
    (hsq : ∀ i, 0 < s_q i) (hsq_lt : ∀ i, s_q i < r_q i / 5)
    (hT₀ : ∀ i, 0 < T₀ i)
    (hFa_p : ∀ i, a i < F (p i) - (r_p i) ^ 2)
    (hFpq_lt : ∀ i, F (p i) + (r_p i) ^ 2 < F (q i) - (r_q i) ^ 2)
    (hFq_b : ∀ i, F (q i) + (r_q i) ^ 2 < b i)
    (hX_pos_loc : ∀ i, ∀ x ∈ W₀ i, x ≠ p i → x ≠ q i → 0 < X.lieDeriv F x)
    (φ_p φ_q : ι → OpenPartialHomeomorph M Euc5)
    (hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : ∀ i, φ_q i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : ∀ i, Metric.closedBall (0 : Euc5) (r_p i) ⊆ (φ_p i).target)
    (hcb_q : ∀ i, Metric.closedBall (0 : Euc5) (r_q i) ⊆ (φ_q i).target)
    (hp_zero : ∀ i, (φ_p i).symm 0 = p i) (hq_zero : ∀ i, (φ_q i).symm 0 = q i)
    (hφp_W₀ : ∀ i, (φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i) ⊆ W₀ i)
    (hφq_W₀ : ∀ i, (φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i) ⊆ W₀ i)
    (hφpq_disj : ∀ i, Disjoint ((φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i))
      ((φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i)))
    (hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), F ((φ_p i).symm y) = F (p i) + morseQuad (k i).1 5 y)
    (hφq_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), F ((φ_q i).symm y) = F (q i) + morseQuad ((k i).1 + 1) 5 y)
    (hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), chartVec (φ_p i) X.toFun y = morseGrad2 (k i).1 y)
    (hφq_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), chartVec (φ_q i) X.toFun y = morseGrad2 ((k i).1 + 1) y)
    (hγ₀_W₀ : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i))) ∈ W₀ i)
    (hγ₀_end : ∀ i, Φ₀ i (T₀ i) ((φ_p i).symm (insertCoord (k i) (0, s_p i))) = (φ_q i).symm (insertCoord (k i) (0, s_q i)))
    (hγ₀_pos : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), 0 < X.lieDeriv F (Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i)))))
    (htrans : ∀ i, ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ i → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ i (τ w) ((φ_p i).symm (insertCoord (k i) (w, s_p i))) = (φ_q i).symm (insertCoord (k i) (P w, s_q i))) →
      ∀ w : Euc4, projU4 (k i) w = 0 → projV4 (k i) (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ b i < F (Φ₀ i T ((φ_p i).symm y)))
    (hSu_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ b i < F (Φ₀ i T ((φ_q i).symm y)))
    (hSs_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ F (Φ₀ i (-T) ((φ_q i).symm y)) < a i)
    (hSs_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ F (Φ₀ i (-T) ((φ_p i).symm y)) < a i) :
    ∃ (F_new : M → ℝ) (X_new : SmoothVectorField 5 M) (K_supp : ι → Set M),
      (∀ i, IsCompact (K_supp i) ∧ K_supp i ⊆ W₀ i ∧ K_supp i ⊆ {x : M | a i < F x ∧ F x < b i}) ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      (∀ x, (∀ i, x ∉ K_supp i) → F_new x = F x) ∧
      (∀ x, (∀ i, x ∉ K_supp i) → X_new.toFun x = X.toFun x) ∧
      (∀ i, ∀ x ∈ W₀ i, 0 < X_new.lieDeriv F_new x) ∧
      (∀ i, ∀ x ∈ W₀ i, ¬ IsCriticalPt 5 F_new x) ∧
      (∀ x : M, 0 ≤ X_new.lieDeriv F_new x) ∧
      (∀ x : M, 0 < X_new.lieDeriv F_new x ↔ ¬ IsCriticalPt 5 F_new x) ∧
      (IsMorse 5 F → IsMorse 5 F_new) := by
  classical
  have hloc := fun i : ι => exists_local_milnor_cancellation_5d hF (hW₀_open i) (hKcut₀_cpt i)
    (hXcut₀_eq i) (hXcut₀_van i) (hΦ₀0 i) (hΦ₀_add i) (hΦ₀_sm i) (hΦ₀_curve i)
    (hrp i) (hrq i) (hsp i) (hsp_lt i) (hsq i) (hsq_lt i) (hT₀ i)
    (hFa_p i) (hFpq_lt i) (hFq_b i) (fun x _ => hX_nn x) (hX_pos_loc i)
    (hφp_ma i) (hφq_ma i) (hcb_p i) (hcb_q i) (hp_zero i) (hq_zero i)
    (hφp_W₀ i) (hφq_W₀ i) (hφpq_disj i) (hφp_F i) (hφq_F i) (hφp_X i) (hφq_X i)
    (hγ₀_W₀ i) (hγ₀_end i) (hγ₀_pos i) (htrans i)
    (hSu_p_transit i) (hSu_q_transit i) (hSs_q_transit i) (hSs_p_transit i)
  choose Fi Xi K_supp hspec using hloc
  have hFi_sm : ∀ i, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (Fi i) := fun i => (hspec i).1
  have hK_cpt : ∀ i, IsCompact (K_supp i) := fun i => (hspec i).2.1
  have hK_W : ∀ i, K_supp i ⊆ W₀ i := fun i => (hspec i).2.2.1
  have hK_ab : ∀ i, K_supp i ⊆ {x : M | a i < F x ∧ F x < b i} := fun i => (hspec i).2.2.2.1
  have hFi_out : ∀ i, ∀ x ∉ K_supp i, Fi i x = F x := fun i => (hspec i).2.2.2.2.1
  have hXi_out : ∀ i, ∀ x ∉ K_supp i, (Xi i).toFun x = X.toFun x := fun i => (hspec i).2.2.2.2.2.1
  have hFi_pos : ∀ i, ∀ x ∈ W₀ i, 0 < (Xi i).lieDeriv (Fi i) x := fun i => (hspec i).2.2.2.2.2.2.1
  have hFi_nc : ∀ i, ∀ x ∈ W₀ i, ¬ IsCriticalPt 5 (Fi i) x := fun i => (hspec i).2.2.2.2.2.2.2.1
  have hXi_nn : ∀ i x, 0 ≤ (Xi i).lieDeriv (Fi i) x := fun i x => (hspec i).2.2.2.2.2.2.2.2.2.1 x (hX_nn x)
  have hXi_pos : ∀ i x, 0 < (Xi i).lieDeriv (Fi i) x ↔ ¬ IsCriticalPt 5 (Fi i) x := fun i x =>
    (hspec i).2.2.2.2.2.2.2.2.2.2.1 x hX_pos_global
  have hFi_morse : ∀ i, IsMorse 5 F → IsMorse 5 (Fi i) := fun i => (hspec i).2.2.2.2.2.2.2.2.2.2.2
  have hK_lf : LocallyFinite K_supp := hW₀_lf.subset hK_W
  have hK_closed : IsClosed (⋃ i, K_supp i) := hK_lf.isClosed_iUnion fun i => (hK_cpt i).isClosed
  let F_new : M → ℝ := fun x => if h : ∃ i, x ∈ W₀ i then Fi h.choose x else F x
  let X_raw : ∀ x : M, TangentSpace (𝓘(ℝ, Euc5)) x := fun x => if h : ∃ i, x ∈ W₀ i then (Xi h.choose).toFun x else X.toFun x
  have hF_W : ∀ i, ∀ x ∈ W₀ i, F_new x = Fi i x := fun i x hx => by
    dsimp [F_new]; have hex : ∃ j, x ∈ W₀ j := ⟨i, hx⟩; rw [dif_pos hex]
    have hij : hex.choose = i := by by_contra hne; exact Set.disjoint_left.mp (hW₀_pw hne) hex.choose_spec hx
    rw [hij]
  have hX_W : ∀ i, ∀ x ∈ W₀ i, X_raw x = (Xi i).toFun x := fun i x hx => by
    dsimp [X_raw]; have hex : ∃ j, x ∈ W₀ j := ⟨i, hx⟩; rw [dif_pos hex]
    have hij : hex.choose = i := by by_contra hne; exact Set.disjoint_left.mp (hW₀_pw hne) hex.choose_spec hx
    rw [hij]
  have hF_out : ∀ x, (∀ i, x ∉ K_supp i) → F_new x = F x := fun x hx => by
    dsimp [F_new]; split_ifs with h; · exact hFi_out h.choose x (hx h.choose); · rfl
  have hX_out : ∀ x, (∀ i, x ∉ K_supp i) → X_raw x = X.toFun x := fun x hx => by
    dsimp [X_raw]; split_ifs with h; · exact hXi_out h.choose x (hx h.choose); · rfl
  have hF_ev_W : ∀ i, ∀ x ∈ W₀ i, F_new =ᶠ[𝓝 x] Fi i := fun i x hx =>
    Filter.eventually_of_mem ((hW₀_open i).mem_nhds hx) fun z hz => hF_W i z hz
  have hF_ev_out : ∀ x, (∀ i, x ∉ K_supp i) → F_new =ᶠ[𝓝 x] F := fun x hx =>
    Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds (by simpa using hx)) fun z hz => hF_out z (by simpa using hz)
  have hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new := fun x => by
    by_cases hex : ∃ i, x ∈ W₀ i
    · rcases hex with ⟨i, hxW⟩; exact (hFi_sm i x).congr_of_eventuallyEq (hF_ev_W i x hxW)
    · exact (hF x).congr_of_eventuallyEq (hF_ev_out x fun i hi => hex ⟨i, hK_W i hi⟩)
  have hX_chart : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, ContDiffOn ℝ ∞ (chartVec e X_raw) e.target := by
    intro e he y hy; refine ContDiffAt.contDiffWithinAt ?_
    let x := e.symm y
    by_cases hex : ∃ i, x ∈ W₀ i
    · rcases hex with ⟨i, hxW⟩
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' W₀ i) := e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW₀_open i)
      refine (((Xi i).smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hy, hxW⟩] with z hz
      dsimp only [chartVec]; rw [hX_W i (e.symm z) hz.2]
    · have hxK : ∀ i, x ∉ K_supp i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (⋃ i, K_supp i)ᶜ) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hK_closed.isOpen_compl
      refine ((X.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hy, by simpa using hxK⟩] with z hz
      dsimp only [chartVec]; rw [hX_out (e.symm z) (by simpa using hz.2)]
  let X_new : SmoothVectorField 5 M := ⟨X_raw, hX_chart⟩
  refine ⟨F_new, X_new, K_supp, fun i => ⟨hK_cpt i, hK_W i, hK_ab i⟩, hF_sm, hF_out, hX_out, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    have hlie : X_new.lieDeriv F_new x = (Xi i).lieDeriv (Fi i) x := by
      unfold SmoothVectorField.lieDeriv; change mfderivReal 5 F_new x (X_raw x) = mfderivReal 5 (Fi i) x ((Xi i).toFun x)
      rw [hX_W i x hx, mfderivReal_congr_of_eventuallyEq (hF_ev_W i x hx)]
    rw [hlie]; exact hFi_pos i x hx
  · intro i x hx
    rw [isCriticalPt_congr_of_eventuallyEq (hF_ev_W i x hx)]; exact hFi_nc i x hx
  · intro x
    by_cases hex : ∃ i, x ∈ W₀ i
    · rcases hex with ⟨i, hxW⟩
      have hlie : X_new.lieDeriv F_new x = (Xi i).lieDeriv (Fi i) x := by
        unfold SmoothVectorField.lieDeriv; change mfderivReal 5 F_new x (X_raw x) = mfderivReal 5 (Fi i) x ((Xi i).toFun x)
        rw [hX_W i x hxW, mfderivReal_congr_of_eventuallyEq (hF_ev_W i x hxW)]
      rw [hlie]; exact hXi_nn i x
    · have hxK : ∀ i, x ∉ K_supp i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hlie : X_new.lieDeriv F_new x = X.lieDeriv F x := by
        unfold SmoothVectorField.lieDeriv; change mfderivReal 5 F_new x (X_raw x) = mfderivReal 5 F x (X.toFun x)
        rw [hX_out x hxK, mfderivReal_congr_of_eventuallyEq (hF_ev_out x hxK)]
      rw [hlie]; exact hX_nn x
  · intro x
    by_cases hex : ∃ i, x ∈ W₀ i
    · rcases hex with ⟨i, hxW⟩
      have hev := hF_ev_W i x hxW
      have hlie : X_new.lieDeriv F_new x = (Xi i).lieDeriv (Fi i) x := by
        unfold SmoothVectorField.lieDeriv; change mfderivReal 5 F_new x (X_raw x) = mfderivReal 5 (Fi i) x ((Xi i).toFun x)
        rw [hX_W i x hxW, mfderivReal_congr_of_eventuallyEq hev]
      rw [hlie, isCriticalPt_congr_of_eventuallyEq hev]; exact hXi_pos i x
    · have hxK : ∀ i, x ∉ K_supp i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hev := hF_ev_out x hxK
      have hlie : X_new.lieDeriv F_new x = X.lieDeriv F x := by
        unfold SmoothVectorField.lieDeriv; change mfderivReal 5 F_new x (X_raw x) = mfderivReal 5 F x (X.toFun x)
        rw [hX_out x hxK, mfderivReal_congr_of_eventuallyEq hev]
      rw [hlie, isCriticalPt_congr_of_eventuallyEq hev]; exact hX_pos_global x
  · intro hFM x _ hxCrit
    by_cases hex : ∃ i, x ∈ W₀ i
    · rcases hex with ⟨i, hxW⟩
      have hev := hF_ev_W i x hxW
      exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
        (hFi_morse i hFM x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hxCrit))
    · have hxK : ∀ i, x ∉ K_supp i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hev := hF_ev_out x hxK
      exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
        (hFM x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hxCrit))

end Part5SimultaneousMilnorCancel

end Poincare4DModern.Outer
