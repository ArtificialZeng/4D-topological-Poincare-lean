import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_CancelLocalPart123

set_option maxSynthPendingDepth 3

noncomputable section


namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc4 := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 4 — Local Milnor Cancellation (`exists_local_milnor_cancellation_5d`) -/

section Part4LocalMilnorCancel

/-- Exact integral curve of `morseGrad2 m` inside a Morse chart `φ` (`closedBall 0 r`), with
coordinatewise exponential law `y_i(t) = e^{-2t} y_i(0)` for `i < m` and `e^{+2t} y_i(0)` for `i ≥ m`. -/
lemma flow_morseGrad2_chart_5d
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
        (2 : ℝ) * (if i.1 < m then -(g t i) else g t i)
      dsimp [g]; split_ifs <;> ring
    exact hcomp.congr_deriv hv_eq
  have hc_cont : ContinuousOn (fun t => φ.symm (g t)) (Set.Icc a b) :=
    φ.continuousOn_symm.comp (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
      fun t ht => hcb (hstay t ht)
  have hc_ic : ∀ {u v : ℝ}, a ≤ u → v ≤ b → X_cut.IsIntegralCurve (fun t => φ.symm (g t)) (Set.Ioo u v) := by
    intro u v hu hv
    refine ⟨hc_cont.mono (by exact fun t ht => ⟨hu.trans ht.1.le, ht.2.le.trans hv⟩), fun t ht e he hmem => ?_⟩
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
      unfold chartVec tangentSpaceCastModel
      change fderiv ℝ (e ∘ φ.symm) (g t)
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm (g t)) (X.toFun (φ.symm (g t)))) =
        mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e (φ.symm (g t)))) (X_cut.toFun (e.symm (e (φ.symm (g t)))))
      rw [e.left_inv hmem, hXcut_eq _ hW]
      have hmf_eq : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ φ.symm) (g t) = fderiv ℝ (e ∘ φ.symm) (g t) :=
        mfderiv_model_eq_fderiv _ _
      rw [← hmf_eq]
      have hd_ef : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ φ.symm) (φ (φ.symm (g t))) := by
        rw [φ.right_inv hgt_tgt]
        exact (htrans_cd.differentiableAt (by simp)).mdifferentiableAt
      have hd_φ : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm (g t)) :=
        ((contMDiffOn_of_mem_maximalAtlas hφ_ma).contMDiffAt
          (φ.open_source.mem_nhds (φ.map_target hgt_tgt))).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) (φ.symm (g t)) hd_ef hd_φ
      rw [φ.right_inv hgt_tgt] at hcomp
      have hev : ((e ∘ φ.symm) ∘ φ) =ᶠ[𝓝 (φ.symm (g t))] e :=
        Filter.eventually_of_mem (φ.open_source.mem_nhds (φ.map_target hgt_tgt)) fun z hz => by
          change e (φ.symm (φ z)) = e z; rw [φ.left_inv hz]
      have heq : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ((e ∘ φ.symm) ∘ φ) (φ.symm (g t)) =
          mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (φ.symm (g t)) := hev.mfderiv_eq
      rw [heq] at hcomp
      exact (congrArg (fun L => L (X.toFun (φ.symm (g t)))) hcomp).symm
    exact hd_comp.congr_deriv hvec
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) b, Φ t (φ.symm y₀) = φ.symm (g t) := by
    rcases eq_or_lt_of_le hb with h0 | hlt
    · intro t ht; have : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1; rw [this, hΦ0, hg0]
    · have hf := flow_eq_of_isIntegralCurve_Icc hΦ0 hΦ_add hΦ_sm hΦ_curve hlt
        (hc_cont.mono (by exact fun t ht => ⟨ha.trans ht.1, ht.2⟩)) (hc_ic ha le_rfl)
        (t_start := 0) (x := φ.symm y₀) (by rw [hΦ0, hg0])
      intro t ht; have := hf t ht; rwa [zero_add, sub_zero] at this
  have hneg : ∀ t ∈ Set.Icc a (0 : ℝ), Φ t (φ.symm y₀) = φ.symm (g t) := by
    rcases eq_or_lt_of_le ha with h0 | hlt
    · intro t ht; have : t = 0 := le_antisymm ht.2 (h0.symm ▸ ht.1); rw [this, hΦ0, hg0]
    · have hf := flow_eq_of_isIntegralCurve_Icc hΦ0 hΦ_add hΦ_sm hΦ_curve hlt
        (hc_cont.mono (by exact fun t ht => ⟨ht.1, ht.2.trans hb⟩)) (hc_ic le_rfl hb) (t_start := 0) (x := φ.symm (g a)) (by rw [hΦ0])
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
lemma install_modelCancelVF_in_chart_5d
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
        erw [map_zero]
        rw [hzero_cast, smul_zero]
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
        unfold X_push SmoothVectorField.pushforwardChart chartVec tangentSpaceCastModel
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
        exact congrArg (χ_M (ψ_ch.symm y) • ·) hval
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
lemma modelCancelVF_box_mod_exit_5d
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
            (hγk_cont.mono (by exact fun u hu => hs1_ab ⟨(by exact hu.1), (by exact hu.2.trans ht.2)⟩)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
          let u₀ : ℝ := sInf S
          have hu₀_mem : u₀ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
          have hu₀_ge : -(1 + 2 * δ_box / 3) ≤ γ u₀ k := hu₀_mem.2
          have hs_lt_u₀ : s < u₀ := lt_of_le_of_ne hu₀_mem.1.1 fun hEq => by linarith only [hEq ▸ hu₀_ge, hlt]
          have hneg_Ioo : ∀ u ∈ Set.Ioo s u₀, γ u k < -(1 + 2 * δ_box / 3) := fun u hu => by
            by_contra hge'; push Not at hge'
            exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hu.1.le, hu.2.le.trans hu₀_mem.1.2⟩, hge'⟩) hu.2
          obtain ⟨m, hm, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => γ u k)
            (fun u => modelCancelVF k δ_box ρ (γ u) k) hs_lt_u₀
            (hγk_cont.mono (by exact fun u hu => hs1_ab ⟨hu.1, hu.2.trans (hu₀_mem.1.2.trans ht.2)⟩))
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
            (hγk_cont.mono (by exact fun u hu => hs1_ab ⟨ht.1.trans (by exact hu.1), (by exact hu.2)⟩)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          let u₀ : ℝ := sSup S
          have hu₀_mem : u₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
          have hu₀_le : γ u₀ k ≤ 1 + 2 * δ_box / 3 := hu₀_mem.2
          have hu₀_lt_s : u₀ < s := lt_of_le_of_ne hu₀_mem.1.2 fun hEq => by linarith only [hEq ▸ hu₀_le, hgt]
          have hpos_Ioo : ∀ u ∈ Set.Ioo u₀ s, 1 + 2 * δ_box / 3 < γ u k := fun u hu => by
            by_contra hle'; push Not at hle'
            exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨hu₀_mem.1.1.trans hu.1.le, hu.2.le⟩, hle'⟩) hu.1
          obtain ⟨m, hm, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => γ u k)
            (fun u => modelCancelVF k δ_box ρ (γ u) k) hu₀_lt_s
            (hγk_cont.mono (by exact fun u hu => hs1_ab ⟨ht.1.trans (hu₀_mem.1.1.trans hu.1), hu.2⟩))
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
lemma exists_cancel_height_from_transiting_5d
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
    · have hinv : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z => (denom z)⁻¹) x :=
        ((contDiffAt_id (𝕜 := ℝ) (x := denom x)).inv (hdenom_pos x hxW).ne').contMDiffAt.comp x hdenom_sm.contMDiffAt
      have hcd : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z => φ_env z / denom z) x := by
        have hmul : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z => φ_env z * (denom z)⁻¹) x :=
          hφenv_sm.contMDiffAt.mul hinv
        exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => div_eq_mul_inv _ _)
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
lemma flow_mono_F_5d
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
lemma flow_eq_of_avoid_Ioo_5d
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
lemma transit_forward_Wu_p_5d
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
                dsimp [y_18]; rw [γqMap_joinLastEuc, show (-2 : ℝ) * -(18 / 100 : ℝ) = 36 / 100 by norm_num]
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
            have hdiff_pos : 0 < s_q ^ 2 * (Real.exp (72 / 100) - Real.exp (64 / 100)) :=
              mul_pos (sq_pos_of_pos hsq) (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
            have hbound := B.hRcap_bounds.2.1
            rw [mul_sub] at hbound hdiff_pos
            linarith only [hK_lo, hmq_le, hbound, hdiff_pos]
          have htstar_gt0 : 0 < t_star := by
            by_contra hle; push Not at hle
            have h1 : D.Φ_str t_star z_S = φ_p.symm (Real.exp (2 * (t_rad + t_star)) • y) := by
              rw [← hzS_eq, D.hΦs_add, add_comm t_star t_rad]
              exact (hflow_p (min 0 (t_rad + t_star)) (min_le_left _ _) _ ⟨min_le_right _ _, by linarith only [hle]⟩).1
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
            rw [hEq_star, h18_eq] at hle
            change F x_hit ≤ F (φ_q.symm y_18) at hle
            linarith only [hle, hFy18_lt]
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
              dsimp [y_18]; rw [γqMap_joinLastEuc, show (-2 : ℝ) * -(18 / 100 : ℝ) = 36 / 100 by norm_num]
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
            calc Φ₀ T_S z_S = Φ₀ ((T_S - t_star) + t_star) z_S := by congr 1; ring
              _ = Φ₀ (T_S - t_star) (Φ₀ t_star z_S) := (hΦ₀_add _ _ _).symm
              _ = Φ₀ (T_S - t_star) (φ_q.symm y_18) := by rw [hΦ0_eq]
              _ = φ_q.symm (Real.exp (-2 * (T_S - t_star)) • y_18) := hfq
          have hcb_TS : Real.exp (-2 * (T_S - t_star)) • y_18 ∈ Metric.closedBall (0 : Euc5) r_q := by
            have := hstay_q (T_S - t_star) ⟨hrem_nn, le_rfl⟩; rwa [hvec_q] at this
          rw [hFTS, hφq_F _ hcb_TS] at hTS_Fb
          have hmq_np : morseQuad (k.1 + 1) 5 (Real.exp (-2 * (T_S - t_star)) • y_18) ≤ 0 := by
            rw [morseQuad_eq_sum_ite]; refine Finset.sum_nonpos fun i _ => ?_
            by_cases hi : i.1 < k.1 + 1
            · simp [hi, sq_nonneg]
            · simp [hi, hy18_V0 i hi]
          nlinarith only [hTS_Fb, hmq_np, hFqb, hrq]
        · -- Case B: `y_p = φ_p.symm (insertCoord k (w_p, s_p))` with `projU4 k w_p ≠ 0`!
          have hcb_wp : insertCoord k (w_p, s_p) ∈ Metric.closedBall (0 : Euc5) r_p := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (norm_insertCoord_le k w_p s_p).trans (by rw [abs_of_pos hsp]; linarith only [(lt_min_iff.mp hwp_sm).1, hsp_lt, hrp])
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
            nlinarith only [hle, hmq_le, (lt_min_iff.mp hwp_sm).2, hsp, hsp_lt, hrp, norm_nonneg w_p]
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
            rw [morseQuad_eq_sum_ite, morseQuad_eq_sum_ite]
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
            rw [hu, hv, morseQuad_eq_sum_ite]; unfold cancelUSq cancelVSq; simp only [Finset.sum_filter]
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
              hΦstr_gq (t - (t_rad + t_hit + t_f)) ⟨by linarith only [c2], by linarith only [c3]⟩]
            have h0 := hΦ0_gq (t - (t_rad + t_hit + t_f)) ⟨by linarith only [c2], by linarith only [c3]⟩
            exact h0.1 ▸ h0.2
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


end Part4LocalMilnorCancel

end Poincare4DModern.Outer
