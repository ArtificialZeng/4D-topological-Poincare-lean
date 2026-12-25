import Submission.P4D.Port436
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.ODE.Gronwall
import Submission.P4D.Poincare4DModern.DiffTop.MilnorCollarTwist5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Manifold Kupka–Smale / Complementary-Dimension Transversality via `C^1`-Small Bump-Translation Flows
(Hirsch *Differential Topology* Ch. 3; Milnor *Lectures on the h-Cobordism Theorem* §§4–5)

This module proves **unconditional complementary-dimension (`m₁ + m₂ = m`) transversality on ANY
smooth Hausdorff `m`-manifold `M`** (in particular, 4D intermediate level manifolds `M_{λ - 1/2}`
of a 5D Morse cobordism, supporting arbitrary open-region localization `Ω ⊆ M` such as wall-trapped
chamber interiors!) via `C^1`-small compactly supported bump-translation diffeomorphisms:

1. **Part 1 — Exact `C^1` Grönwall Derivative Bound for Compactly Supported Smooth Flows**:
   - **`SmoothCompactVF.norm_fderiv_flow_sub_id_le`**: for ANY `V : SmoothCompactVF m` with global
     derivative bound `∀ z, ‖fderiv ℝ V.V z‖ ≤ L` (`0 ≤ L`) and ANY `t ∈ [0, 1]`, proves the sharp
     uniform `C^1` deviation bound
     `‖fderiv ℝ (V.flow t) x - ContinuousLinearMap.id ℝ (Euc m)‖ ≤ Real.exp (L * t) - 1`
     via the variational ODE from `RiemannianGradientFlow.SmoothCompactVF.hasFDerivAt_flow` and
     Grönwall's inequality!
   - **`bumpTranslationVF m u₀ ρ v`**: explicit `SmoothCompactVF m` `u ↦ b(u) • v` supported inside
     `Metric.closedBall u₀ (3 * ρ / 2)`, acting as exact translation `u ↦ u + v` on
     `Metric.closedBall u₀ (ρ / 2)` when `‖v‖ < ρ / 2`, with uniform `C^0` bound `≤ ‖v‖` and
     uniform `C^1` bound `≤ Real.exp (C_b * ‖v‖) - 1` (with `C_b` independent of `v`!).

2. **Part 2 — Multi-Target Complementary-Dimension Sard Transversality & `C^1`-Openness on Compacts**:
   - **`exists_small_translation_transverse_fin`**: for `m₁ + m₂ = m`, finitely many `C^1` maps
     `f₁ : Fin A → Euc m₁ → Euc m` on open `U₁ a` and `f₂ : Fin B → Euc m₂ → Euc m` on open `U₂ b`,
     finds arbitrarily small `v : Euc m` (`‖v‖ < ε`) making `(f₁ a · + v)` simultaneously transverse
     to `f₂ b` across ALL `(a, b)`!
   - **`exists_c1_diffeo_margin_transverse_compact`**: `C^1`-openness of transversality under
     post-composition by a `C^1`-small diffeomorphism `H : Euc m → Euc m` on compact `K₁ × K₂`.

3. **Part 3 — Unconditional Manifold Transversality by Localized `C^∞` Isotopy & Finiteness**:
   - **`IsManifoldTransverseAt`**: chart-invariant complementary-dimension transversality of two
     `C^∞` maps `α : Euc m₁ → M` and `β : Euc m₂ → M` at `(x, y)` (proved chart-independent in
     `isManifoldTransverseAt_iff_chart`!).
   - **`exists_transverse_diffeo_on_manifold`**: on ANY smooth Hausdorff `m`-manifold `M` (`m₁ + m₂ = m`)
     and ANY open set `Ω ⊆ M` containing `⋃ j, β j '' KB j`, constructs a globally `C^∞`
     diffeomorphism `H : M ≃ₜ M` (`ContMDiff ∞ H`, `ContMDiff ∞ H.symm`, supported inside a compact
     subset of `Ω`, smoothly isotopic to `id` via `Φ : ℝ → M → M` fixing `Ωᶜ` pointwise!) such that
     **`H ∘ α i` is manifold-transverse to `β j` at EVERY `(x, y) ∈ KA i × KB j`, for ALL `i, j`!**
   - **`finite_manifold_transverse_intersections`**: deduces that for EVERY `(i, j)`, the intersection
     set `{(x, y) ∈ KA i × KB j | H (α i x) = β j y}` is **FINITE**!

4. **Part 4 — Concrete 4D Non-Vacuity Witness**:
   - Perturbs two coincident (maximally non-transverse!) 2-planes in `ℝ⁴` (`m₁ = m₂ = 2`, `m = 4`)
     via `exists_transverse_diffeo_on_manifold` inside a bounded open ball `Ω` into a genuinely
     transverse configuration with finite intersection!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Filter Function MeasureTheory
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — Exact `C^1` Grönwall Bound for `SmoothCompactVF` & Bump Translations -/

section C1BumpTranslationFlows

/-- **Sharp Uniform `C^1` Grönwall Bound for Compactly Supported Autonomous Smooth Flows**:
For ANY `V : SmoothCompactVF m`, ANY global derivative bound `∀ z, ‖fderiv ℝ V.V z‖ ≤ L` (`0 ≤ L`),
and ANY `t ∈ [0, 1]` and `x : Euc m`,
`‖fderiv ℝ (V.flow t) x - ContinuousLinearMap.id ℝ (Euc m)‖ ≤ Real.exp (L * t) - 1`! -/
theorem SmoothCompactVF.norm_fderiv_flow_sub_id_le {m : ℕ} (V : SmoothCompactVF m)
    {L : ℝ} (hL_nn : 0 ≤ L) (hL : ∀ z : Euc m, ‖fderiv ℝ V.V z‖ ≤ L)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : Euc m) :
    ‖fderiv ℝ (V.flow t) x - ContinuousLinearMap.id ℝ (Euc m)‖ ≤ Real.exp (L * t) - 1 := by
  have hexp_nn : 0 ≤ Real.exp (L * t) - 1 := by
    have : (1 : ℝ) ≤ Real.exp (L * t) := Real.one_le_exp (mul_nonneg hL_nn ht0)
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hexp_nn fun h => ?_
  let T : ℝ := 2
  have hT_pos : 0 < T := by norm_num [T]
  let R : ℝ := Real.exp (V.lipConst * T) + 1
  have hR_gt : Real.exp (V.lipConst * T) < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := lt_trans (Real.exp_pos _) hR_gt
  let colCurve : Fin m → ℝ → Euc m := fun j τ =>
    (eucSplit m m ((V.augVF R hR_pos).flow τ
      ((eucSplit m m).symm (x, EuclideanSpace.single j (1 : ℝ))))).2
  have he_norm : ∀ j : Fin m, ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := fun j => by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
  have hcol_spec : ∀ j : Fin m,
      (∀ τ ∈ Set.Ioo (-T) T, HasDerivAt (colCurve j) (fderiv ℝ V.V (V.flow τ x) (colCurve j τ)) τ) ∧
      colCurve j 0 = EuclideanSpace.single j (1 : ℝ) := fun j => by
    have hs := V.augVF_flow_spec hT_pos.le hR_gt x (EuclideanSpace.single j (1 : ℝ)) (he_norm j)
    exact ⟨hs.2.2.1, hs.2.2.2⟩
  let A : ℝ → Euc m →L[ℝ] Euc m := fun τ => clmFromBasis m (fun j => colCurve j τ)
  have hA_eq : ∀ τ ∈ Set.Icc (0 : ℝ) t, A τ = fderiv ℝ (V.flow τ) x := fun τ hτ => by
    have hτT : |τ| < T := by
      rw [abs_of_nonneg hτ.1]; dsimp [T]; linarith [hτ.2]
    exact (V.hasFDerivAt_flow τ x hτT hR_gt).fderiv.symm
  have hA0 : A 0 h = h := by
    rw [clmFromBasis_apply]
    conv_rhs => rw [euc_eq_sum_single h]
    refine Finset.sum_congr rfl fun j _ => by rw [(hcol_spec j).2]
  let w : ℝ → Euc m := fun τ => A τ h - h
  have hw0 : ‖w 0‖ ≤ 0 := by simp [w, hA0]
  have hw_deriv : ∀ τ ∈ Set.Ioo (-T) T,
      HasDerivAt w (fderiv ℝ V.V (V.flow τ x) (w τ + h)) τ := fun τ hτ => by
    have hsum : (fun s => A s h) = fun s => ∑ j : Fin m, h j • colCurve j s :=
      funext fun s => clmFromBasis_apply m (fun j => colCurve j s) h
    have hdA : HasDerivAt (fun s => A s h) (fderiv ℝ V.V (V.flow τ x) (A τ h)) τ := by
      rw [hsum]
      have hd : HasDerivAt (fun s => ∑ j : Fin m, h j • colCurve j s)
          (∑ j : Fin m, h j • fderiv ℝ V.V (V.flow τ x) (colCurve j τ)) τ :=
        HasDerivAt.fun_sum fun j _ => ((hcol_spec j).1 τ hτ).const_smul (h j)
      convert hd using 1
      rw [clmFromBasis_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul]
    have hsub : w τ + h = A τ h := sub_add_cancel _ _
    rw [hsub]
    simpa [w] using hdA.sub_const h
  have hIcc_sub : Set.Icc (0 : ℝ) t ⊆ Set.Ioo (-T) T := fun τ hτ =>
    ⟨by dsimp [T]; linarith [hτ.1], by dsimp [T]; linarith [hτ.2]⟩
  have hw_cont : ContinuousOn w (Set.Icc 0 t) := fun τ hτ =>
    (hw_deriv τ (hIcc_sub hτ)).continuousAt.continuousWithinAt
  have hw_dwin : ∀ τ ∈ Set.Ico (0 : ℝ) t,
      HasDerivWithinAt w (fderiv ℝ V.V (V.flow τ x) (w τ + h)) (Set.Ici τ) τ := fun τ hτ =>
    (hw_deriv τ (hIcc_sub ⟨hτ.1, hτ.2.le⟩)).hasDerivWithinAt
  have hw_bound : ∀ τ ∈ Set.Ico (0 : ℝ) t,
      ‖fderiv ℝ V.V (V.flow τ x) (w τ + h)‖ ≤ L * ‖w τ‖ + L * ‖h‖ := fun τ _ => by
    calc ‖fderiv ℝ V.V (V.flow τ x) (w τ + h)‖
        ≤ ‖fderiv ℝ V.V (V.flow τ x)‖ * ‖w τ + h‖ := (fderiv ℝ V.V (V.flow τ x)).le_opNorm _
      _ ≤ L * (‖w τ‖ + ‖h‖) :=
          mul_le_mul (hL _) (norm_add_le _ _) (norm_nonneg _) hL_nn
      _ = L * ‖w τ‖ + L * ‖h‖ := mul_add L _ _
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    hw_cont hw_dwin hw0 hw_bound t ⟨ht0, le_rfl⟩
  have hwt : w t = (fderiv ℝ (V.flow t) x - ContinuousLinearMap.id ℝ (Euc m)) h := by
    simp only [w, hA_eq t ⟨ht0, le_rfl⟩, sub_apply, ContinuousLinearMap.id_apply]
  rw [← hwt]
  rcases eq_or_lt_of_le hL_nn with rfl | hL_pos
  · simp only [gronwallBound, zero_mul, Real.exp_zero, sub_self, mul_zero, zero_add] at hgron ⊢
    exact hgron
  · refine hgron.trans ?_
    simp only [gronwallBound, zero_mul, zero_add, sub_zero, hL_pos.ne', ↓reduceIte]
    rw [mul_div_cancel_left₀ _ hL_pos.ne', mul_comm]

/-- Explicit smooth bump function on `Euc m` equal to `1` on `closedBall u₀ ρ` and `0` outside
`ball u₀ (3 * ρ / 2)`. -/
def bumpTransBump {m : ℕ} (u₀ : Euc m) {ρ : ℝ} (hρ : 0 < ρ) : ContDiffBump u₀ where
  rIn := ρ
  rOut := 3 * ρ / 2
  rIn_pos := hρ
  rIn_lt_rOut := by linarith

/-- Explicit compactly supported `C^∞` bump-translation vector field `W(u) := b(u) • v` on `Euc m`. -/
def bumpTranslationVF {m : ℕ} (u₀ : Euc m) {ρ : ℝ} (hρ : 0 < ρ) (v : Euc m) :
    SmoothCompactVF m where
  V := fun u => (bumpTransBump u₀ hρ u) • v
  supp := Metric.closedBall u₀ (3 * ρ / 2)
  isCompact_supp := isCompact_closedBall _ _
  contDiff_V := (bumpTransBump u₀ hρ).contDiff.smul contDiff_const
  vanish_outside := fun u hu => by
    have hnot : u ∉ Metric.ball u₀ (3 * ρ / 2) := fun hb => hu (Metric.ball_subset_closedBall hb)
    have h0 : bumpTransBump u₀ hρ u = 0 :=
      Function.notMem_support.mp fun hs => hnot ((bumpTransBump u₀ hρ).support_eq ▸ hs)
    rw [h0, zero_smul]

/-- Universal derivative bound constant `C_b ≥ 0` for `bumpTransBump u₀ hρ`, completely independent
of the translation vector `v : Euc m`! -/
lemma exists_bumpTransBump_fderiv_bound {m : ℕ} (u₀ : Euc m) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Euc m) (u : Euc m),
      ‖fderiv ℝ (bumpTranslationVF u₀ hρ v).V u‖ ≤ C * ‖v‖ := by
  let b := bumpTransBump u₀ hρ
  have hb_cd : ContDiff ℝ 1 (b : Euc m → ℝ) := b.contDiff (n := 1)
  have hb_fd_cont : Continuous (fderiv ℝ b) :=
    hb_cd.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall u₀ (2 * ρ)).exists_bound_of_continuousOn
    hb_fd_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun v u => ?_⟩
  have hfd_eq : fderiv ℝ (bumpTranslationVF u₀ hρ v).V u = (fderiv ℝ b u).smulRight v := by
    have hb_at : HasFDerivAt (fun z => (b z)) (fderiv ℝ b u) u :=
      (hb_cd.differentiable one_ne_zero u).hasFDerivAt
    exact (hb_at.smul_const v).fderiv
  rw [hfd_eq, ContinuousLinearMap.norm_smulRight_apply]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
  by_cases hu : u ∈ Metric.closedBall u₀ (2 * ρ)
  · exact (hM u hu).trans (le_max_left _ _)
  · have hnot : u ∉ Metric.closedBall u₀ (3 * ρ / 2) := fun h =>
      hu (Metric.closedBall_subset_closedBall (by linarith) h)
    have hev : (b : Euc m → ℝ) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_closedBall (x := u₀) (ε := 3 * ρ / 2)).isOpen_compl.mem_nhds hnot]
        with z hz
      exact Function.notMem_support.mp fun hs =>
        hz (Metric.ball_subset_closedBall (b.support_eq ▸ hs))
    have h0 : fderiv ℝ b u = 0 := ((hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hev).fderiv
    rw [h0, norm_zero]
    exact le_max_right _ _

/-- **Quantitative Properties of `bumpTranslationVF u₀ hρ v`**:
1. Uniform `C^0` bound `‖flow s u - u‖ ≤ |s| * ‖v‖`,
2. Uniform `C^1` bound `‖fderiv ℝ (flow t) u - id‖ ≤ Real.exp (C * ‖v‖ * t) - 1` for `t ∈ [0, 1]`,
3. Fixes `(closedBall u₀ (3 * ρ / 2))ᶜ` pointwise for all `s`,
4. Exact translation `flow s u = u + s • v` on `closedBall u₀ (ρ / 2)` for `s ∈ [0, 1]` whenever
   `‖v‖ < ρ / 2`! -/
theorem bumpTranslationVF_properties {m : ℕ} (u₀ : Euc m) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Euc m),
      let W := bumpTranslationVF u₀ hρ v
      (∀ s u, ‖W.flow s u - u‖ ≤ |s| * ‖v‖) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u,
        ‖fderiv ℝ (W.flow t) u - ContinuousLinearMap.id ℝ (Euc m)‖ ≤
          Real.exp (C * ‖v‖ * t) - 1) ∧
      (∀ s, ∀ u ∉ Metric.closedBall u₀ (3 * ρ / 2), W.flow s u = u) ∧
      (‖v‖ < ρ / 2 → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.closedBall u₀ (ρ / 2),
        W.flow s u = u + s • v) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bumpTransBump_fderiv_bound u₀ hρ
  refine ⟨C, hC_nn, fun v => ?_⟩
  intro W
  have hW_norm : ∀ u : Euc m, ‖W.V u‖ ≤ ‖v‖ := fun u => by
    change ‖bumpTransBump u₀ hρ u • v‖ ≤ ‖v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bumpTransBump u₀ hρ).nonneg]
    exact mul_le_of_le_one_left (norm_nonneg v) (bumpTransBump u₀ hρ).le_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Uniform `C^0` bound via mean value theorem on `τ ↦ W.flow τ u`!
    intro s u
    have hderiv : ∀ τ : ℝ, HasDerivAt (fun r => W.flow r u) (W.V (W.flow τ u)) τ :=
      fun τ => W.flow_hasDerivAt τ u
    have hlip : ∀ τ ∈ Set.Icc (min 0 s) (max 0 s),
        ‖W.V (W.flow τ u)‖ ≤ ‖v‖ := fun τ _ => hW_norm _
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => W.flow r u) (f' := fun r => W.V (W.flow r u))
      (s := Set.Icc (min 0 s) (max 0 s)) (C := ‖v‖)
      (fun τ _ => (hderiv τ).hasDerivWithinAt) hlip (convex_Icc _ _)
      (Set.left_mem_Icc.mpr (min_le_max)) (Set.right_mem_Icc.mpr (min_le_max))
    rcases le_total 0 s with hs | hs
    · have hmin : min 0 s = 0 := min_eq_left hs
      have hmax : max 0 s = s := max_eq_right hs
      rw [hmin, hmax, W.flow_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs] at hmv
      simpa [abs_of_nonneg hs, mul_comm] using hmv
    · have hmin : min 0 s = s := min_eq_right hs
      have hmax : max 0 s = 0 := max_eq_left hs
      rw [hmin, hmax, W.flow_zero, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonpos hs] at hmv
      rw [← norm_neg, neg_sub]
      simpa [abs_of_nonpos hs, mul_comm] using hmv
  · -- (2) Uniform `C^1` bound from `norm_fderiv_flow_sub_id_le`!
    intro t ht u
    exact W.norm_fderiv_flow_sub_id_le (mul_nonneg hC_nn (norm_nonneg v)) (hC v) ht.1 ht.2 u
  · -- (3) Exterior fixed pointwise!
    intro s u hu
    exact W.flow_eq_self_of_not_mem s hu
  · -- (4) Exact translation on `closedBall u₀ (ρ / 2)` for `s ∈ [0, 1]` when `‖v‖ < ρ / 2`!
    intro hv s hs u hu
    let α : ℝ → Euc m := fun τ => u + τ • v
    have hα_ball : ∀ τ ∈ Set.Icc (0 : ℝ) 1, α τ ∈ Metric.closedBall u₀ ρ := fun τ hτ => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖u - u₀‖ ≤ ρ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have h2 : ‖τ • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
        exact mul_le_of_le_one_left (norm_nonneg v) hτ.2
      have hsplit : α τ - u₀ = (u - u₀) + τ • v := by dsimp [α]; abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith)
    have hα_ode : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt α (W.V (α τ)) τ := fun τ hτ => by
      have h1 : bumpTransBump u₀ hρ (α τ) = 1 :=
        (bumpTransBump u₀ hρ).one_of_mem_closedBall (hα_ball τ hτ)
      have hW1 : W.V (α τ) = v := by change bumpTransBump u₀ hρ (α τ) • v = v; rw [h1, one_smul]
      rw [hW1]
      simpa [α] using ((hasDerivAt_id τ).smul_const v).const_add u
    -- Uniqueness on `[0, 1]` via Grönwall on `α τ - W.flow τ u`!
    let δ : ℝ → Euc m := fun τ => α τ - W.flow τ u
    have hδ0 : ‖δ 0‖ ≤ 0 := by simp [δ, α, W.flow_zero]
    have hδ_cont : ContinuousOn δ (Set.Icc 0 1) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn.sub
        (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hδ_dwin : ∀ τ ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt δ (W.V (α τ) - W.V (W.flow τ u)) (Set.Ici τ) τ := fun τ hτ =>
      ((hα_ode τ ⟨hτ.1, hτ.2.le⟩).sub (W.flow_hasDerivAt τ u)).hasDerivWithinAt
    have hδ_bd : ∀ τ ∈ Set.Ico (0 : ℝ) 1,
        ‖W.V (α τ) - W.V (W.flow τ u)‖ ≤ (W.lipConst : ℝ) * ‖δ τ‖ + 0 := fun τ _ => by
      rw [add_zero]
      simpa [dist_eq_norm, δ] using W.lipschitzWith.dist_le_mul (α τ) (W.flow τ u)
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      hδ_cont hδ_dwin hδ0 hδ_bd s hs
    have h0 : δ s = 0 := by
      by_cases hL0 : (W.lipConst : ℝ) = 0 <;> simp [gronwallBound, hL0] at hgron <;> exact hgron
    exact (sub_eq_zero.mp h0).symm

end C1BumpTranslationFlows

/-! ## Part 2 — Multi-Target Sard Transversality & `C^1`-Openness on Compacts (`Euc m`) -/

section EuclideanMultiTransversality

/-- **Multi-Target Complementary-Dimension Sard Transversality in `Euc m`**:
For `m₁ + m₂ = m`, finitely many differentiable maps `f₁ : Fin A → Euc m₁ → Euc m` on open `U₁ a`
and `f₂ : Fin B → Euc m₂ → Euc m` on open `U₂ b`, and ANY `ε > 0`, there exists `v : Euc m`
(`‖v‖ < ε`) making **`fun x => f₁ a x + v` transverse to `f₂ b` SIMULTANEOUSLY for ALL
`a : Fin A`, `b : Fin B`, `x₁ ∈ U₁ a`, `x₂ ∈ U₂ b`**! -/
theorem exists_small_translation_transverse_fin {m₁ m₂ m A B : ℕ} (h : m₁ + m₂ = m)
    {U₁ : Fin A → Set (Euc m₁)} {U₂ : Fin B → Set (Euc m₂)}
    {f₁ : Fin A → Euc m₁ → Euc m} {f₂ : Fin B → Euc m₂ → Euc m}
    (hU₁ : ∀ a, IsOpen (U₁ a)) (hU₂ : ∀ b, IsOpen (U₂ b))
    (hf₁ : ∀ a, DifferentiableOn ℝ (f₁ a) (U₁ a))
    (hf₂ : ∀ b, DifferentiableOn ℝ (f₂ b) (U₂ b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Euc m, ‖v‖ < ε ∧
      ∀ (a : Fin A) (b : Fin B), ∀ x₁ ∈ U₁ a, ∀ x₂ ∈ U₂ b,
        IsTransverseAt (fun x => f₁ a x + v) (f₂ b) x₁ x₂ := by
  let Uab : Fin A × Fin B → Set (Euc m) := fun p => (prodEucEquiv h) '' (U₁ p.1 ×ˢ U₂ p.2)
  let Gab : Fin A × Fin B → Euc m → Euc m := fun p => diffMap h (f₁ p.1) (f₂ p.2)
  let bad : Fin A × Fin B → Set (Euc m) := fun p =>
    Gab p '' {z ∈ Uab p | LinearMap.det (fderiv ℝ (Gab p) z).toLinearMap = 0}
  have hbad_zero : ∀ p : Fin A × Fin B, volume (bad p) = 0 := fun p => by
    have hU_open : IsOpen (Uab p) :=
      (prodEucEquiv h).toHomeomorph.isOpenMap _ ((hU₁ p.1).prod (hU₂ p.2))
    have hG_diff : DifferentiableOn ℝ (Gab p) (Uab p) := by
      intro z hz
      rcases hz with ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩
      have hd₁ : DifferentiableAt ℝ (f₁ p.1) (projLeft h (prodEucEquiv h (x₁, x₂))) := by
        simpa using (hf₁ p.1).differentiableAt ((hU₁ p.1).mem_nhds hx₁)
      have hd₂ : DifferentiableAt ℝ (f₂ p.2) (projRight h (prodEucEquiv h (x₁, x₂))) := by
        simpa using (hf₂ p.2).differentiableAt ((hU₂ p.2).mem_nhds hx₂)
      exact (hasFDerivAt_diffMap h hd₁ hd₂).differentiableAt.differentiableWithinAt
    exact volume_image_critical_eq_zero hU_open hG_diff
  have hunion_zero : volume (⋃ p : Fin A × Fin B, bad p) = 0 :=
    measure_iUnion_null hbad_zero
  have hball_pos : 0 < volume (Metric.ball (0 : Euc m) ε) :=
    Metric.measure_ball_pos volume (0 : Euc m) hε
  have hnot_sub : ¬ (Metric.ball (0 : Euc m) ε ⊆ ⋃ p : Fin A × Fin B, bad p) := fun hsub => by
    have h0 : volume (Metric.ball (0 : Euc m) ε) = 0 := measure_mono_null hsub hunion_zero
    exact hball_pos.ne' h0
  rcases Set.not_subset.mp hnot_sub with ⟨w, hw_ball, hw_not⟩
  refine ⟨-w, ?_, ?_⟩
  · simpa [Metric.mem_ball, dist_zero_right] using hw_ball
  · intro a b x₁ hx₁ x₂ hx₂ heq
    let z : Euc m := prodEucEquiv h (x₁, x₂)
    have hzU : z ∈ Uab (a, b) := ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩
    have hGz : Gab (a, b) z = w := by
      have : f₁ a x₁ - f₂ b x₂ = w := by
        have h1 : f₁ a x₁ + (-w) = f₂ b x₂ := heq
        exact sub_eq_of_eq_add' (by rw [← h1]; abel)
      simpa [Gab, diffMap, z] using this
    have hdet : LinearMap.det (fderiv ℝ (Gab (a, b)) z).toLinearMap ≠ 0 := fun h0 =>
      hw_not (Set.mem_iUnion.mpr ⟨(a, b), ⟨z, ⟨hzU, h0⟩, hGz⟩⟩)
    have hd₁ : DifferentiableAt ℝ (f₁ a) (projLeft h z) := by
      simpa [z] using (hf₁ a).differentiableAt ((hU₁ a).mem_nhds hx₁)
    have hd₂ : DifferentiableAt ℝ (f₂ b) (projRight h z) := by
      simpa [z] using (hf₂ b).differentiableAt ((hU₂ b).mem_nhds hx₂)
    have hspan := (fderiv_diffMap_det_ne_zero_iff h hd₁ hd₂).1 hdet
    have hadd : fderiv ℝ (fun x => f₁ a x + (-w)) x₁ = fderiv ℝ (f₁ a) x₁ := fderiv_add_const (-w)
    simpa [z, hadd] using hspan

private lemma continuous_clm_det (m : ℕ) :
    Continuous (fun L : Euc m →L[ℝ] Euc m => LinearMap.det L.toLinearMap) := by
  have hmat : Continuous (fun L : Euc m →L[ℝ] Euc m =>
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis L.toLinearMap) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hentry : (fun L : Euc m →L[ℝ] Euc m =>
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis L.toLinearMap i j) =
        fun L => (L (EuclideanSpace.single j (1 : ℝ))) i := by
      funext L
      rw [LinearMap.toMatrix_apply]
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    rw [hentry]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single j (1 : ℝ))).continuous)
  have heq : (fun L : Euc m →L[ℝ] Euc m => LinearMap.det L.toLinearMap) =
      fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis L.toLinearMap) := by
    funext L
    exact (LinearMap.det_toMatrix _ L.toLinearMap).symm
  rw [heq]
  exact hmat.matrix_det

/-- **`C^1`-Openness of Complementary-Dimension Transversality on Compact Sets in `Euc m`**:
If `f₁ : Euc m₁ → Euc m` (`C^1` on open `U₁ ⊇ K₁`) and `f₂ : Euc m₂ → Euc m` (`C^1` on open
`U₂ ⊇ K₂`) with `m₁ + m₂ = m` are transverse at every `(x₁, x₂) ∈ K₁ × K₂`, then there exists
`η > 0` such that ANY `C^1` map `g₁` on `U₁` with
`∀ x₁ ∈ K₁, ‖g₁ x₁ - f₁ x₁‖ < η ∧ ‖fderiv ℝ g₁ x₁ - fderiv ℝ f₁ x₁‖ < η`
remains transverse to `f₂` at EVERY `(x₁, x₂) ∈ K₁ × K₂`! -/
theorem exists_c1_margin_transverse_compact {m₁ m₂ m : ℕ} (h : m₁ + m₂ = m)
    {U₁ K₁ : Set (Euc m₁)} {U₂ K₂ : Set (Euc m₂)}
    {f₁ : Euc m₁ → Euc m} {f₂ : Euc m₂ → Euc m}
    (hU₁ : IsOpen U₁) (hK₁ : IsCompact K₁) (hKU₁ : K₁ ⊆ U₁)
    (hU₂ : IsOpen U₂) (hK₂ : IsCompact K₂) (hKU₂ : K₂ ⊆ U₂)
    (hf₁ : ContDiffOn ℝ 1 f₁ U₁) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (htr : ∀ x₁ ∈ K₁, ∀ x₂ ∈ K₂, IsTransverseAt f₁ f₂ x₁ x₂) :
    ∃ η > 0, ∀ (g₁ : Euc m₁ → Euc m),
      (∀ x₁ ∈ K₁, ‖g₁ x₁ - f₁ x₁‖ < η ∧ ‖fderiv ℝ g₁ x₁ - fderiv ℝ f₁ x₁‖ < η) →
      ∀ x₁ ∈ K₁, ∀ x₂ ∈ K₂, IsTransverseAt g₁ f₂ x₁ x₂ := by
  by_contra hno
  push Not at hno
  choose g hg_close x₁ hx₁ x₂ hx₂ hnot using fun k : ℕ =>
    hno (1 / ((k : ℝ) + 1)) (by positivity)
  have hpair_mem : ∀ k : ℕ, (x₁ k, x₂ k) ∈ K₁ ×ˢ K₂ := fun k => ⟨hx₁ k, hx₂ k⟩
  obtain ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, φ, hφ_mono, hφ_tend⟩ :=
    (hK₁.prod hK₂).tendsto_subseq hpair_mem
  have hx₁_tend : Tendsto (fun k => x₁ (φ k)) atTop (𝓝 a₁) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hx₂_tend : Tendsto (fun k => x₂ (φ k)) atTop (𝓝 a₂) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hinv_tend : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hgf_eq : ∀ k : ℕ, g k (x₁ k) = f₂ (x₂ k) ∧
      LinearMap.det (transverseDiffMap h (g k) f₂ (x₁ k) (x₂ k)).toLinearMap = 0 := fun k => by
    have hn := hnot k
    unfold IsTransverseAt at hn
    push Not at hn
    refine ⟨hn.1, ?_⟩
    by_contra hdet
    apply hn.2
    rw [← range_add_comp_proj h, ← det_ne_zero_iff_range_eq_top]
    exact hdet
  -- Limit 1: `f₁ a₁ = f₂ a₂`.
  have hf₁_cont : ContinuousAt f₁ a₁ := hf₁.continuousOn.continuousAt (hU₁.mem_nhds (hKU₁ ha₁))
  have hf₂_cont : ContinuousAt f₂ a₂ := hf₂.continuousOn.continuousAt (hU₂.mem_nhds (hKU₂ ha₂))
  have hf₁_lim : Tendsto (fun k => f₁ (x₁ (φ k))) atTop (𝓝 (f₁ a₁)) := hf₁_cont.tendsto.comp hx₁_tend
  have hf₂_lim : Tendsto (fun k => f₂ (x₂ (φ k))) atTop (𝓝 (f₂ a₂)) := hf₂_cont.tendsto.comp hx₂_tend
  have hdiff_lim : Tendsto (fun k => g (φ k) (x₁ (φ k)) - f₁ (x₁ (φ k))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => (hg_close (φ k) (x₁ (φ k)) (hx₁ (φ k))).1.le) hinv_tend
  have hg_lim : Tendsto (fun k => g (φ k) (x₁ (φ k))) atTop (𝓝 (f₁ a₁)) := by
    have := hdiff_lim.add hf₁_lim
    simpa [sub_add_cancel] using this
  have hg_lim2 : Tendsto (fun k => g (φ k) (x₁ (φ k))) atTop (𝓝 (f₂ a₂)) := by
    refine hf₂_lim.congr fun k => (hgf_eq (φ k)).1.symm
  have heq_a : f₁ a₁ = f₂ a₂ := tendsto_nhds_unique hg_lim hg_lim2
  -- Limit 2: `transverseDiffMap h (g (φ k)) f₂ (x₁ (φ k)) (x₂ (φ k)) → transverseDiffMap h f₁ f₂ a₁ a₂`!
  have hdf₁_cont : ContinuousAt (fderiv ℝ f₁) a₁ :=
    (hf₁.continuousOn_fderiv_of_isOpen hU₁ le_rfl).continuousAt (hU₁.mem_nhds (hKU₁ ha₁))
  have hdf₂_cont : ContinuousAt (fderiv ℝ f₂) a₂ :=
    (hf₂.continuousOn_fderiv_of_isOpen hU₂ le_rfl).continuousAt (hU₂.mem_nhds (hKU₂ ha₂))
  have hdf₁_lim : Tendsto (fun k => fderiv ℝ f₁ (x₁ (φ k))) atTop (𝓝 (fderiv ℝ f₁ a₁)) :=
    hdf₁_cont.tendsto.comp hx₁_tend
  have hdf₂_lim : Tendsto (fun k => fderiv ℝ f₂ (x₂ (φ k))) atTop (𝓝 (fderiv ℝ f₂ a₂)) :=
    hdf₂_cont.tendsto.comp hx₂_tend
  have hdg_diff : Tendsto (fun k => fderiv ℝ (g (φ k)) (x₁ (φ k)) - fderiv ℝ f₁ (x₁ (φ k))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => (hg_close (φ k) (x₁ (φ k)) (hx₁ (φ k))).2.le) hinv_tend
  have hdg_lim : Tendsto (fun k => fderiv ℝ (g (φ k)) (x₁ (φ k))) atTop (𝓝 (fderiv ℝ f₁ a₁)) := by
    have := hdg_diff.add hdf₁_lim
    simpa [sub_add_cancel] using this
  have htd_lim : Tendsto (fun k => transverseDiffMap h (g (φ k)) f₂ (x₁ (φ k)) (x₂ (φ k))) atTop
      (𝓝 (transverseDiffMap h f₁ f₂ a₁ a₂)) := by
    unfold transverseDiffMap
    have hcompL : Continuous (fun A : Euc m₁ →L[ℝ] Euc m => A.comp (projLeft h)) :=
      (ContinuousLinearMap.compL ℝ (Euc m) (Euc m₁) (Euc m)).flip (projLeft h) |>.continuous
    have hcompR : Continuous (fun B : Euc m₂ →L[ℝ] Euc m => B.comp (projRight h)) :=
      (ContinuousLinearMap.compL ℝ (Euc m) (Euc m₂) (Euc m)).flip (projRight h) |>.continuous
    exact (hcompL.continuousAt.tendsto.comp hdg_lim).add (hcompR.continuousAt.tendsto.comp hdf₂_lim)
  have hdet_lim : Tendsto (fun k => LinearMap.det (transverseDiffMap h (g (φ k)) f₂ (x₁ (φ k)) (x₂ (φ k))).toLinearMap)
      atTop (𝓝 (LinearMap.det (transverseDiffMap h f₁ f₂ a₁ a₂).toLinearMap)) :=
    (continuous_clm_det m).continuousAt.tendsto.comp htd_lim
  have hdet_zero_lim : Tendsto (fun k => LinearMap.det (transverseDiffMap h (g (φ k)) f₂ (x₁ (φ k)) (x₂ (φ k))).toLinearMap)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k => (hgf_eq (φ k)).2.symm
  have hdet_a : LinearMap.det (transverseDiffMap h f₁ f₂ a₁ a₂).toLinearMap = 0 :=
    tendsto_nhds_unique hdet_lim hdet_zero_lim
  have htr_a := htr a₁ ha₁ a₂ ha₂ heq_a
  have hdet_ne : LinearMap.det (transverseDiffMap h f₁ f₂ a₁ a₂).toLinearMap ≠ 0 := by
    rw [det_ne_zero_iff_range_eq_top, transverseDiffMap, range_add_comp_proj]
    exact htr_a
  exact hdet_ne hdet_a

end EuclideanMultiTransversality

/-! ## Part 3 — Unconditional Manifold Transversality by Localized `C^∞` Isotopy & Finiteness -/

section ManifoldTransversality

/-- **Chart-Invariant Complementary-Dimension Transversality on ANY Smooth `m`-Manifold `M`**:
Two smooth maps `α : Euc m₁ → M` and `β : Euc m₂ → M` are manifold-transverse at `(x, y)` if
whenever `α x = β y`, in the canonical chart `e := chartAt (Euc m) (α x)` around `α x`, the ranges
of `D(e ∘ α)(x)` and `D(e ∘ β)(y)` span `Euc m`. -/
def IsManifoldTransverseAt (m : ℕ) {m₁ m₂ : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] (α : Euc m₁ → M) (β : Euc m₂ → M)
    (x : Euc m₁) (y : Euc m₂) : Prop :=
  α x = β y →
    let e := chartAt (Euc m) (α x)
    LinearMap.range (fderiv ℝ (e ∘ α) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ β) y).toLinearMap = ⊤

/-- **Chart-Invariance of `IsManifoldTransverseAt`**:
For ANY maximal-atlas chart `e` containing `α x = β y`, `IsManifoldTransverseAt m α β x y` holds iff
`IsTransverseAt (e ∘ α) (e ∘ β) x y` holds! -/
theorem isManifoldTransverseAt_iff_chart {m₁ m₂ m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {α : Euc m₁ → M} {β : Euc m₂ → M} {x : Euc m₁} {y : Euc m₂}
    (hα : ContMDiffAt (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ α x)
    (hβ : ContMDiffAt (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ β y)
    {e : OpenPartialHomeomorph M (Euc m)}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (hx_src : α x ∈ e.source) (hy_src : β y ∈ e.source) :
    IsManifoldTransverseAt m α β x y ↔ IsTransverseAt (e ∘ α) (e ∘ β) x y := by
  let e₀ := chartAt (Euc m) (α x)
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) (α x)
  have htrans : ∀ (e₁ e₂ : OpenPartialHomeomorph M (Euc m)),
      e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M →
      e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M →
      α x ∈ e₁.source → α x ∈ e₂.source → α x = β y →
      LinearMap.range (fderiv ℝ (e₁ ∘ α) x).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e₁ ∘ β) y).toLinearMap = ⊤ →
      LinearMap.range (fderiv ℝ (e₂ ∘ α) x).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e₂ ∘ β) y).toLinearMap = ⊤ := by
    intro e₁ e₂ he₁ he₂ h1 h2 hxy hspan
    have htr_cd : ContDiffAt ℝ ∞ (e₂ ∘ e₁.symm) (e₁ (α x)) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ (e₂ ∘ e₁.symm) (e₁ (α x)) :=
        ((contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt
          (e₂.open_source.mem_nhds (by rwa [e₁.left_inv h1]))).comp (e₁ (α x))
          ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
            (e₁.open_target.mem_nhds (e₁.map_source h1)))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have hinv_cd : ContDiffAt ℝ ∞ (e₁ ∘ e₂.symm) (e₂ (α x)) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ (e₁ ∘ e₂.symm) (e₂ (α x)) :=
        ((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
          (e₁.open_source.mem_nhds (by rwa [e₂.left_inv h2]))).comp (e₂ (α x))
          ((contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt
            (e₂.open_target.mem_nhds (e₂.map_source h2)))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    let L : Euc m →L[ℝ] Euc m := fderiv ℝ (e₂ ∘ e₁.symm) (e₁ (α x))
    let Linv : Euc m →L[ℝ] Euc m := fderiv ℝ (e₁ ∘ e₂.symm) (e₂ (α x))
    have hLLinv : L.comp Linv = ContinuousLinearMap.id ℝ (Euc m) := by
      have hev : (e₂ ∘ e₁.symm) ∘ (e₁ ∘ e₂.symm) =ᶠ[𝓝 (e₂ (α x))] id := by
        have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' e₁.source) :=
          e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target e₁.open_source
        have hmem : e₂ (α x) ∈ e₂.target ∩ e₂.symm ⁻¹' e₁.source :=
          ⟨e₂.map_source h2, by rwa [Set.mem_preimage, e₂.left_inv h2]⟩
        filter_upwards [hopen.mem_nhds hmem] with u hu
        simp only [Function.comp_apply, id_eq]
        rw [e₁.left_inv hu.2, e₂.right_inv hu.1]
      have h1' : HasFDerivAt (e₂ ∘ e₁.symm) L ((e₁ ∘ e₂.symm) (e₂ (α x))) := by
        simpa [Function.comp_apply, e₂.left_inv h2] using (htr_cd.differentiableAt (by simp)).hasFDerivAt
      have h2' : HasFDerivAt (e₁ ∘ e₂.symm) Linv (e₂ (α x)) :=
        (hinv_cd.differentiableAt (by simp)).hasFDerivAt
      have hcomp := (h1'.comp (e₂ (α x)) h2').congr_of_eventuallyEq hev.symm
      exact hcomp.unique (hasFDerivAt_id (e₂ (α x)))
    have hL_surj : Function.Surjective L := fun w => ⟨Linv w, by
      have := DFunLike.congr_fun hLLinv w
      simpa using this⟩
    have hα_cd1 : DifferentiableAt ℝ (e₁ ∘ α) x := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ (e₁ ∘ α) x :=
        ((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds h1)).comp x hα
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hβ_cd1 : DifferentiableAt ℝ (e₁ ∘ β) y := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ (e₁ ∘ β) y :=
        ((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
          (e₁.open_source.mem_nhds (hxy ▸ h1))).comp y hβ
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hfd_α : fderiv ℝ (e₂ ∘ α) x = L.comp (fderiv ℝ (e₁ ∘ α) x) := by
      have hev : (e₂ ∘ α) =ᶠ[𝓝 x] (e₂ ∘ e₁.symm) ∘ (e₁ ∘ α) := by
        filter_upwards [hα.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds h1)] with z hz
        simp only [Function.comp_apply]
        rw [e₁.left_inv hz]
      have hc := ((htr_cd.differentiableAt (by simp)).hasFDerivAt.comp x hα_cd1.hasFDerivAt).congr_of_eventuallyEq hev
      exact hc.fderiv
    have hfd_β : fderiv ℝ (e₂ ∘ β) y = L.comp (fderiv ℝ (e₁ ∘ β) y) := by
      have hev : (e₂ ∘ β) =ᶠ[𝓝 y] (e₂ ∘ e₁.symm) ∘ (e₁ ∘ β) := by
        filter_upwards [hβ.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds (hxy ▸ h1))] with z hz
        simp only [Function.comp_apply]
        rw [e₁.left_inv hz]
      have htr_β : HasFDerivAt (e₂ ∘ e₁.symm) L (e₁ (β y)) := by
        rw [← hxy]; exact (htr_cd.differentiableAt (by simp)).hasFDerivAt
      have hc := (htr_β.comp y hβ_cd1.hasFDerivAt).congr_of_eventuallyEq hev
      exact hc.fderiv
    rw [hfd_α, hfd_β, eq_top_iff]
    intro w _
    obtain ⟨u, rfl⟩ := hL_surj w
    have hu : u ∈ LinearMap.range (fderiv ℝ (e₁ ∘ α) x).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e₁ ∘ β) y).toLinearMap := by rw [hspan]; trivial
    rcases Submodule.mem_sup.mp hu with ⟨u₁, ⟨v₁, rfl⟩, u₂, ⟨v₂, rfl⟩, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
  constructor
  · intro hM hEq
    have hxy : α x = β y := e.injOn hx_src hy_src hEq
    exact htrans e₀ e he₀ he (mem_chart_source (Euc m) (α x)) hx_src hxy (hM hxy)
  · intro hE hxy
    exact htrans e e₀ he he₀ hx_src (mem_chart_source (Euc m) (α x)) hxy (hE (congrArg e hxy))

open Classical in
/-- **Chart-Localized Smooth Bump-Translation Diffeomorphism on ANY Smooth `m`-Manifold `M`**:
Given a maximal-atlas chart `e`, `u₀ : Euc m`, `ρ > 0` with `closedBall u₀ (2 * ρ) ⊆ e.target`,
and any `v : Euc m`, transports `(bumpTranslationVF u₀ hρ v).flow t` into a globally `C^∞` ambient
isotopy `Ψ : ℝ → M → M` fixing `(e.symm '' closedBall u₀ (3 * ρ / 2))ᶜ` pointwise! -/
private def chartBumpFlow {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    (e : OpenPartialHomeomorph M (Euc m))
    (u₀ : Euc m) {ρ : ℝ} (hρ : 0 < ρ) (v : Euc m) : ℝ → M → M :=
  fun t x =>
    if x ∈ e.source then
      if e x ∈ Metric.closedBall u₀ (3 * ρ / 2) then
        e.symm ((bumpTranslationVF u₀ hρ v).flow t (e x))
      else x
    else x

private lemma chartBumpFlow_mem_closedBall {m : ℕ} (u₀ : Euc m) {ρ : ℝ} (hρ : 0 < ρ) (v : Euc m)
    (t : ℝ) {u : Euc m} (hu : u ∈ Metric.closedBall u₀ (3 * ρ / 2)) :
    (bumpTranslationVF u₀ hρ v).flow t u ∈ Metric.closedBall u₀ (3 * ρ / 2) := by
  by_contra hnot
  obtain ⟨_, _, hW_props⟩ := bumpTranslationVF_properties u₀ hρ
  have hback := (hW_props v).2.2.1 (-t) ((bumpTranslationVF u₀ hρ v).flow t u) hnot
  rw [(bumpTranslationVF u₀ hρ v).flow_add, neg_add_cancel, (bumpTranslationVF u₀ hρ v).flow_zero] at hback
  exact hnot (hback ▸ hu)

private lemma chartBumpFlow_props {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {e : OpenPartialHomeomorph M (Euc m)}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (u₀ : Euc m) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall u₀ (2 * ρ) ⊆ e.target) (v : Euc m) :
    let Ψ := chartBumpFlow e u₀ hρ v
    let W := bumpTranslationVF u₀ hρ v
    (∀ x, Ψ 0 x = x) ∧
    (∀ s t x, Ψ s (Ψ t x) = Ψ (s + t) x) ∧
    (∀ t x, x ∉ e.symm '' Metric.closedBall u₀ (3 * ρ / 2) → Ψ t x = x) ∧
    (∀ t, ∀ x ∈ e.source, e x ∈ Metric.ball u₀ (2 * ρ) →
      Ψ t x ∈ e.source ∧ e (Ψ t x) = W.flow t (e x)) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc m))) (𝓘(ℝ, Euc m)) ∞ (Function.uncurry Ψ) := by
  intro Ψ W
  have h32_sub : Metric.closedBall u₀ (3 * ρ / 2) ⊆ Metric.ball u₀ (2 * ρ) :=
    Metric.closedBall_subset_ball (by linarith)
  have h2_sub : Metric.ball u₀ (2 * ρ) ⊆ e.target :=
    Metric.ball_subset_closedBall.trans hball
  obtain ⟨_, _, hW_props⟩ := bumpTranslationVF_properties u₀ hρ
  have hW_fix := (hW_props v).2.2.1
  have hK_cpt : IsCompact (e.symm '' Metric.closedBall u₀ (3 * ρ / 2)) :=
    (isCompact_closedBall u₀ (3 * ρ / 2)).image_of_continuousOn
      (e.continuousOn_symm.mono (h32_sub.trans h2_sub))
  have hΨ_eq_chart : ∀ t, ∀ x ∈ e.source, e x ∈ Metric.ball u₀ (2 * ρ) →
      Ψ t x = e.symm (W.flow t (e x)) := fun t x hx hxb => by
    dsimp only [Ψ, W, chartBumpFlow]
    simp only [hx, ↓reduceIte]
    by_cases hcb : e x ∈ Metric.closedBall u₀ (3 * ρ / 2)
    · simp only [hcb, ↓reduceIte]
    · simp only [hcb, ↓reduceIte]
      rw [hW_fix t (e x) hcb, e.left_inv hx]
  have hΨ_mem_src : ∀ t, ∀ x ∈ e.source, e x ∈ Metric.ball u₀ (2 * ρ) →
      Ψ t x ∈ e.source ∧ e (Ψ t x) = W.flow t (e x) := fun t x hx hxb => by
    rw [hΨ_eq_chart t x hx hxb]
    have htgt : W.flow t (e x) ∈ e.target := by
      by_cases hcb : e x ∈ Metric.closedBall u₀ (3 * ρ / 2)
      · exact (h32_sub.trans h2_sub) (chartBumpFlow_mem_closedBall u₀ hρ v t hcb)
      · rw [hW_fix t (e x) hcb]; exact h2_sub hxb
    exact ⟨e.map_target htgt, e.right_inv htgt⟩
  refine ⟨?_, ?_, ?_, hΨ_mem_src, ?_⟩
  · -- `Ψ 0 x = x`
    intro x
    dsimp only [Ψ, chartBumpFlow]
    by_cases hx : x ∈ e.source
    · by_cases hcb : e x ∈ Metric.closedBall u₀ (3 * ρ / 2)
      · simp only [hx, hcb, ↓reduceIte]
        rw [(bumpTranslationVF u₀ hρ v).flow_zero, e.left_inv hx]
      · simp only [hx, hcb, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
  · -- `Ψ s (Ψ t x) = Ψ (s + t) x`
    intro s t x
    by_cases hx : x ∈ e.source
    · by_cases hcb : e x ∈ Metric.closedBall u₀ (3 * ρ / 2)
      · have h1 : Ψ t x = e.symm (W.flow t (e x)) := by
          dsimp only [Ψ, W, chartBumpFlow]; simp only [hx, hcb, ↓reduceIte]
        have hcb_t : W.flow t (e x) ∈ Metric.closedBall u₀ (3 * ρ / 2) :=
          chartBumpFlow_mem_closedBall u₀ hρ v t hcb
        have htgt_t : W.flow t (e x) ∈ e.target := (h32_sub.trans h2_sub) hcb_t
        have hsrc_t : e.symm (W.flow t (e x)) ∈ e.source := e.map_target htgt_t
        rw [h1]
        dsimp only [Ψ, W, chartBumpFlow] at hcb_t htgt_t hsrc_t ⊢
        simp only [hsrc_t, hx, hcb, ↓reduceIte, e.right_inv htgt_t, hcb_t,
          (bumpTranslationVF u₀ hρ v).flow_add]
      · have h1 : Ψ t x = x := by dsimp only [Ψ, chartBumpFlow]; simp only [hx, hcb, ↓reduceIte]
        rw [h1]; dsimp only [Ψ, chartBumpFlow]; simp only [hx, hcb, ↓reduceIte]
    · have h1 : Ψ t x = x := by dsimp only [Ψ, chartBumpFlow]; simp only [hx, ↓reduceIte]
      rw [h1]; dsimp only [Ψ, chartBumpFlow]; simp only [hx, ↓reduceIte]
  · -- Exterior fixed
    intro t x hxK
    dsimp only [Ψ, chartBumpFlow]
    by_cases hx : x ∈ e.source
    · by_cases hcb : e x ∈ Metric.closedBall u₀ (3 * ρ / 2)
      · exfalso; exact hxK ⟨e x, hcb, e.left_inv hx⟩
      · simp only [hx, hcb, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
  · -- Joint `ContMDiff ∞ (Function.uncurry Ψ)`
    intro ⟨t₀, x₀⟩
    by_cases hxK : x₀ ∈ e.symm '' Metric.closedBall u₀ (3 * ρ / 2)
    · rcases hxK with ⟨u, hu, rfl⟩
      have hu_tgt : u ∈ e.target := (h32_sub.trans h2_sub) hu
      have hx₀_src : e.symm u ∈ e.source := e.map_target hu_tgt
      let U : Set M := e.source ∩ e ⁻¹' Metric.ball u₀ (2 * ρ)
      have hU_open : IsOpen U :=
        e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have hx₀_U : e.symm u ∈ U := ⟨hx₀_src, by rw [Set.mem_preimage, e.right_inv hu_tgt]; exact h32_sub hu⟩
      have hev : Function.uncurry Ψ =ᶠ[𝓝 (t₀, e.symm u)]
          fun p : ℝ × M => e.symm (W.flow p.1 (e p.2)) := by
        filter_upwards [(isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hx₀_U⟩] with p hp
        exact hΨ_eq_chart p.1 p.2 hp.2.1 hp.2.2
      have hW_mem_tgt : W.flow t₀ (e (e.symm u)) ∈ e.target := by
        rw [e.right_inv hu_tgt]
        exact (h32_sub.trans h2_sub) (chartBumpFlow_mem_closedBall u₀ hρ v t₀ hu)
      have hcomp_in : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc m))) (𝓘(ℝ, ℝ × Euc m)) ∞
          (fun p : ℝ × M => (p.1, e p.2)) (t₀, e.symm u) := by
        have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc m))) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => p.1) (t₀, e.symm u) :=
          contMDiffAt_fst
        have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc m))) (𝓘(ℝ, Euc m)) ∞ (fun p : ℝ × M => e p.2) (t₀, e.symm u) :=
          ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx₀_src)).comp
            (t₀, e.symm u) contMDiffAt_snd
        exact h1.prodMk_space h2
      have hflow_md : ContMDiffAt (𝓘(ℝ, ℝ × Euc m)) (𝓘(ℝ, Euc m)) ∞
          (fun q : ℝ × Euc m => W.flow q.1 q.2) (t₀, e (e.symm u)) :=
        W.contDiff_flow_joint.contMDiff.contMDiffAt
      have hmid : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc m))) (𝓘(ℝ, Euc m)) ∞
          (fun p : ℝ × M => W.flow p.1 (e p.2)) (t₀, e.symm u) :=
        hflow_md.comp (t₀, e.symm u) hcomp_in
      have hsymm_md : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e.symm
          (W.flow t₀ (e (e.symm u))) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hW_mem_tgt)
      have hfull : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc m))) (𝓘(ℝ, Euc m)) ∞
          (fun p : ℝ × M => e.symm (W.flow p.1 (e p.2))) (t₀, e.symm u) :=
        hsymm_md.comp (t₀, e.symm u) hmid
      exact hfull.congr_of_eventuallyEq hev
    · have hev : Function.uncurry Ψ =ᶠ[𝓝 (t₀, x₀)] fun p : ℝ × M => p.2 := by
        filter_upwards [(isOpen_univ.prod hK_cpt.isClosed.isOpen_compl).mem_nhds ⟨trivial, hxK⟩]
          with p hp
        dsimp only [Function.uncurry, Ψ, chartBumpFlow]
        split_ifs with hx hcb
        · exfalso; exact hp.2 ⟨e p.2, hcb, e.left_inv hx⟩
        · rfl
        · rfl
      exact contMDiffAt_snd.congr_of_eventuallyEq hev

/-- **`C^1` Preservation of Manifold Transversality Under Small `chartBumpFlow` Composition**:
If `α : Fin A → Euc m₁ → M` is manifold-transverse to `β : Euc m₂ → M` on compact `KA i × D`
inside a single chart `e_prev` (with `m₁ + m₂ = m`), then for ANY target chart `(e, u₀, ρ)`, there
exists `η > 0` such that composing every `α i` with `chartBumpFlow e u₀ hρ v 1` for ANY `‖v‖ < η`
PRESERVES manifold transversality on `KA i × D` for ALL `i : Fin A`! -/
private lemma exists_chartBump_margin_preserve_transverse
    {m₁ m₂ m A : ℕ} (hdim : m₁ + m₂ = m)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {α : Fin A → Euc m₁ → M} {KA UA : Fin A → Set (Euc m₁)}
    (hKA_cpt : ∀ i, IsCompact (KA i)) (hUA_open : ∀ i, IsOpen (UA i)) (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ (α i) (UA i))
    {β : Euc m₂ → M} {D UB : Set (Euc m₂)}
    (hD_cpt : IsCompact D) (hUB_open : IsOpen UB) (hD_sub : D ⊆ UB)
    (hβ_sm : ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ β UB)
    {e_prev : OpenPartialHomeomorph M (Euc m)}
    (he_prev : e_prev ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (hD_src : ∀ y ∈ D, β y ∈ e_prev.source)
    (htr : ∀ (i : Fin A), ∀ x ∈ KA i, ∀ y ∈ D, IsManifoldTransverseAt m (α i) β x y)
    {e : OpenPartialHomeomorph M (Euc m)}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (u₀ : Euc m) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall u₀ (2 * ρ) ⊆ e.target) :
    ∃ η > 0, ∀ v : Euc m, ‖v‖ < η →
      ∀ (i : Fin A), ∀ x ∈ KA i, ∀ y ∈ D,
        IsManifoldTransverseAt m (chartBumpFlow e u₀ hρ v 1 ∘ α i) β x y := by
  classical
  -- Reduce to a single `i : Fin A` and take finite minimum over `Fin A`!
  have hsingle : ∀ i : Fin A, ∃ η > 0, ∀ v : Euc m, ‖v‖ < η →
      ∀ x ∈ KA i, ∀ y ∈ D, IsManifoldTransverseAt m (chartBumpFlow e u₀ hρ v 1 ∘ α i) β x y := by
    intro i
    by_contra hno
    push Not at hno
    choose v hv_norm x hxK y hyD hnot using fun k : ℕ =>
      hno (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, φ, hφ_mono, hφ_tend⟩ :=
      ((hKA_cpt i).prod hD_cpt).tendsto_subseq (x := fun k => (x k, y k)) (fun k => ⟨hxK k, hyD k⟩)
    have hx_tend : Tendsto (fun k => x (φ k)) atTop (𝓝 a) :=
      continuous_fst.continuousAt.tendsto.comp hφ_tend
    have hy_tend : Tendsto (fun k => y (φ k)) atTop (𝓝 b) :=
      continuous_snd.continuousAt.tendsto.comp hφ_tend
    have hv_tend : Tendsto (fun k => v (φ k)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => (hv_norm (φ k)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    have hα_cont : ContinuousAt (α i) a :=
      (hα_sm i).continuousOn.continuousAt ((hUA_open i).mem_nhds (hKA_sub i ha))
    have hβ_cont : ContinuousAt β b :=
      hβ_sm.continuousOn.continuousAt (hUB_open.mem_nhds (hD_sub hb))
    have hα_lim : Tendsto (fun k => α i (x (φ k))) atTop (𝓝 (α i a)) := hα_cont.tendsto.comp hx_tend
    have hβ_lim : Tendsto (fun k => β (y (φ k))) atTop (𝓝 (β b)) := hβ_cont.tendsto.comp hy_tend
    -- Show `chartBumpFlow e u₀ hρ (v (φ k)) 1 (α i (x (φ k))) → α i a`!
    obtain ⟨C, hC_nn, hW_props⟩ := bumpTranslationVF_properties u₀ hρ
    have h32_sub : Metric.closedBall u₀ (3 * ρ / 2) ⊆ Metric.ball u₀ (2 * ρ) :=
      Metric.closedBall_subset_ball (by linarith)
    have h2_sub : Metric.ball u₀ (2 * ρ) ⊆ e.target := Metric.ball_subset_closedBall.trans hball
    have hK_cpt : IsCompact (e.symm '' Metric.closedBall u₀ (3 * ρ / 2)) :=
      (isCompact_closedBall u₀ (3 * ρ / 2)).image_of_continuousOn
        (e.continuousOn_symm.mono (h32_sub.trans h2_sub))
    have hΨ_lim : Tendsto (fun k => chartBumpFlow e u₀ hρ (v (φ k)) 1 (α i (x (φ k))))
        atTop (𝓝 (α i a)) := by
      by_cases haK : α i a ∈ e.symm '' Metric.closedBall u₀ (3 * ρ / 2)
      · rcases haK with ⟨u, hu, hua⟩
        have hu_tgt : u ∈ e.target := (h32_sub.trans h2_sub) hu
        have ha_src : α i a ∈ e.source := hua ▸ e.map_target hu_tgt
        have ha_ball : e (α i a) ∈ Metric.ball u₀ (2 * ρ) := by
          rw [← hua, e.right_inv hu_tgt]; exact h32_sub hu
        let U : Set M := e.source ∩ e ⁻¹' Metric.ball u₀ (2 * ρ)
        have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
        have hev : ∀ᶠ k in atTop, α i (x (φ k)) ∈ U :=
          hα_lim.eventually (hU_open.mem_nhds ⟨ha_src, ha_ball⟩)
        have he_lim : Tendsto (fun k => e (α i (x (φ k)))) atTop (𝓝 (e (α i a))) :=
          (e.continuousOn.continuousAt (e.open_source.mem_nhds ha_src)).tendsto.comp hα_lim
        have hflow_diff : Tendsto (fun k =>
            (bumpTranslationVF u₀ hρ (v (φ k))).flow 1 (e (α i (x (φ k)))) - e (α i (x (φ k))))
            atTop (𝓝 0) :=
          squeeze_zero_norm (fun k => by
            simpa using (hW_props (v (φ k))).1 1 (e (α i (x (φ k))))) (by simpa using hv_tend.norm)
        have hflow_lim : Tendsto (fun k =>
            (bumpTranslationVF u₀ hρ (v (φ k))).flow 1 (e (α i (x (φ k)))))
            atTop (𝓝 (e (α i a))) := by
          have := hflow_diff.add he_lim
          simpa [sub_add_cancel] using this
        have hsymm_lim : Tendsto (fun k =>
            e.symm ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1 (e (α i (x (φ k))))))
            atTop (𝓝 (α i a)) := by
          have h1 := (e.continuousOn_symm.continuousAt
            (e.open_target.mem_nhds (e.map_source ha_src))).tendsto.comp hflow_lim
          rwa [e.left_inv ha_src] at h1
        refine hsymm_lim.congr' ?_
        filter_upwards [hev] with k hk
        have hp := (chartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.2.1 1 _ hk.1 hk.2
        exact (e.left_inv hp.1).symm.trans (congrArg e.symm hp.2) |>.symm
      · have hev : ∀ᶠ k in atTop, α i (x (φ k)) ∉ e.symm '' Metric.closedBall u₀ (3 * ρ / 2) :=
          hα_lim.eventually (hK_cpt.isClosed.isOpen_compl.mem_nhds haK)
        refine hα_lim.congr' ?_
        filter_upwards [hev] with k hk
        exact ((chartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.1 1 _ hk).symm
    -- Each `φ k` has equality `chartBumpFlow ... 1 (α i (x (φ k))) = β (y (φ k))`!
    have heq_k : ∀ k, chartBumpFlow e u₀ hρ (v k) 1 (α i (x k)) = β (y k) := fun k => by
      have hn := hnot k
      unfold IsManifoldTransverseAt at hn
      push Not at hn
      exact hn.1
    have hΨ_lim2 : Tendsto (fun k => chartBumpFlow e u₀ hρ (v (φ k)) 1 (α i (x (φ k))))
        atTop (𝓝 (β b)) := hβ_lim.congr fun k => (heq_k (φ k)).symm
    have hab : α i a = β b := tendsto_nhds_unique hΨ_lim hΨ_lim2
    -- Now work in a single chart containing `α i a = β b`:
    -- Case A: `α i a ∉ e.symm '' closedBall u₀ (3*ρ/2)` → eventually `chartBumpFlow = id` near `α i a`,
    --         so in `e_prev`, `fderiv` equals `fderiv (e_prev ∘ α i)` identically!
    -- Case B: `α i a ∈ e.symm '' closedBall u₀ (3*ρ/2)` → work directly in chart `e`, where
    --         `e ∘ chartBumpFlow 1 ∘ α i = W_k.flow 1 ∘ (e ∘ α i)` and `fderiv W_k.flow 1 → id`!
    have hαa_sm : ContMDiffAt (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ (α i) a :=
      (hα_sm i).contMDiffAt ((hUA_open i).mem_nhds (hKA_sub i ha))
    have hβb_sm : ContMDiffAt (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ β b :=
      hβ_sm.contMDiffAt (hUB_open.mem_nhds (hD_sub hb))
    by_cases haK : α i a ∈ e.symm '' Metric.closedBall u₀ (3 * ρ / 2)
    · -- Case B: work directly in chart `e`!
      rcases haK with ⟨u, hu, hua⟩
      have hu_tgt : u ∈ e.target := (h32_sub.trans h2_sub) hu
      have ha_src : α i a ∈ e.source := hua ▸ e.map_target hu_tgt
      have ha_ball : e (α i a) ∈ Metric.ball u₀ (2 * ρ) := by
        rw [← hua, e.right_inv hu_tgt]; exact h32_sub hu
      have hb_src : β b ∈ e.source := hab ▸ ha_src
      let U : Set M := e.source ∩ e ⁻¹' Metric.ball u₀ (2 * ρ)
      have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have hUx_open : IsOpen (UA i ∩ α i ⁻¹' U) :=
        (hα_sm i).continuousOn.isOpen_inter_preimage (hUA_open i) hU_open
      have hUy_open : IsOpen (UB ∩ β ⁻¹' e.source) :=
        hβ_sm.continuousOn.isOpen_inter_preimage hUB_open e.open_source
      have hev_x : ∀ᶠ k in atTop, x (φ k) ∈ UA i ∩ α i ⁻¹' U :=
        hx_tend.eventually (hUx_open.mem_nhds ⟨hKA_sub i ha, ha_src, ha_ball⟩)
      have hev_y : ∀ᶠ k in atTop, y (φ k) ∈ UB ∩ β ⁻¹' e.source :=
        hy_tend.eventually (hUy_open.mem_nhds ⟨hD_sub hb, hb_src⟩)
      have heα_cd : ContDiffOn ℝ 1 (e ∘ α i) (UA i ∩ α i ⁻¹' U) :=
        (contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas he).comp ((hα_sm i).mono Set.inter_subset_left)
            fun _ hz => (by exact hz.2.1))).of_le (by simp)
      have heβ_cd : ContDiffOn ℝ 1 (e ∘ β) (UB ∩ β ⁻¹' e.source) :=
        (contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas he).comp (hβ_sm.mono Set.inter_subset_left)
            Set.inter_subset_right)).of_le (by simp)
      have hdf1_lim : Tendsto (fun k => fderiv ℝ (e ∘ α i) (x (φ k))) atTop
          (𝓝 (fderiv ℝ (e ∘ α i) a)) :=
        ((heα_cd.continuousOn_fderiv_of_isOpen hUx_open le_rfl).continuousAt
          (hUx_open.mem_nhds ⟨hKA_sub i ha, ha_src, ha_ball⟩)).tendsto.comp hx_tend
      have hdf2_lim : Tendsto (fun k => fderiv ℝ (e ∘ β) (y (φ k))) atTop
          (𝓝 (fderiv ℝ (e ∘ β) b)) :=
        ((heβ_cd.continuousOn_fderiv_of_isOpen hUy_open le_rfl).continuousAt
          (hUy_open.mem_nhds ⟨hD_sub hb, hb_src⟩)).tendsto.comp hy_tend
      have hWfd_lim : Tendsto (fun k =>
          fderiv ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α i (x (φ k)))) -
            ContinuousLinearMap.id ℝ (Euc m)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k => Real.exp (C * ‖v (φ k)‖) - 1) (fun k => ?_) ?_
        · simpa [mul_one] using (hW_props (v (φ k))).2.1 1 ⟨zero_le_one, le_rfl⟩ (e (α i (x (φ k))))
        · have hcont_exp : Continuous (fun z : Euc m => Real.exp (C * ‖z‖) - 1) :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).sub continuous_const
          have hexp := hcont_exp.continuousAt.tendsto.comp hv_tend
          simpa [Function.comp_def] using hexp
      have hWfd_id : Tendsto (fun k =>
          fderiv ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α i (x (φ k))))) atTop
          (𝓝 (ContinuousLinearMap.id ℝ (Euc m))) := by
        have := hWfd_lim.add (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ (Euc m)))
        simpa [sub_add_cancel] using this
      -- Eventually `fderiv (e ∘ Ψ_k 1 ∘ α i) (x (φ k)) = (fderiv W_k.flow 1 ...) ∘ (fderiv (e ∘ α i) ...)`!
      have hfd_comp_ev : ∀ᶠ k in atTop,
          fderiv ℝ (e ∘ chartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α i) (x (φ k)) =
            (fderiv ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α i (x (φ k))))).comp
              (fderiv ℝ (e ∘ α i) (x (φ k))) := by
        filter_upwards [hev_x] with k hxk
        have hev_z : (e ∘ chartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α i) =ᶠ[𝓝 (x (φ k))]
            ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) ∘ (e ∘ α i) := by
          filter_upwards [hUx_open.mem_nhds hxk] with z hz
          exact (chartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.2.1 1 (α i z) hz.2.1 hz.2.2 |>.2
        have h1 : DifferentiableAt ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α i (x (φ k)))) :=
          ((bumpTranslationVF u₀ hρ (v (φ k))).contDiff_flow 1).differentiable (by simp) _
        have h2 : DifferentiableAt ℝ (e ∘ α i) (x (φ k)) :=
          (heα_cd.contDiffAt (hUx_open.mem_nhds hxk)).differentiableAt one_ne_zero
        exact ((h1.hasFDerivAt.comp (x (φ k)) h2.hasFDerivAt).congr_of_eventuallyEq hev_z).fderiv
      have hcomp_lim : Tendsto (fun k => fderiv ℝ (e ∘ chartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α i) (x (φ k)))
          atTop (𝓝 (fderiv ℝ (e ∘ α i) a)) := by
        have hbil : Continuous (fun p : (Euc m →L[ℝ] Euc m) × (Euc m₁ →L[ℝ] Euc m) => p.1.comp p.2) :=
          (ContinuousLinearMap.compL ℝ (Euc m₁) (Euc m) (Euc m)).isBoundedBilinearMap.continuous
        have hprod := hbil.continuousAt.tendsto.comp (hWfd_id.prodMk_nhds hdf1_lim)
        simp only [ContinuousLinearMap.id_comp] at hprod
        exact hprod.congr' (hfd_comp_ev.mono fun k hk => hk.symm)
      -- Determinant of `transverseDiffMap` is eventually `0` (contradicting transversality at `(a, b)`)!
      have hdet_ev : ∀ᶠ k in atTop,
          LinearMap.det (transverseDiffMap hdim
            (e ∘ chartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α i) (e ∘ β) (x (φ k)) (y (φ k))).toLinearMap = 0 := by
        filter_upwards [hev_x, hev_y] with k hxk hyk
        have hΨ_sm : ContMDiffAt (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞
            (chartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α i) (x (φ k)) := by
          have h1 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞
              (chartBumpFlow e u₀ hρ (v (φ k)) 1) (α i (x (φ k))) :=
            ((chartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.2.2.comp
              ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id)).contMDiffAt
          exact h1.comp (x (φ k)) ((hα_sm i).contMDiffAt ((hUA_open i).mem_nhds hxk.1))
        have hβ_at : ContMDiffAt (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ β (y (φ k)) :=
          hβ_sm.contMDiffAt (hUB_open.mem_nhds hyk.1)
        have hΨ_src : chartBumpFlow e u₀ hρ (v (φ k)) 1 (α i (x (φ k))) ∈ e.source :=
          ((chartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.2.1 1 _ hxk.2.1 hxk.2.2).1
        have hnt_e : ¬ IsTransverseAt (e ∘ chartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α i) (e ∘ β)
            (x (φ k)) (y (φ k)) := by
          rw [← isManifoldTransverseAt_iff_chart hΨ_sm hβ_at he hΨ_src hyk.2]
          exact hnot (φ k)
        unfold IsTransverseAt at hnt_e
        push Not at hnt_e
        by_contra hdet
        apply hnt_e.2
        rw [← range_add_comp_proj hdim, ← det_ne_zero_iff_range_eq_top]
        exact hdet
      have htd_lim : Tendsto (fun k => transverseDiffMap hdim
            (e ∘ chartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α i) (e ∘ β) (x (φ k)) (y (φ k))) atTop
          (𝓝 (transverseDiffMap hdim (e ∘ α i) (e ∘ β) a b)) := by
        unfold transverseDiffMap
        have hcompL : Continuous (fun A : Euc m₁ →L[ℝ] Euc m => A.comp (projLeft hdim)) :=
          ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m₁) (Euc m)).flip (projLeft hdim)).continuous
        have hcompR : Continuous (fun B : Euc m₂ →L[ℝ] Euc m => B.comp (projRight hdim)) :=
          ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m₂) (Euc m)).flip (projRight hdim)).continuous
        exact (hcompL.continuousAt.tendsto.comp hcomp_lim).add (hcompR.continuousAt.tendsto.comp hdf2_lim)
      have hdet_a : LinearMap.det (transverseDiffMap hdim (e ∘ α i) (e ∘ β) a b).toLinearMap = 0 :=
        tendsto_nhds_unique ((continuous_clm_det m).continuousAt.tendsto.comp htd_lim)
          (tendsto_const_nhds.congr' (hdet_ev.mono fun _ hk => hk.symm))
      have htr_e : IsTransverseAt (e ∘ α i) (e ∘ β) a b :=
        (isManifoldTransverseAt_iff_chart hαa_sm hβb_sm he ha_src hb_src).mp (htr i a ha b hb)
      have hdet_ne : LinearMap.det (transverseDiffMap hdim (e ∘ α i) (e ∘ β) a b).toLinearMap ≠ 0 := by
        rw [det_ne_zero_iff_range_eq_top, transverseDiffMap, range_add_comp_proj]
        exact htr_e (congrArg e hab)
      exact hdet_ne hdet_a
    · -- Case A: `α i a ∉ e.symm '' closedBall u₀ (3 * ρ / 2)` → eventually `chartBumpFlow = id`!
      have hb_src : β b ∈ e_prev.source := hD_src b hb
      have ha_src : α i a ∈ e_prev.source := hab.symm ▸ hb_src
      let U_out : Set M := e_prev.source ∩ (e.symm '' Metric.closedBall u₀ (3 * ρ / 2))ᶜ
      have hUout_open : IsOpen U_out := e_prev.open_source.inter hK_cpt.isClosed.isOpen_compl
      have hUx_open : IsOpen (UA i ∩ α i ⁻¹' U_out) :=
        (hα_sm i).continuousOn.isOpen_inter_preimage (hUA_open i) hUout_open
      have hUy_open : IsOpen (UB ∩ β ⁻¹' e_prev.source) :=
        hβ_sm.continuousOn.isOpen_inter_preimage hUB_open e_prev.open_source
      have hev_x : ∀ᶠ k in atTop, x (φ k) ∈ UA i ∩ α i ⁻¹' U_out :=
        hx_tend.eventually (hUx_open.mem_nhds ⟨hKA_sub i ha, ha_src, haK⟩)
      have hev_y : ∀ᶠ k in atTop, y (φ k) ∈ UB ∩ β ⁻¹' e_prev.source :=
        hy_tend.eventually (hUy_open.mem_nhds ⟨hD_sub hb, hb_src⟩)
      have heα_cd : ContDiffOn ℝ 1 (e_prev ∘ α i) (UA i ∩ α i ⁻¹' U_out) :=
        (contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas he_prev).comp ((hα_sm i).mono Set.inter_subset_left)
            fun _ hz => (by exact hz.2.1))).of_le (by simp)
      have heβ_cd : ContDiffOn ℝ 1 (e_prev ∘ β) (UB ∩ β ⁻¹' e_prev.source) :=
        (contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas he_prev).comp (hβ_sm.mono Set.inter_subset_left)
            Set.inter_subset_right)).of_le (by simp)
      have hdf1_lim : Tendsto (fun k => fderiv ℝ (e_prev ∘ α i) (x (φ k))) atTop
          (𝓝 (fderiv ℝ (e_prev ∘ α i) a)) :=
        ((heα_cd.continuousOn_fderiv_of_isOpen hUx_open le_rfl).continuousAt
          (hUx_open.mem_nhds ⟨hKA_sub i ha, ha_src, haK⟩)).tendsto.comp hx_tend
      have hdf2_lim : Tendsto (fun k => fderiv ℝ (e_prev ∘ β) (y (φ k))) atTop
          (𝓝 (fderiv ℝ (e_prev ∘ β) b)) :=
        ((heβ_cd.continuousOn_fderiv_of_isOpen hUy_open le_rfl).continuousAt
          (hUy_open.mem_nhds ⟨hD_sub hb, hb_src⟩)).tendsto.comp hy_tend
      have hdet_ev : ∀ᶠ k in atTop,
          LinearMap.det (transverseDiffMap hdim (e_prev ∘ α i) (e_prev ∘ β) (x (φ k)) (y (φ k))).toLinearMap = 0 := by
        filter_upwards [hev_x, hev_y] with k hxk hyk
        have hev_eq : (chartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α i) =ᶠ[𝓝 (x (φ k))] α i := by
          filter_upwards [hUx_open.mem_nhds hxk] with z hz
          exact (chartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.1 1 (α i z) hz.2.2
        have hΨ_sm : ContMDiffAt (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞
            (chartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α i) (x (φ k)) :=
          ((hα_sm i).contMDiffAt ((hUA_open i).mem_nhds hxk.1)).congr_of_eventuallyEq hev_eq
        have hβ_at : ContMDiffAt (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ β (y (φ k)) :=
          hβ_sm.contMDiffAt (hUB_open.mem_nhds hyk.1)
        have hΨ_val : chartBumpFlow e u₀ hρ (v (φ k)) 1 (α i (x (φ k))) = α i (x (φ k)) :=
          hev_eq.self_of_nhds
        have hnt_ep : ¬ IsTransverseAt (e_prev ∘ chartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α i) (e_prev ∘ β)
            (x (φ k)) (y (φ k)) := by
          rw [← isManifoldTransverseAt_iff_chart hΨ_sm hβ_at he_prev
            (by simpa [Function.comp_apply, hΨ_val] using hxk.2.1) hyk.2]
          exact hnot (φ k)
        have hfd_eq : fderiv ℝ (e_prev ∘ chartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α i) (x (φ k)) =
            fderiv ℝ (e_prev ∘ α i) (x (φ k)) :=
          Filter.EventuallyEq.fderiv_eq (hev_eq.mono fun _ hz => congrArg e_prev hz)
        unfold IsTransverseAt at hnt_ep
        push Not at hnt_ep
        by_contra hdet
        apply hnt_ep.2
        rw [hfd_eq, ← range_add_comp_proj hdim, ← det_ne_zero_iff_range_eq_top]
        exact hdet
      have htd_lim : Tendsto (fun k => transverseDiffMap hdim
            (e_prev ∘ α i) (e_prev ∘ β) (x (φ k)) (y (φ k))) atTop
          (𝓝 (transverseDiffMap hdim (e_prev ∘ α i) (e_prev ∘ β) a b)) := by
        unfold transverseDiffMap
        have hcompL : Continuous (fun A : Euc m₁ →L[ℝ] Euc m => A.comp (projLeft hdim)) :=
          ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m₁) (Euc m)).flip (projLeft hdim)).continuous
        have hcompR : Continuous (fun B : Euc m₂ →L[ℝ] Euc m => B.comp (projRight hdim)) :=
          ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m₂) (Euc m)).flip (projRight hdim)).continuous
        exact (hcompL.continuousAt.tendsto.comp hdf1_lim).add (hcompR.continuousAt.tendsto.comp hdf2_lim)
      have hdet_a : LinearMap.det (transverseDiffMap hdim (e_prev ∘ α i) (e_prev ∘ β) a b).toLinearMap = 0 :=
        tendsto_nhds_unique ((continuous_clm_det m).continuousAt.tendsto.comp htd_lim)
          (tendsto_const_nhds.congr' (hdet_ev.mono fun _ hk => hk.symm))
      have htr_e : IsTransverseAt (e_prev ∘ α i) (e_prev ∘ β) a b :=
        (isManifoldTransverseAt_iff_chart hαa_sm hβb_sm he_prev ha_src hb_src).mp (htr i a ha b hb)
      have hdet_ne : LinearMap.det (transverseDiffMap hdim (e_prev ∘ α i) (e_prev ∘ β) a b).toLinearMap ≠ 0 := by
        rw [det_ne_zero_iff_range_eq_top, transverseDiffMap, range_add_comp_proj]
        exact htr_e (congrArg e_prev hab)
      exact hdet_ne hdet_a
  choose η_i hη_pos hη_spec using hsingle
  -- Finite positive minimum over `Fin A`!
  rcases Nat.eq_zero_or_pos A with rfl | hA_pos
  · exact ⟨1, zero_lt_one, fun _ _ i => Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin A)).Nonempty :=
      ⟨⟨0, hA_pos⟩, Finset.mem_univ _⟩
    let η := (Finset.univ : Finset (Fin A)).inf' hne η_i
    have hηp : 0 < η := (Finset.lt_inf'_iff hne).mpr fun i _ => hη_pos i
    exact ⟨η, hηp, fun v hv i => hη_spec i v (lt_of_lt_of_le hv (Finset.inf'_le _ (Finset.mem_univ i)))⟩

/-- **UNCONDITIONAL MANIFOLD KUPKA–SMALE / COMPLEMENTARY-DIMENSION TRANSVERSALITY THEOREM**:
On ANY smooth Hausdorff `m`-manifold `M` (`m₁ + m₂ = m`), given finitely many `C^∞` maps
`α : Fin A → Euc m₁ → M` on compact `KA i ⊆ UA i` and `β : Fin B → Euc m₂ → M` on compact
`KB j ⊆ UB j`, and ANY open subset `Ω ⊆ M` containing `⋃ j, β j '' KB j` (for example, an open
wall-trapped chamber interior or an `< ε`-controlled open neighborhood!), there exist a compact
subset `K_supp ⊆ Ω` and a globally `C^∞` ambient diffeomorphism `H : M ≃ₜ M` smoothly isotopic to
`id` via `Φ : ℝ → M → M` such that:
1. `ContMDiff ∞ H` and `ContMDiff ∞ H.symm`,
2. `∀ x ∉ K_supp, H x = x` (hence `∀ x ∉ Ω, H x = x`),
3. `Φ 0 = id`, `Φ 1 = H`, `ContMDiff ∞ (Function.uncurry Φ)`, and `∀ t, ∀ x ∉ K_supp, Φ t x = x`,
4. **EVERY `H ∘ α i` is manifold-transverse to EVERY `β j` at EVERY `(x, y) ∈ KA i × KB j`!** -/
theorem exists_transverse_diffeo_on_manifold {m₁ m₂ m A B : ℕ} (hdim : m₁ + m₂ = m)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {α : Fin A → Euc m₁ → M} {KA UA : Fin A → Set (Euc m₁)}
    (hKA_cpt : ∀ i, IsCompact (KA i)) (hUA_open : ∀ i, IsOpen (UA i)) (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ (α i) (UA i))
    {β : Fin B → Euc m₂ → M} {KB UB : Fin B → Set (Euc m₂)}
    (hKB_cpt : ∀ j, IsCompact (KB j)) (hUB_open : ∀ j, IsOpen (UB j)) (hKB_sub : ∀ j, KB j ⊆ UB j)
    (hβ_sm : ∀ j, ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ (β j) (UB j))
    {Ω : Set M} (hΩ_open : IsOpen Ω)
    (hKB_Ω : ∀ j, β j '' KB j ⊆ Ω) :
    ∃ (K_supp : Set M) (H : M ≃ₜ M) (Φ : ℝ → M → M),
      IsCompact K_supp ∧ K_supp ⊆ Ω ∧
      ContMDiff (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H ∧
      ContMDiff (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H.symm ∧
      (∀ x ∉ K_supp, H x = x) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ x, Φ 1 x = H x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc m))) (𝓘(ℝ, Euc m)) ∞ (Function.uncurry Φ) ∧
      (∀ t, ∀ x ∉ K_supp, Φ t x = x) ∧
      (∀ (i : Fin A) (j : Fin B), ∀ x ∈ KA i, ∀ y ∈ KB j,
        IsManifoldTransverseAt m (H ∘ α i) (β j) x y) := by
  classical
  -- Step 1: Cover each compact `KB j` by finitely many chart balls inside `Ω`!
  have hloc_cov : ∀ (j : Fin B) (y : Euc m₂), y ∈ KB j →
      ∃ (e : OpenPartialHomeomorph M (Euc m)) (u₀ : Euc m) (ρ r_y : ℝ),
        0 < ρ ∧ 0 < r_y ∧
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M ∧
        Metric.closedBall u₀ (2 * ρ) ⊆ e.target ∧
        e.symm '' Metric.closedBall u₀ (2 * ρ) ⊆ Ω ∧
        Metric.closedBall y r_y ⊆ UB j ∧
        (∀ y' ∈ Metric.closedBall y r_y,
          β j y' ∈ e.source ∧ dist (e (β j y')) u₀ ≤ ρ / 4) := by
    intro j y hy
    have hyU : y ∈ UB j := hKB_sub j hy
    let e := chartAt (Euc m) (β j y)
    have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) (β j y)
    have hsrc : β j y ∈ e.source := mem_chart_source (Euc m) (β j y)
    let u₀ : Euc m := e (β j y)
    have hO_tgt : IsOpen (e.target ∩ e.symm ⁻¹' Ω) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hΩ_open
    have hu₀_O : u₀ ∈ e.target ∩ e.symm ⁻¹' Ω :=
      ⟨e.map_source hsrc, by simpa [u₀, e.left_inv hsrc] using hKB_Ω j ⟨y, hy, rfl⟩⟩
    obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ := Metric.isOpen_iff.mp hO_tgt u₀ hu₀_O
    let ρ : ℝ := ρ₂ / 3
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hcb_O : Metric.closedBall u₀ (2 * ρ) ⊆ e.target ∩ e.symm ⁻¹' Ω :=
      (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hρ₂_sub
    let V_y : Set (Euc m₂) := UB j ∩ β j ⁻¹' (e.source ∩ e ⁻¹' Metric.ball u₀ (ρ / 4))
    have hVy_open : IsOpen V_y :=
      (hβ_sm j).continuousOn.isOpen_inter_preimage (hUB_open j)
        (e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball)
    have hy_Vy : y ∈ V_y := ⟨hyU, hsrc, by simpa [u₀] using Metric.mem_ball_self (x := u₀) (by linarith : 0 < ρ / 4)⟩
    obtain ⟨r_b, hrb_pos, hrb_sub⟩ := Metric.isOpen_iff.mp hVy_open y hy_Vy
    let r_y : ℝ := r_b / 2
    have hcb_y : Metric.closedBall y r_y ⊆ V_y :=
      (Metric.closedBall_subset_ball (half_lt_self hrb_pos)).trans hrb_sub
    refine ⟨e, u₀, ρ, r_y, hρ_pos, half_pos hrb_pos, he_max,
      hcb_O.trans Set.inter_subset_left, ?_, hcb_y.trans Set.inter_subset_left, fun y' hy' => ?_⟩
    · rintro _ ⟨u, hu, rfl⟩; exact (hcb_O hu).2
    · exact ⟨(hcb_y hy').2.1, le_of_lt (Metric.mem_ball.mp (hcb_y hy').2.2)⟩
  have hfin_j : ∀ j : Fin B,
      ∃ (N_j : ℕ) (e_j : Fin N_j → OpenPartialHomeomorph M (Euc m))
        (u₀_j : Fin N_j → Euc m) (ρ_j : Fin N_j → ℝ) (D_j : Fin N_j → Set (Euc m₂)),
        (∀ l, 0 < ρ_j l) ∧
        (∀ l, IsCompact (D_j l)) ∧
        (∀ l, D_j l ⊆ UB j) ∧
        KB j ⊆ (⋃ l : Fin N_j, D_j l) ∧
        (∀ l, e_j l ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M) ∧
        (∀ l, Metric.closedBall (u₀_j l) (2 * ρ_j l) ⊆ (e_j l).target) ∧
        (∀ l, (e_j l).symm '' Metric.closedBall (u₀_j l) (2 * ρ_j l) ⊆ Ω) ∧
        (∀ l, ∀ y' ∈ D_j l, β j y' ∈ (e_j l).source ∧ dist ((e_j l) (β j y')) (u₀_j l) ≤ ρ_j l / 4) := by
    intro j
    have hex : ∀ y : KB j, ∃ e u₀ ρ r_y,
        0 < ρ ∧ 0 < r_y ∧ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M ∧
        Metric.closedBall u₀ (2 * ρ) ⊆ e.target ∧
        e.symm '' Metric.closedBall u₀ (2 * ρ) ⊆ Ω ∧
        Metric.closedBall y.1 r_y ⊆ UB j ∧
        (∀ y' ∈ Metric.closedBall y.1 r_y, β j y' ∈ e.source ∧ dist (e (β j y')) u₀ ≤ ρ / 4) :=
      fun y => hloc_cov j y.1 y.2
    choose e_y u₀_y ρ_y r_y hρ_y hr_y he_y hball_y hΩ_y hsub_y hmap_y using hex
    have hcov : KB j ⊆ ⋃ y : KB j, Metric.ball y.1 (r_y y) := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_y ⟨y, hy⟩)⟩
    obtain ⟨S_j, hSj_cov⟩ := (hKB_cpt j).elim_finite_subcover
      (fun y : KB j => Metric.ball y.1 (r_y y)) (fun _ => Metric.isOpen_ball) hcov
    let eS := S_j.equivFin
    let pick : Fin S_j.card → KB j := fun l => (eS.symm l).1
    refine ⟨S_j.card, fun l => e_y (pick l), fun l => u₀_y (pick l), fun l => ρ_y (pick l),
      fun l => Metric.closedBall (pick l).1 (r_y (pick l)),
      fun l => hρ_y (pick l), fun _ => isCompact_closedBall _ _, fun l => hsub_y (pick l),
      ?_, fun l => he_y (pick l), fun l => hball_y (pick l), fun l => hΩ_y (pick l),
      fun l => hmap_y (pick l)⟩
    intro y hy
    rcases Set.mem_iUnion₂.mp (hSj_cov hy) with ⟨y₀, hy₀S, hy_ball⟩
    refine Set.mem_iUnion.mpr ⟨eS ⟨y₀, hy₀S⟩, ?_⟩
    have hp : pick (eS ⟨y₀, hy₀S⟩) = y₀ := by simp [pick]
    rw [hp]; exact Metric.ball_subset_closedBall hy_ball
  choose N_j e_j u₀_j ρ_j D_j hρ_j hD_cpt_j hD_sub_j hKB_cov_j he_j hball_j hΩ_j hmap_j using hfin_j
  -- Flatten `Σ j : Fin B, Fin (N_j j)` into `Fin N`!
  let idxEquiv := Fintype.equivFin (Σ j : Fin B, Fin (N_j j))
  let N : ℕ := Fintype.card (Σ j : Fin B, Fin (N_j j))
  let jOf : Fin N → Fin B := fun k => (idxEquiv.symm k).1
  let lOf : (k : Fin N) → Fin (N_j (jOf k)) := fun k => (idxEquiv.symm k).2
  let e_k : Fin N → OpenPartialHomeomorph M (Euc m) := fun k => e_j (jOf k) (lOf k)
  let u₀_k : Fin N → Euc m := fun k => u₀_j (jOf k) (lOf k)
  let ρ_k : Fin N → ℝ := fun k => ρ_j (jOf k) (lOf k)
  let D_k : Fin N → Set (Euc m₂) := fun k => D_j (jOf k) (lOf k)
  have hρk_pos : ∀ k, 0 < ρ_k k := fun k => hρ_j (jOf k) (lOf k)
  have hDk_cpt : ∀ k, IsCompact (D_k k) := fun k => hD_cpt_j (jOf k) (lOf k)
  have hDk_sub : ∀ k, D_k k ⊆ UB (jOf k) := fun k => hD_sub_j (jOf k) (lOf k)
  have hek_max : ∀ k, e_k k ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M := fun k => he_j (jOf k) (lOf k)
  have hball_k : ∀ k, Metric.closedBall (u₀_k k) (2 * ρ_k k) ⊆ (e_k k).target := fun k => hball_j (jOf k) (lOf k)
  have hΩ_k : ∀ k, (e_k k).symm '' Metric.closedBall (u₀_k k) (2 * ρ_k k) ⊆ Ω := fun k => hΩ_j (jOf k) (lOf k)
  have hmap_k : ∀ k, ∀ y ∈ D_k k, β (jOf k) y ∈ (e_k k).source ∧ dist ((e_k k) (β (jOf k) y)) (u₀_k k) ≤ ρ_k k / 4 :=
    fun k => hmap_j (jOf k) (lOf k)
  -- Step 2: Finite induction over `step = 0, 1, ..., N`!
  have hind : ∀ step : ℕ, step ≤ N →
      ∃ (K_s : Set M) (H : M ≃ₜ M) (Φ : ℝ → M → M),
        IsCompact K_s ∧ K_s ⊆ Ω ∧
        ContMDiff (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H ∧
        ContMDiff (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H.symm ∧
        (∀ x ∉ K_s, H x = x) ∧
        (∀ x, Φ 0 x = x) ∧
        (∀ x, Φ 1 x = H x) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc m))) (𝓘(ℝ, Euc m)) ∞ (Function.uncurry Φ) ∧
        (∀ t, ∀ x ∉ K_s, Φ t x = x) ∧
        (∀ k : Fin N, k.1 < step → ∀ (i : Fin A), ∀ x ∈ KA i, ∀ y ∈ D_k k,
          IsManifoldTransverseAt m (H ∘ α i) (β (jOf k)) x y) := by
    intro step
    induction step with
    | zero =>
      intro _
      exact ⟨∅, Homeomorph.refl M, fun _ x => x, isCompact_empty, empty_subset _,
        contMDiff_id, contMDiff_id, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
        contMDiff_snd, fun _ _ _ => rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ s ih =>
      intro hsN
      obtain ⟨K_s, H_s, Φ_s, hKs_cpt, hKs_Ω, hHs_sm, hHss_sm, hHs_fix, hΦs0, hΦs1, hΦs_sm,
        hΦs_fix, htr_prev⟩ := ih (Nat.le_of_succ_le hsN)
      let k : Fin N := ⟨s, hsN⟩
      let α_s : Fin A → Euc m₁ → M := fun i => H_s ∘ α i
      have hαs_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ (α_s i) (UA i) := fun i =>
        hHs_sm.comp_contMDiffOn (hα_sm i)
      -- Margin `η_prev > 0` preserving transversality on ALL previous pieces `l.1 < s`!
      have hmargin_prev : ∃ η > 0, ∀ v : Euc m, ‖v‖ < η →
          ∀ l : Fin N, l.1 < s → ∀ i : Fin A, ∀ x ∈ KA i, ∀ y ∈ D_k l,
            IsManifoldTransverseAt m (chartBumpFlow (e_k k) (u₀_k k) (hρk_pos k) v 1 ∘ α_s i)
              (β (jOf l)) x y := by
        have hstep_l : ∀ l : Fin s, ∃ η > 0, ∀ v : Euc m, ‖v‖ < η →
            ∀ i : Fin A, ∀ x ∈ KA i, ∀ y ∈ D_k ⟨l.1, lt_trans l.2 hsN⟩,
              IsManifoldTransverseAt m (chartBumpFlow (e_k k) (u₀_k k) (hρk_pos k) v 1 ∘ α_s i)
                (β (jOf ⟨l.1, lt_trans l.2 hsN⟩)) x y := fun l =>
          exists_chartBump_margin_preserve_transverse hdim hKA_cpt hUA_open hKA_sub hαs_sm
            (hDk_cpt ⟨l.1, lt_trans l.2 hsN⟩) (hUB_open _) (hDk_sub ⟨l.1, lt_trans l.2 hsN⟩)
            (hβ_sm _) (hek_max ⟨l.1, lt_trans l.2 hsN⟩)
            (fun y hy => (hmap_k ⟨l.1, lt_trans l.2 hsN⟩ y hy).1)
            (htr_prev ⟨l.1, lt_trans l.2 hsN⟩ l.2)
            (hek_max k) (u₀_k k) (hρk_pos k) (hball_k k)
        choose η_l hηl_pos hηl_spec using hstep_l
        rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · exact ⟨1, zero_lt_one, fun _ _ l hl => absurd hl (Nat.not_lt_zero _)⟩
        · have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩
          let η := (Finset.univ : Finset (Fin s)).inf' hne η_l
          have hηp : 0 < η := (Finset.lt_inf'_iff hne).mpr fun l _ => hηl_pos l
          refine ⟨η, hηp, fun v hv l hl => ?_⟩
          let l' : Fin s := ⟨l.1, hl⟩
          exact hηl_spec l' v (lt_of_lt_of_le hv (Finset.inf'_le _ (Finset.mem_univ l')))
      obtain ⟨η_prev, hηp_pos, hηp_spec⟩ := hmargin_prev
      -- Apply multi-target Sard transversality inside chart `e_k k` with `ε = min η_prev (ρ_k k / 8)`!
      let ε_k : ℝ := min η_prev (ρ_k k / 8)
      have hεk_pos : 0 < ε_k := lt_min hηp_pos (by linarith [hρk_pos k])
      let U₁_i : Fin A → Set (Euc m₁) := fun i =>
        UA i ∩ α_s i ⁻¹' ((e_k k).source ∩ (e_k k) ⁻¹' Metric.ball (u₀_k k) (ρ_k k / 2))
      have hU₁_open : ∀ i, IsOpen (U₁_i i) := fun i =>
        (hαs_sm i).continuousOn.isOpen_inter_preimage (hUA_open i)
          ((e_k k).continuousOn.isOpen_inter_preimage (e_k k).open_source Metric.isOpen_ball)
      let U₂_k : Set (Euc m₂) :=
        UB (jOf k) ∩ β (jOf k) ⁻¹' ((e_k k).source ∩ (e_k k) ⁻¹' Metric.ball (u₀_k k) (ρ_k k / 2))
      have hU₂_open : IsOpen U₂_k :=
        (hβ_sm (jOf k)).continuousOn.isOpen_inter_preimage (hUB_open (jOf k))
          ((e_k k).continuousOn.isOpen_inter_preimage (e_k k).open_source Metric.isOpen_ball)
      have hf₁_diff : ∀ i, DifferentiableOn ℝ (e_k k ∘ α_s i) (U₁_i i) := fun i =>
        (contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (hek_max k)).comp
            ((hαs_sm i).mono Set.inter_subset_left) fun _ hz => (by exact hz.2.1))).differentiableOn (by simp)
      have hf₂_diff : DifferentiableOn ℝ (e_k k ∘ β (jOf k)) U₂_k :=
        (contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (hek_max k)).comp
            ((hβ_sm (jOf k)).mono Set.inter_subset_left) fun _ hz => (by exact hz.2.1))).differentiableOn (by simp)
      obtain ⟨v, hv_norm, hv_tr⟩ := exists_small_translation_transverse_fin hdim hU₁_open
        (fun _ : Fin 1 => hU₂_open) hf₁_diff (fun _ : Fin 1 => hf₂_diff) hεk_pos
      have hv_prev : ‖v‖ < η_prev := lt_of_lt_of_le hv_norm (min_le_left _ _)
      have hv_rho8 : ‖v‖ < ρ_k k / 8 := lt_of_lt_of_le hv_norm (min_le_right _ _)
      have hv_rho2 : ‖v‖ < ρ_k k / 2 := by linarith [hρk_pos k]
      -- Assemble `Ψ_k := chartBumpFlow (e_k k) (u₀_k k) (hρk_pos k) v` and compose with `H_s`!
      let Ψ_k := chartBumpFlow (e_k k) (u₀_k k) (hρk_pos k) v
      have hΨ_p := chartBumpFlow_props (hek_max k) (u₀_k k) (hρk_pos k) (hball_k k) v
      have hΨ0 : ∀ x, Ψ_k 0 x = x := hΨ_p.1
      have hΨadd : ∀ s t x, Ψ_k s (Ψ_k t x) = Ψ_k (s + t) x := hΨ_p.2.1
      have hΨfix : ∀ t x, x ∉ (e_k k).symm '' Metric.closedBall (u₀_k k) (3 * ρ_k k / 2) →
          Ψ_k t x = x := hΨ_p.2.2.1
      have hΨchart : ∀ t, ∀ x ∈ (e_k k).source, (e_k k) x ∈ Metric.ball (u₀_k k) (2 * ρ_k k) →
          Ψ_k t x ∈ (e_k k).source ∧ (e_k k) (Ψ_k t x) = (bumpTranslationVF (u₀_k k) (hρk_pos k) v).flow t ((e_k k) x) :=
        hΨ_p.2.2.2.1
      have hΨsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc m))) (𝓘(ℝ, Euc m)) ∞ (Function.uncurry Ψ_k) :=
        hΨ_p.2.2.2.2
      have hΨ_time_sm : ∀ t, ContMDiff (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ (Ψ_k t) := fun t =>
        hΨsm.comp (contMDiff_const.prodMk contMDiff_id)
      let L_k : M ≃ₜ M :=
        { toFun := Ψ_k 1
          invFun := Ψ_k (-1)
          left_inv := fun x => by rw [hΨadd, neg_add_cancel, hΨ0]
          right_inv := fun x => by rw [hΨadd, add_neg_cancel, hΨ0]
          continuous_toFun := (hΨ_time_sm 1).continuous
          continuous_invFun := (hΨ_time_sm (-1)).continuous }
      let H_next : M ≃ₜ M := H_s.trans L_k
      let K_k : Set M := (e_k k).symm '' Metric.closedBall (u₀_k k) (3 * ρ_k k / 2)
      have hKk_cpt : IsCompact K_k :=
        (isCompact_closedBall (u₀_k k) (3 * ρ_k k / 2)).image_of_continuousOn
          ((e_k k).continuousOn_symm.mono
            ((Metric.closedBall_subset_closedBall (by linarith [hρk_pos k])).trans (hball_k k)))
      have hKk_Ω : K_k ⊆ Ω :=
        (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]))).trans (hΩ_k k)
      -- Smooth isotopy `Φ_next t x := Ψ_k (smoothTransition t) (Φ_s t x)`!
      let Φ_next : ℝ → M → M := fun t x => Ψ_k (Real.smoothTransition t) (Φ_s t x)
      refine ⟨K_s ∪ K_k, H_next, Φ_next, hKs_cpt.union hKk_cpt, Set.union_subset hKs_Ω hKk_Ω,
        (hΨ_time_sm 1).comp hHs_sm, hHss_sm.comp (hΨ_time_sm (-1)), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- `∀ x ∉ K_s ∪ K_k, H_next x = x`
        intro x hx
        have hx1 : x ∉ K_s := fun h => hx (Or.inl h)
        have hx2 : x ∉ K_k := fun h => hx (Or.inr h)
        change Ψ_k 1 (H_s x) = x
        rw [hHs_fix x hx1, hΨfix 1 x hx2]
      · -- `Φ_next 0 x = x`
        intro x
        simp only [Φ_next, Real.smoothTransition.zero_of_nonpos le_rfl, hΦs0, hΨ0]
      · -- `Φ_next 1 x = H_next x`
        intro x
        simp only [Φ_next, Real.smoothTransition.one_of_one_le le_rfl, hΦs1]
        rfl
      · -- Joint smoothness of `Φ_next`
        have htr_md : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc m))) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => Real.smoothTransition p.1) :=
          Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
        exact hΨsm.comp (htr_md.prodMk hΦs_sm)
      · -- `∀ t, ∀ x ∉ K_s ∪ K_k, Φ_next t x = x`
        intro t x hx
        have hx1 : x ∉ K_s := fun h => hx (Or.inl h)
        have hx2 : x ∉ K_k := fun h => hx (Or.inr h)
        dsimp only [Φ_next]
        rw [hΦs_fix t x hx1, hΨfix _ x hx2]
      · -- Transversality for ALL `l.1 < s + 1`!
        intro l hl i x hxK y hyD
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | heq
        · exact hηp_spec v hv_prev l hlt i x hxK y hyD
        · -- New piece `l = k`!
          have hlk : l = k := Fin.ext heq
          subst hlk
          -- Suppose `H_next (α i x) = β (jOf k) y`. Show `x ∈ U₁_i i` where `Ψ_k 1` is EXACT `+ v`!
          intro hEq
          have hy_map := hmap_k k y hyD
          have hy_ball : (e_k k) (β (jOf k) y) ∈ Metric.ball (u₀_k k) (ρ_k k / 2) := by
            rw [Metric.mem_ball]; linarith [hy_map.2, hρk_pos k]
          have hy_U2 : y ∈ U₂_k := ⟨hDk_sub k hyD, hy_map.1, hy_ball⟩
          -- Prove `α_s i x ∈ (e_k k).source` and `e_k k (α_s i x) ∈ ball (u₀_k k) (ρ_k k / 2)`!
          have hαsx_src : α_s i x ∈ (e_k k).source ∧
              (e_k k) (α_s i x) ∈ Metric.ball (u₀_k k) (ρ_k k / 2) := by
            -- `α_s i x = Ψ_k (-1) (β (jOf k) y)`!
            have hinv_eq : α_s i x = Ψ_k (-1) (β (jOf k) y) := by
              have h1 := congrArg (Ψ_k (-1)) hEq
              change Ψ_k (-1) (Ψ_k 1 (α_s i x)) = Ψ_k (-1) (β (jOf k) y) at h1
              rwa [hΨadd, neg_add_cancel, hΨ0] at h1
            have hy_ball2 : (e_k k) (β (jOf k) y) ∈ Metric.ball (u₀_k k) (2 * ρ_k k) := by
              rw [Metric.mem_ball]; linarith [hy_map.2, hρk_pos k]
            have hback := hΨchart (-1) (β (jOf k) y) hy_map.1 hy_ball2
            rw [← hinv_eq] at hback
            obtain ⟨_, _, hW_p⟩ := bumpTranslationVF_properties (u₀_k k) (hρk_pos k)
            have hdist_move : ‖(bumpTranslationVF (u₀_k k) (hρk_pos k) v).flow (-1) ((e_k k) (β (jOf k) y)) -
                (e_k k) (β (jOf k) y)‖ ≤ ‖v‖ := by
              simpa using (hW_p v).1 (-1) ((e_k k) (β (jOf k) y))
            refine ⟨hback.1, ?_⟩
            rw [hback.2, Metric.mem_ball]
            calc dist ((bumpTranslationVF (u₀_k k) (hρk_pos k) v).flow (-1) ((e_k k) (β (jOf k) y))) (u₀_k k)
                ≤ dist ((bumpTranslationVF (u₀_k k) (hρk_pos k) v).flow (-1) ((e_k k) (β (jOf k) y)))
                    ((e_k k) (β (jOf k) y)) + dist ((e_k k) (β (jOf k) y)) (u₀_k k) := dist_triangle _ _ _
              _ ≤ ‖v‖ + ρ_k k / 4 := add_le_add (by simpa [dist_eq_norm] using hdist_move) hy_map.2
              _ < ρ_k k / 2 := by linarith
          have hx_U1 : x ∈ U₁_i i := ⟨hKA_sub i hxK, hαsx_src.1, hαsx_src.2⟩
          -- On `U₁_i i`, `e_k k ∘ H_next ∘ α i = (e_k k ∘ α_s i) + v` IDENTICALLY!
          have hev_tr : (e_k k ∘ (H_next ∘ α i)) =ᶠ[𝓝 x] fun z => (e_k k ∘ α_s i) z + v := by
            filter_upwards [(hU₁_open i).mem_nhds hx_U1] with z hz
            have h1 := (hΨchart 1 (α_s i z) hz.2.1
              (Metric.ball_subset_ball (by linarith [hρk_pos k]) hz.2.2)).2
            obtain ⟨_, _, hW_p⟩ := bumpTranslationVF_properties (u₀_k k) (hρk_pos k)
            have h2 := (hW_p v).2.2.2 hv_rho2 1 ⟨zero_le_one, le_rfl⟩ ((e_k k) (α_s i z))
              (Metric.ball_subset_closedBall hz.2.2)
            simpa [H_next, L_k, α_s, one_smul] using h1.trans h2
          -- Transport transversality from chart `e_k k` back to `IsManifoldTransverseAt`!
          have hHn_sm : ContMDiffAt (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ (H_next ∘ α i) x :=
            ((hΨ_time_sm 1).comp hHs_sm).contMDiffAt.comp x
              ((hα_sm i).contMDiffAt ((hUA_open i).mem_nhds (hKA_sub i hxK)))
          have hβ_at : ContMDiffAt (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ (β (jOf k)) y :=
            (hβ_sm (jOf k)).contMDiffAt ((hUB_open (jOf k)).mem_nhds (hDk_sub k hyD))
          have hHn_src : (H_next ∘ α i) x ∈ (e_k k).source := hEq.symm ▸ hy_map.1
          have htr_chart : IsTransverseAt (e_k k ∘ (H_next ∘ α i)) (e_k k ∘ β (jOf k)) x y := by
            intro hEq_e
            have hEq_tr : (e_k k ∘ α_s i) x + v = (e_k k ∘ β (jOf k)) y :=
              hev_tr.self_of_nhds.symm.trans hEq_e
            have hspan := hv_tr i 0 x hx_U1 y hy_U2 hEq_tr
            rwa [hev_tr.fderiv_eq]
          exact ((isManifoldTransverseAt_iff_chart hHn_sm hβ_at (hek_max k) hHn_src hy_map.1).mpr htr_chart) hEq
  -- Step 3: Extract `step = N` and cover ALL `(j, y ∈ KB j)`!
  obtain ⟨K_s, H, Φ, hKs_cpt, hKs_Ω, hHs_sm, hHss_sm, hHs_fix, hΦ0, hΦ1, hΦ_sm, hΦ_fix, htr_all⟩ :=
    hind N le_rfl
  refine ⟨K_s, H, Φ, hKs_cpt, hKs_Ω, hHs_sm, hHss_sm, hHs_fix, hΦ0, hΦ1, hΦ_sm, hΦ_fix, ?_⟩
  intro i j x hx y hy
  rcases Set.mem_iUnion.mp (hKB_cov_j j hy) with ⟨l, hl⟩
  let k : Fin N := idxEquiv ⟨j, l⟩
  have hk_eq : idxEquiv.symm k = ⟨j, l⟩ := idxEquiv.symm_apply_apply ⟨j, l⟩
  have hy_Dk : y ∈ D_k k := by
    change y ∈ D_j (idxEquiv.symm k).1 (idxEquiv.symm k).2
    rw [hk_eq]; exact hl
  have htr_k := htr_all k k.2 i x hx y hy_Dk
  have hjOf : jOf k = j := congrArg Sigma.fst hk_eq
  rwa [hjOf] at htr_k

private lemma isClosed_eq_of_continuousOn_isClosed {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsClosed K) {f g : X → Y}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    IsClosed {x ∈ K | f x = g x} := by
  have hcont : ContinuousOn (fun x => (f x, g x)) K := hf.prodMk hg
  have hdiag : IsClosed (Set.diagonal Y) := isClosed_diagonal
  have hpre := hcont.preimage_isClosed_of_isClosed hK hdiag
  simpa [Set.preimage, Set.diagonal, Set.inter_def] using hpre

/-- **Finiteness of Complementary-Dimension Manifold Transverse Intersections**:
Whenever `m₁ + m₂ = m`, `α : Euc m₁ → M` (`C^∞` on open `UA ⊇ KA` compact) and `β : Euc m₂ → M`
(`C^∞` on open `UB ⊇ KB` compact) are manifold-transverse at EVERY `(x, y) ∈ KA × KB`, the set of
intersection pairs `{p : Euc m₁ × Euc m₂ | p.1 ∈ KA ∧ p.2 ∈ KB ∧ α p.1 = β p.2}` is **FINITE**! -/
theorem finite_manifold_transverse_intersections {m₁ m₂ m : ℕ} (hdim : m₁ + m₂ = m)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {α : Euc m₁ → M} {KA UA : Set (Euc m₁)}
    (hKA_cpt : IsCompact KA) (hUA_open : IsOpen UA) (hKA_sub : KA ⊆ UA)
    (hα_sm : ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ α UA)
    {β : Euc m₂ → M} {KB UB : Set (Euc m₂)}
    (hKB_cpt : IsCompact KB) (hUB_open : IsOpen UB) (hKB_sub : KB ⊆ UB)
    (hβ_sm : ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ β UB)
    (htr : ∀ x ∈ KA, ∀ y ∈ KB, IsManifoldTransverseAt m α β x y) :
    {p : Euc m₁ × Euc m₂ | p.1 ∈ KA ∧ p.2 ∈ KB ∧ α p.1 = β p.2}.Finite := by
  let S : Set (Euc m₁ × Euc m₂) := {p | p.1 ∈ KA ∧ p.2 ∈ KB ∧ α p.1 = β p.2}
  have hS_closed : IsClosed S := by
    have hcont1 : ContinuousOn (fun p : Euc m₁ × Euc m₂ => α p.1) (KA ×ˢ KB) :=
      (hα_sm.continuousOn.mono hKA_sub).comp continuousOn_fst (fun _ hp => hp.1)
    have hcont2 : ContinuousOn (fun p : Euc m₁ × Euc m₂ => β p.2) (KA ×ˢ KB) :=
      (hβ_sm.continuousOn.mono hKB_sub).comp continuousOn_snd (fun _ hp => hp.2)
    have hcl := isClosed_eq_of_continuousOn_isClosed (hKA_cpt.prod hKB_cpt).isClosed hcont1 hcont2
    have hEq : S = {p ∈ KA ×ˢ KB | α p.1 = β p.2} := by ext p; simp [S, and_assoc]
    rw [hEq]; exact hcl
  have hS_cpt : IsCompact S :=
    (hKA_cpt.prod hKB_cpt).of_isClosed_subset hS_closed fun _ hp => ⟨hp.1, hp.2.1⟩
  -- Every `p = (x, y) ∈ S` is isolated in `S` via `SardTransversality.regular_preimage_discrete`!
  have hisol : ∀ p ∈ S, ∃ W : Set (Euc m₁ × Euc m₂), IsOpen W ∧ p ∈ W ∧ W ∩ S = {p} := by
    rintro ⟨x, y⟩ ⟨hxK, hyK, hxy⟩
    let e := chartAt (Euc m) (α x)
    have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) (α x)
    have hx_src : α x ∈ e.source := mem_chart_source (Euc m) (α x)
    have hy_src : β y ∈ e.source := hxy ▸ hx_src
    let V₁ : Set (Euc m₁) := UA ∩ α ⁻¹' e.source
    let V₂ : Set (Euc m₂) := UB ∩ β ⁻¹' e.source
    have hV₁_open : IsOpen V₁ := hα_sm.continuousOn.isOpen_inter_preimage hUA_open e.open_source
    have hV₂_open : IsOpen V₂ := hβ_sm.continuousOn.isOpen_inter_preimage hUB_open e.open_source
    have hf₁_cd : ContDiffOn ℝ 1 (e ∘ α) V₁ :=
      (contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he_max).comp (hα_sm.mono Set.inter_subset_left)
          Set.inter_subset_right)).of_le (by simp)
    have hf₂_cd : ContDiffOn ℝ 1 (e ∘ β) V₂ :=
      (contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he_max).comp (hβ_sm.mono Set.inter_subset_left)
          Set.inter_subset_right)).of_le (by simp)
    -- Apply `ContDiffAt.toOpenPartialHomeomorph` to `diffMap hdim (e ∘ α) (e ∘ β)` at `prodEucEquiv hdim (x, y)`!
    let F : Euc m → Euc m := diffMap hdim (e ∘ α) (e ∘ β)
    let U_e : Set (Euc m) := (prodEucEquiv hdim) '' (V₁ ×ˢ V₂)
    have hUe_open : IsOpen U_e := (prodEucEquiv hdim).toHomeomorph.isOpenMap _ (hV₁_open.prod hV₂_open)
    let z₀ : Euc m := prodEucEquiv hdim (x, y)
    have hz₀_Ue : z₀ ∈ U_e := ⟨(x, y), ⟨⟨hKA_sub hxK, hx_src⟩, ⟨hKB_sub hyK, hy_src⟩⟩, rfl⟩
    have hF_cd : ContDiffAt ℝ 1 F z₀ := by
      have h1 : ContDiffAt ℝ 1 (e ∘ α) (projLeft hdim z₀) := by
        simpa [z₀] using hf₁_cd.contDiffAt (hV₁_open.mem_nhds ⟨hKA_sub hxK, hx_src⟩)
      have h2 : ContDiffAt ℝ 1 (e ∘ β) (projRight hdim z₀) := by
        simpa [z₀] using hf₂_cd.contDiffAt (hV₂_open.mem_nhds ⟨hKB_sub hyK, hy_src⟩)
      exact (h1.comp z₀ (projLeft hdim).contDiff.contDiffAt).sub
        (h2.comp z₀ (projRight hdim).contDiff.contDiffAt)
    have hF_det : LinearMap.det (fderiv ℝ F z₀).toLinearMap ≠ 0 := by
      have hd₁ : DifferentiableAt ℝ (e ∘ α) (projLeft hdim z₀) := by
        simpa [z₀] using (hf₁_cd.contDiffAt (hV₁_open.mem_nhds ⟨hKA_sub hxK, hx_src⟩)).differentiableAt one_ne_zero
      have hd₂ : DifferentiableAt ℝ (e ∘ β) (projRight hdim z₀) := by
        simpa [z₀] using (hf₂_cd.contDiffAt (hV₂_open.mem_nhds ⟨hKB_sub hyK, hy_src⟩)).differentiableAt one_ne_zero
      rw [fderiv_diffMap_det_ne_zero_iff hdim hd₁ hd₂]
      simpa [z₀] using htr x hxK y hyK hxy
    let L : Euc m ≃L[ℝ] Euc m := continuousLinearEquivOfDetNeZero (fderiv ℝ F z₀) hF_det
    have hF_fd : HasFDerivAt F (L : Euc m →L[ℝ] Euc m) z₀ := by
      simpa [L] using (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
    let ph := hF_cd.toOpenPartialHomeomorph F hF_fd one_ne_zero
    let W : Set (Euc m₁ × Euc m₂) := (V₁ ×ˢ V₂) ∩ (prodEucEquiv hdim) ⁻¹' ph.source
    refine ⟨W, (hV₁_open.prod hV₂_open).inter (ph.open_source.preimage (prodEucEquiv hdim).continuous),
      ⟨⟨⟨hKA_sub hxK, hx_src⟩, ⟨hKB_sub hyK, hy_src⟩⟩,
        hF_cd.mem_toOpenPartialHomeomorph_source hF_fd one_ne_zero⟩, ?_⟩
    ext ⟨x', y'⟩
    constructor
    · rintro ⟨⟨⟨hx'V, hy'V⟩, hz'ph⟩, ⟨_, _, hx'y'⟩⟩
      have hFz' : F (prodEucEquiv hdim (x', y')) = 0 := by
        simp [F, diffMap, hx'y']
      have hFz₀ : F z₀ = 0 := by simp [F, diffMap, z₀, hxy]
      have hz_eq : prodEucEquiv hdim (x', y') = z₀ :=
        ph.injOn hz'ph (hF_cd.mem_toOpenPartialHomeomorph_source hF_fd one_ne_zero) (hFz'.trans hFz₀.symm)
      exact (prodEucEquiv hdim).injective hz_eq
    · intro hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
      exact ⟨⟨⟨⟨hKA_sub hxK, hx_src⟩, ⟨hKB_sub hyK, hy_src⟩⟩,
        hF_cd.mem_toOpenPartialHomeomorph_source hF_fd one_ne_zero⟩, ⟨hxK, hyK, hxy⟩⟩
  choose W hW_open hpW hW_eq using hisol
  obtain ⟨F_fin, hF_cov⟩ := hS_cpt.elim_nhds_subcover' (fun p hp => W p hp)
    (fun p hp => (hW_open p hp).mem_nhds (hpW p hp))
  refine (F_fin.finite_toSet.image Subtype.val).subset fun q hq => ?_
  rcases Set.mem_iUnion₂.mp (hF_cov hq) with ⟨p, hpF, hqW⟩
  have hqp : q = p.1 := by
    have : q ∈ W p.1 p.2 ∩ S := ⟨hqW, hq⟩
    rwa [hW_eq p.1 p.2, Set.mem_singleton_iff] at this
  exact ⟨p, hpF, hqp.symm⟩

end ManifoldTransversality

/-! ## Part 4 — Concrete 4D (`2 + 2 = 4`) Non-Vacuity Witness -/

section NonVacuity4D

/-- Concrete non-transverse pair of coincident 2-planes `(u, v) ↦ (u, v, 0, 0)` in `ℝ⁴`, perturbed
inside `Metric.ball 0 3` into a genuine transverse pair with FINITE intersection! -/
theorem nonvacuity_kupka_smale_4d :
    let plane : Euc 2 → Euc 4 := fun x => WithLp.toLp 2 ![x 0, x 1, 0, 0]
    ∃ (H : Euc 4 ≃ₜ Euc 4),
      ContMDiff (𝓘(ℝ, Euc 4)) (𝓘(ℝ, Euc 4)) ∞ H ∧
      (∀ x ∉ Metric.ball (0 : Euc 4) 3, H x = x) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 (H ∘ plane) plane x y) ∧
      {p : Euc 2 × Euc 2 | p.1 ∈ Metric.closedBall 0 1 ∧ p.2 ∈ Metric.closedBall 0 1 ∧
        H (plane p.1) = plane p.2}.Finite := by
  intro plane
  have hplane_cd : ContDiff ℝ ∞ plane := by
    have hpi : ContDiff ℝ ∞ (fun x : Euc 2 => fun i : Fin 4 =>
        (![fun z : Euc 2 => z 0, fun z : Euc 2 => z 1, fun _ => (0 : ℝ), fun _ => (0 : ℝ)] i) x) :=
      contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact contDiff_const
        · exact contDiff_const
    have heq : plane = fun x => WithLp.toLp 2 (fun i : Fin 4 =>
        (![fun z : Euc 2 => z 0, fun z : Euc 2 => z 1, fun _ => (0 : ℝ), fun _ => (0 : ℝ)] i) x) := by
      funext x; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi
  have hplane_md : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ plane Set.univ :=
    hplane_cd.contMDiff.contMDiffOn
  have hsub_ball : plane '' Metric.closedBall (0 : Euc 2) 1 ⊆ Metric.ball (0 : Euc 4) 3 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hnorm : ‖plane x‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      rw [Fin.sum_univ_four, Fin.sum_univ_two]
      simp [plane]
    rw [hnorm]; linarith
  obtain ⟨K_s, H, _, _, hKs_Ω, hH_sm, _, hH_fix, _, _, _, _, htr⟩ :=
    exists_transverse_diffeo_on_manifold (by omega : 2 + 2 = 4)
      (α := fun _ : Fin 1 => plane) (KA := fun _ => Metric.closedBall 0 1) (UA := fun _ => Set.univ)
      (fun _ => isCompact_closedBall _ _) (fun _ => isOpen_univ) (fun _ => subset_univ _)
      (fun _ => hplane_md)
      (β := fun _ : Fin 1 => plane) (KB := fun _ => Metric.closedBall 0 1) (UB := fun _ => Set.univ)
      (fun _ => isCompact_closedBall _ _) (fun _ => isOpen_univ) (fun _ => subset_univ _)
      (fun _ => hplane_md)
      Metric.isOpen_ball (fun _ => hsub_ball)
  refine ⟨H, hH_sm, fun x hx => hH_fix x (fun h => hx (hKs_Ω h)), htr 0 0, ?_⟩
  exact finite_manifold_transverse_intersections (by omega : 2 + 2 = 4)
    (isCompact_closedBall 0 1) isOpen_univ (subset_univ _) (hH_sm.comp_contMDiffOn hplane_md)
    (isCompact_closedBall 0 1) isOpen_univ (subset_univ _) hplane_md (htr 0 0)

end NonVacuity4D

end Poincare4DModern.DiffTop
