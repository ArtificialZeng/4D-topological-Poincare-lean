import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancelProof5D
import Submission.P4D.Poincare4DModern.DiffTop.RiemannianGradientFlow

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Milnor First Cancellation in 5D — Full Local & Simultaneous Cancellation (`HandleTradingCancelFull5D`)

Completes **Part 4** of the Milnor First Cancellation Theorem (`(k, k + 1)` pair cancellation for
ALL `k : Fin 5` in any smooth Hausdorff locally-compact 5-manifold `M`), assembling:
1. `compose_chart_cle_5d`: chart composition with a `ContinuousLinearEquiv` `O : Euc5 ≃L[ℝ] Euc5`,
2. `exists_poincare_map_5d`: `C^∞` Poincaré return map `P` + transit time `τ` between transverse
   slices `{s = s_p}` in `φ_p` and `{s = s_q}` in `φ_q` via `ContDiffAt.to_localInverse`,
3. `exists_band_poincare_update_5d`: reusable 1-band `γqMap` collar twist updating the Poincaré map
   by a localized time-dependent vector field `V` (used for Bands 1, 2, 3),
4. `exists_straighten_poincare_to_id_5d`: chains Bands 1–4 (`Step 2A` → `signFlip5` → `Step 2B` →
   `Step 2C` → `exists_gammaQ_time_equalize_5d`) + `exists_mobius_cancel_chart_5d`,
5. `exists_local_milnor_cancellation_5d`: installs `modelCancelVF k δ_x ρ` inside `ψ_ch`, verifies
   box transit via `modelCancelVF_box_residence_bound`, and calls
   `exists_zeroFree_height_of_transiting_vf_5d` to cancel `(p, q)` compactly inside `W ∩ {a < F < b}`,
6. `exists_simultaneous_milnor_cancellation_5d`: locally finite pairwise-disjoint pasting across
   arbitrary index types `ι`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

private def expScale4CLE' (k : Fin 5) (t : ℝ) : Euc4 ≃L[ℝ] Euc4 where
  toFun := expScale4 k t
  invFun := expScale4 k (-t)
  map_add' a b := by dsimp only [expScale4]; simp only [map_add, smul_add]; abel
  map_smul' r a := by
    dsimp only [expScale4]; simp only [RingHom.id_apply, map_smul, smul_add]
    rw [smul_comm r (Real.exp (-2 * t)), smul_comm r (Real.exp (2 * t))]
  left_inv a := by rw [expScale4_add, neg_add_cancel, expScale4_zero]
  right_inv a := by rw [expScale4_add, add_neg_cancel, expScale4_zero]
  continuous_toFun := (contDiff_expScale4 k).continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (contDiff_expScale4 k).continuous.comp (continuous_const.prodMk continuous_id)

section Part4AMilnorStraighten

/-- Compose a maximal-atlas 5D chart `φ` with a `ContinuousLinearEquiv` `O : Euc5 ≃L[ℝ] Euc5`. -/
lemma compose_chart_cle_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (φ : OpenPartialHomeomorph M Euc5)
    (hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (O : Euc5 ≃L[ℝ] Euc5) :
    let φ' : OpenPartialHomeomorph M Euc5 := φ.trans O.toHomeomorph.toOpenPartialHomeomorph
    φ' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
    φ'.source = φ.source ∧
    φ'.target = O '' φ.target ∧
    (∀ x : M, φ' x = O (φ x)) ∧
    (∀ y : Euc5, φ'.symm y = φ.symm (O.symm y)) ∧
    (∀ (X : SmoothVectorField 5 M) (y : Euc5), y ∈ φ'.target →
      chartVec φ' X.toFun y = O (chartVec φ X.toFun (O.symm y))) := by
  intro φ'
  have hφ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source := contMDiffOn_of_mem_maximalAtlas hφ_ma
  have hφs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target := contMDiffOn_symm_of_mem_maximalAtlas hφ_ma
  have hsrc : φ'.source = φ.source := by
    ext x; simp [φ']
  have htgt : φ'.target = O '' φ.target := by
    ext y; simp only [φ', OpenPartialHomeomorph.trans_target, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_image]
    constructor
    · intro hy; exact ⟨O.symm y, hy.2, O.apply_symm_apply y⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨trivial, by simpa using hz⟩
  have hto : ∀ x : M, φ' x = O (φ x) := fun _ => rfl
  have hsymm : ∀ y : Euc5, φ'.symm y = φ.symm (O.symm y) := fun _ => rfl
  have hφ'_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ' φ'.source := by
    rw [hsrc]; exact O.contDiff.contMDiff.comp_contMDiffOn hφ_sm
  have hφ's_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ'.symm φ'.target := by
    refine hφs_sm.comp O.symm.contDiff.contMDiff.contMDiffOn fun y hy => ?_
    rw [htgt] at hy; rcases hy with ⟨z, hz, rfl⟩; simpa using hz
  have hma : φ' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M :=
    mem_maximalAtlas_of_contMDiffOn φ' hφ'_sm hφ's_sm
  refine ⟨hma, hsrc, htgt, hto, hsymm, fun X y hy => ?_⟩
  have hOz : O.symm y ∈ φ.target := by
    rw [htgt] at hy; rcases hy with ⟨z, hz, rfl⟩; simpa using hz
  have hchg := SmoothVectorField.chartVec_change X.toFun hφ_ma hma hOz (by rw [hsrc]; exact φ.map_target hOz)
  have hev : (φ' ∘ φ.symm) =ᶠ[𝓝 (O.symm y)] O := by
    filter_upwards [φ.open_target.mem_nhds hOz] with z hz
    change O (φ (φ.symm z)) = O z; rw [φ.right_inv hz]
  rw [hev.fderiv_eq, O.hasFDerivAt.fderiv] at hchg
  have hEq : φ' (φ.symm (O.symm y)) = y := by change O (φ (φ.symm (O.symm y))) = y; rw [φ.right_inv hOz, O.apply_symm_apply]
  rwa [hEq] at hchg

lemma signFlip5_norm (k : Fin 5) (su sv : Bool) (y : Euc5) :
    ‖signFlip5 k su sv y‖ = ‖y‖ := by
  have hsq : ‖signFlip5 k su sv y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖if i.1 = 0 ∧ su ∧ 0 < k.1 then -y i else if i.1 = 4 ∧ sv ∧ k.1 < 4 then -y i else y i‖ ^ 2 = ‖y i‖ ^ 2
    split_ifs <;> simp
  nlinarith [norm_nonneg (signFlip5 k su sv y), norm_nonneg y]

lemma signFlip5_insertCoord (k : Fin 5) (su sv : Bool) (w : Euc4) (s : ℝ) :
    signFlip5 k su sv (insertCoord k (w, s)) = insertCoord k (signFlip4 k su sv w, s) := by
  rw [← insertCoord_dropCoord k (signFlip5 k su sv (insertCoord k (w, s))),
    dropCoord_signFlip5, dropCoord_insertCoord, signFlip5_coord_k, insertCoord_apply_same]

lemma signFlip4_expScale4 (k : Fin 5) (su sv : Bool) (t : ℝ) (w : Euc4) :
    signFlip4 k su sv (expScale4 k t w) = expScale4 k t (signFlip4 k su sv w) := by
  ext i
  dsimp only [expScale4]
  change (if i.1 = 0 ∧ su ∧ 0 < k.1 then -(Real.exp (-2 * t) * projU4 k w i + Real.exp (2 * t) * projV4 k w i)
      else if i.1 = 3 ∧ sv ∧ k.1 < 4 then -(Real.exp (-2 * t) * projU4 k w i + Real.exp (2 * t) * projV4 k w i)
      else (Real.exp (-2 * t) * projU4 k w i + Real.exp (2 * t) * projV4 k w i)) =
    Real.exp (-2 * t) * projU4 k (signFlip4 k su sv w) i + Real.exp (2 * t) * projV4 k (signFlip4 k su sv w) i
  by_cases hi : i.1 < k.1
  · simp only [projU4_apply, projV4_apply, hi, ↓reduceIte]
    change (if i.1 = 0 ∧ su ∧ 0 < k.1 then -(Real.exp (-2 * t) * w i + Real.exp (2 * t) * 0)
      else if i.1 = 3 ∧ sv ∧ k.1 < 4 then -(Real.exp (-2 * t) * w i + Real.exp (2 * t) * 0)
      else Real.exp (-2 * t) * w i + Real.exp (2 * t) * 0) =
      Real.exp (-2 * t) * (if i.1 = 0 ∧ su ∧ 0 < k.1 then -w i else if i.1 = 3 ∧ sv ∧ k.1 < 4 then -w i else w i) +
      Real.exp (2 * t) * 0
    split_ifs <;> ring
  · simp only [projU4_apply, projV4_apply, hi, ↓reduceIte]
    change (if i.1 = 0 ∧ su ∧ 0 < k.1 then -(Real.exp (-2 * t) * 0 + Real.exp (2 * t) * w i)
      else if i.1 = 3 ∧ sv ∧ k.1 < 4 then -(Real.exp (-2 * t) * 0 + Real.exp (2 * t) * w i)
      else Real.exp (-2 * t) * 0 + Real.exp (2 * t) * w i) =
      Real.exp (-2 * t) * 0 + Real.exp (2 * t) *
        (if i.1 = 0 ∧ su ∧ 0 < k.1 then -w i else if i.1 = 3 ∧ sv ∧ k.1 < 4 then -w i else w i)
    split_ifs <;> ring

lemma signFlip5_γqMap (k : Fin 5) (su sv : Bool) (s_q : ℝ) (w : Euc4) (t : ℝ) :
    signFlip5 k su sv (γqMap k s_q (joinLastEuc 4 (w, t))) =
      γqMap k s_q (joinLastEuc 4 (signFlip4 k su sv w, t)) := by
  unfold γqMap
  rw [splitLastEuc_joinLastEuc, splitLastEuc_joinLastEuc, signFlip5_insertCoord, signFlip4_expScale4]

/-- **Smooth Poincaré Map Between Transverse Slices `{s = s_p}` and `{s = s_q}`**:
Given a global `C^∞` flow `Φ` of `X_cut` agreeing with `X` on open `W₀`, Morse charts `φ_p`, `φ_q`
with `chartVec φ_p X = morseGrad2 k` and `chartVec φ_q X = morseGrad2 (k + 1)` on their closed
balls, and a trajectory `Φ T₀ (φ_p⁻¹(0, s_p)) = φ_q⁻¹(0, s_q)` staying in `W₀` on `[0, T₀]`,
constructs the unique local `C^∞` Poincaré map `P : Euc4 → Euc4`, `C^∞` transit time `τ : Euc4 → ℝ`,
and invertible derivative `L_P : Euc4 ≃L[ℝ] Euc4` at `0`. -/
theorem exists_poincare_map_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X X_cut : SmoothVectorField 5 M}
    {W₀ : Set M} (hW₀_open : IsOpen W₀)
    (hXcut_eq : ∀ x ∈ W₀, X_cut.toFun x = X.toFun x)
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦ_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {k : Fin 5} {r_p r_q s_p s_q T₀ : ℝ}
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 2)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 2)
    (hT₀ : 0 < T₀)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ t (φ_p.symm (insertCoord k (0, s_p))) ∈ W₀)
    (hγ₀_end : Φ T₀ (φ_p.symm (insertCoord k (0, s_p))) = φ_q.symm (insertCoord k (0, s_q))) :
    ∃ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P ∧ r_P < min (r_p / 4) (r_q / 4) ∧
      ContDiffOn ℝ ∞ P (Metric.ball (0 : Euc4) r_P) ∧
      ContDiffOn ℝ ∞ τ (Metric.ball (0 : Euc4) r_P) ∧
      P 0 = 0 ∧ τ 0 = T₀ ∧
      HasFDerivAt P L_P.toContinuousLinearMap 0 ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        0 < τ w ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (τ w), Φ t (φ_p.symm (insertCoord k (w, s_p))) ∈ W₀) ∧
        Φ (τ w) (φ_p.symm (insertCoord k (w, s_p))) = φ_q.symm (insertCoord k (P w, s_q))) := by
  classical
  have hφp_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ_p φ_p.source := contMDiffOn_of_mem_maximalAtlas hφp_ma
  have hφps_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ_p.symm φ_p.target := contMDiffOn_symm_of_mem_maximalAtlas hφp_ma
  have hφq_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ_q φ_q.source := contMDiffOn_of_mem_maximalAtlas hφq_ma
  have hφqs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ_q.symm φ_q.target := contMDiffOn_symm_of_mem_maximalAtlas hφq_ma
  have hp0_cb : insertCoord k (0, s_p) ∈ Metric.closedBall (0 : Euc5) r_p := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖insertCoord k (0, s_p)‖ ≤ ‖(0 : Euc4)‖ + |s_p| := norm_insertCoord_le k _ _
      _ ≤ r_p := by rw [norm_zero, zero_add, abs_of_pos hsp]; linarith
  have hq0_cb : insertCoord k (0, s_q) ∈ Metric.closedBall (0 : Euc5) r_q := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖insertCoord k (0, s_q)‖ ≤ ‖(0 : Euc4)‖ + |s_q| := norm_insertCoord_le k _ _
      _ ≤ r_q := by rw [norm_zero, zero_add, abs_of_pos hsq]; linarith
  -- Forward map `F_fwd (w, t) := φ_q (Φ t (φ_p.symm (insertCoord k (w, s_p))))`!
  let F_fwd : Euc4 × ℝ → Euc5 := fun p => φ_q (Φ p.2 (φ_p.symm (insertCoord k (p.1, s_p))))
  have hFfwd_0 : F_fwd (0, T₀) = insertCoord k (0, s_q) := by
    dsimp only [F_fwd]; rw [hγ₀_end, φ_q.right_inv (hcb_q hq0_cb)]
  have hFfwd_ev : ∀ᶠ p : Euc4 × ℝ in 𝓝 (0, T₀), ContDiffAt ℝ ∞ F_fwd p := by
    have h1 : ∀ᶠ p : Euc4 × ℝ in 𝓝 (0, T₀), insertCoord k (p.1, s_p) ∈ φ_p.target := by
      have hc : ContinuousAt (fun p : Euc4 × ℝ => insertCoord k (p.1, s_p)) (0, T₀) :=
        ((insertCoord k).continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt
      exact hc.preimage_mem_nhds (φ_p.open_target.mem_nhds (hcb_p hp0_cb))
    have h2 : ∀ᶠ p : Euc4 × ℝ in 𝓝 (0, T₀), Φ p.2 (φ_p.symm (insertCoord k (p.1, s_p))) ∈ φ_q.source := by
      have hsrc0 : Φ T₀ (φ_p.symm (insertCoord k (0, s_p))) ∈ φ_q.source := by
        rw [hγ₀_end]; exact φ_q.map_target (hcb_q hq0_cb)
      have hc_base : ContinuousAt (fun p : Euc4 × ℝ => φ_p.symm (insertCoord k (p.1, s_p))) (0, T₀) :=
        ContinuousAt.comp (g := φ_p.symm)
          (φ_p.continuousOn_symm.continuousAt (φ_p.open_target.mem_nhds (hcb_p hp0_cb)))
          ((insertCoord k).continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt
      have hc : ContinuousAt (fun p : Euc4 × ℝ => Φ p.2 (φ_p.symm (insertCoord k (p.1, s_p)))) (0, T₀) :=
        hΦ_sm.continuous.continuousAt.comp (continuousAt_snd.prodMk hc_base)
      exact hc.preimage_mem_nhds (φ_q.open_source.mem_nhds hsrc0)
    filter_upwards [h1, h2] with p hp1 hp2
    have hbase_cd : ContMDiffAt (𝓘(ℝ, Euc4 × ℝ)) (𝓘(ℝ, Euc5)) ∞
        (fun q : Euc4 × ℝ => φ_p.symm (insertCoord k (q.1, s_p))) p :=
      (hφps_sm.contMDiffAt (φ_p.open_target.mem_nhds hp1)).comp p
        ((insertCoord k).contDiff.contDiffAt.comp p (contDiffAt_fst.prodMk contDiffAt_const)).contMDiffAt
    have hΦ_comp : ContMDiffAt (𝓘(ℝ, Euc4 × ℝ)) (𝓘(ℝ, Euc5)) ∞
        (fun q : Euc4 × ℝ => Φ q.2 (φ_p.symm (insertCoord k (q.1, s_p)))) p :=
      (hΦ_sm (p.2, φ_p.symm (insertCoord k (p.1, s_p)))).comp p (contDiffAt_snd.contMDiffAt.prodMk hbase_cd)
    exact contMDiffAt_iff_contDiffAt.mp ((hφq_sm.contMDiffAt (φ_q.open_source.mem_nhds hp2)).comp p hΦ_comp)
  have hFfwd_cd : ContDiffAt ℝ ∞ F_fwd (0, T₀) := hFfwd_ev.self_of_nhds
  -- Compute `∂/∂t (F_fwd (0, t)) |_{t = T₀} = morseGrad2 (k + 1) (0, s_q)`, whose `k`-th coord is `-2 * s_q`!
  have hFfwd_dt : HasDerivAt (fun t : ℝ => F_fwd (0, t)) (morseGrad2 (k.1 + 1) (insertCoord k (0, s_q))) T₀ := by
    have hsrc_q : Φ T₀ (φ_p.symm (insertCoord k (0, s_p))) ∈ φ_q.source := by
      rw [hγ₀_end]; exact φ_q.map_target (hcb_q hq0_cb)
    have hd := (hΦ_curve (φ_p.symm (insertCoord k (0, s_p)))).2 T₀ trivial φ_q hφq_ma hsrc_q
    have hXeq : chartVec φ_q X_cut.toFun (φ_q (Φ T₀ (φ_p.symm (insertCoord k (0, s_p))))) =
        morseGrad2 (k.1 + 1) (insertCoord k (0, s_q)) := by
      rw [hγ₀_end, φ_q.right_inv (hcb_q hq0_cb)]
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q (φ_q.symm (insertCoord k (0, s_q)))
        (X_cut.toFun (φ_q.symm (insertCoord k (0, s_q)))) = _
      rw [hXcut_eq _ (hφq_W₀ ⟨_, hq0_cb, rfl⟩)]
      exact hφq_X _ hq0_cb
    rwa [hXeq] at hd
  have hgk_dt : HasDerivAt (fun t : ℝ => F_fwd (0, t) k) (-2 * s_q) T₀ := by
    have hd := (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt T₀ hFfwd_dt
    refine hd.congr_deriv ?_
    unfold morseGrad2 morseGradVec
    have hlt : k.1 < k.1 + 1 := Nat.lt_succ_self _
    change 2 * (if k.1 < k.1 + 1 then -(insertCoord k (0, s_q) k) else insertCoord k (0, s_q) k) = -2 * s_q
    simp only [hlt, ↓reduceIte, insertCoord_apply_same]; ring
  -- Define `Ψ_fwd (w, t) := (w, F_fwd (w, t) k)` and invert via `ContDiffAt.to_localInverse`!
  let Ψ_fwd : Euc4 × ℝ → Euc4 × ℝ := fun p => (p.1, F_fwd p k)
  have hΨfwd_cd : ContDiffAt ℝ ∞ Ψ_fwd (0, T₀) :=
    contDiffAt_fst.prodMk ((EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).contDiff.contDiffAt.comp (0, T₀) hFfwd_cd)
  have hΨfwd_0 : Ψ_fwd (0, T₀) = (0, s_q) := by
    dsimp only [Ψ_fwd]; rw [hFfwd_0, insertCoord_apply_same]
  have hΨfwd_fd_raw : HasFDerivAt Ψ_fwd (fderiv ℝ Ψ_fwd (0, T₀)) (0, T₀) :=
    (hΨfwd_cd.differentiableAt (by simp)).hasFDerivAt
  have hΨfwd_inj : Function.Injective (fderiv ℝ Ψ_fwd (0, T₀)) := by
    intro v₁ v₂ hEq
    have h0 : fderiv ℝ Ψ_fwd (0, T₀) (v₁ - v₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hfst : (fderiv ℝ Ψ_fwd (0, T₀) (v₁ - v₂)).1 = (v₁ - v₂).1 := by
      have hd1 : HasFDerivAt (Prod.fst ∘ Ψ_fwd) (ContinuousLinearMap.fst ℝ Euc4 ℝ) (0, T₀) := hasFDerivAt_fst
      have hd2 : HasFDerivAt (Prod.fst ∘ Ψ_fwd) ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp (fderiv ℝ Ψ_fwd (0, T₀))) (0, T₀) :=
        hasFDerivAt_fst.comp (0, T₀) hΨfwd_fd_raw
      exact congrArg (fun L : Euc4 × ℝ →L[ℝ] Euc4 => L (v₁ - v₂)) (hd2.unique hd1)
    have hv1 : (v₁ - v₂).1 = 0 := by rw [← hfst, h0]; rfl
    have hsnd : (fderiv ℝ Ψ_fwd (0, T₀) ((0 : Euc4), (v₁ - v₂).2)).2 = (-2 * s_q) * (v₁ - v₂).2 := by
      have hcurve : HasDerivAt (fun t : ℝ => (Ψ_fwd ((0 : Euc4), t)).2) (-2 * s_q) T₀ := hgk_dt
      have hcomp : HasDerivAt (fun t : ℝ => (Ψ_fwd ((0 : Euc4), t)).2)
          ((fderiv ℝ Ψ_fwd (0, T₀) ((0 : Euc4), 1)).2) T₀ := by
        have h1 : HasDerivAt (fun t : ℝ => ((0 : Euc4), t)) ((0 : Euc4), 1) T₀ :=
          (hasDerivAt_const T₀ (0 : Euc4)).prodMk (hasDerivAt_id T₀)
        exact hasFDerivAt_snd.comp_hasDerivAt T₀ (hΨfwd_fd_raw.comp_hasDerivAt T₀ h1)
      have hval : (fderiv ℝ Ψ_fwd (0, T₀) ((0 : Euc4), 1)).2 = -2 * s_q := hcomp.unique hcurve
      have hsmul : ((0 : Euc4), (v₁ - v₂).2) = (v₁ - v₂).2 • ((0 : Euc4), (1 : ℝ)) := by ext <;> simp
      rw [hsmul, map_smul]; change (v₁ - v₂).2 * (fderiv ℝ Ψ_fwd (0, T₀) (0, 1)).2 = _
      rw [hval]; ring
    have hv_eq : v₁ - v₂ = ((0 : Euc4), (v₁ - v₂).2) := Prod.ext hv1 rfl
    rw [hv_eq] at h0
    have hmul0 : (-2 * s_q) * (v₁ - v₂).2 = 0 := by rw [← hsnd, h0]; rfl
    have hv2 : (v₁ - v₂).2 = 0 := (mul_eq_zero.mp hmul0).resolve_left (by linarith)
    exact sub_eq_zero.mp (Prod.ext hv1 hv2)
  let L_Ψ : (Euc4 × ℝ) ≃L[ℝ] (Euc4 × ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ Ψ_fwd (0, T₀)).toLinearMap
      ⟨hΨfwd_inj, LinearMap.injective_iff_surjective.mp hΨfwd_inj⟩).toContinuousLinearEquiv
  have hΨfwd_fd : HasFDerivAt Ψ_fwd L_Ψ.toContinuousLinearMap (0, T₀) := hΨfwd_fd_raw
  have hΨfwd_strict := hΨfwd_cd.hasStrictFDerivAt' hΨfwd_fd (by simp)
  let Ψinv := hΨfwd_cd.localInverse hΨfwd_fd (by simp)
  have hΨinv_cd : ContDiffAt ℝ ∞ Ψinv (0, s_q) := by
    have := hΨfwd_cd.to_localInverse hΨfwd_fd (by simp); rwa [hΨfwd_0] at this
  have hΨinv_0 : Ψinv (0, s_q) = (0, T₀) := by
    have := hΨfwd_cd.localInverse_apply_image hΨfwd_fd (by simp); rwa [hΨfwd_0] at this
  have hΨ_right : ∀ᶠ z in 𝓝 (0, s_q), Ψ_fwd (Ψinv z) = z := by
    have := hΨfwd_strict.eventually_right_inverse; rwa [hΨfwd_0] at this
  have hΨ_left : ∀ᶠ p in 𝓝 (0, T₀), Ψinv (Ψ_fwd p) = p := hΨfwd_strict.eventually_left_inverse
  have hΨfwd_ev : ∀ᶠ p in 𝓝 (0, T₀), ContDiffAt ℝ ∞ Ψ_fwd p :=
    hFfwd_ev.mono fun p hp => contDiffAt_fst.prodMk ((EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hp)
  have hΨinv_ev_sm : ∀ᶠ z in 𝓝 (0, s_q), ContDiffAt ℝ ∞ Ψinv z := by
    have hcont_fd : ContinuousAt (fderiv ℝ Ψ_fwd) (0, T₀) :=
      (hΨfwd_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv (by norm_num)
    let c_inv : ℝ := 1 / (2 * ‖L_Ψ.symm.toContinuousLinearMap‖ + 1)
    have hc_pos : 0 < c_inv := by dsimp [c_inv]; positivity
    have hfd_good : ∀ᶠ p in 𝓝 (0, T₀), ContDiffAt ℝ ∞ Ψ_fwd p ∧
        ‖fderiv ℝ Ψ_fwd p - L_Ψ.toContinuousLinearMap‖ < c_inv := by
      refine hΨfwd_ev.and ?_
      obtain ⟨δ, hδ, hsub⟩ := Metric.continuousAt_iff.mp hcont_fd c_inv hc_pos
      rw [hΨfwd_fd.fderiv] at hsub
      filter_upwards [Metric.ball_mem_nhds (0, T₀) hδ] with p hp
      simpa [dist_eq_norm] using hsub hp
    have h1 := hΨinv_cd.continuousAt.eventually (by rw [hΨinv_0]; exact hfd_good)
    have h2 := hΨinv_cd.continuousAt.eventually (by rw [hΨinv_0]; exact eventually_eventually_nhds.mpr hΨ_left)
    filter_upwards [h1, hΨ_right, h2] with z hz_good hz_right hz_left
    have hΨw_at : ContDiffAt ℝ ∞ Ψ_fwd (Ψinv z) := hz_good.1
    have hLw_inj : Function.Injective (fderiv ℝ Ψ_fwd (Ψinv z)) := by
      intro u₁ u₂ hEq
      have h0 : fderiv ℝ Ψ_fwd (Ψinv z) (u₁ - u₂) = 0 := by rw [map_sub, hEq, sub_self]
      have h1 : u₁ - u₂ = -(L_Ψ.symm.toContinuousLinearMap ((fderiv ℝ Ψ_fwd (Ψinv z) - L_Ψ.toContinuousLinearMap) (u₁ - u₂))) := by
        simp [h0]
      have hnorm : ‖u₁ - u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
        have hc_le : ‖L_Ψ.symm.toContinuousLinearMap‖ * c_inv ≤ 1 / 2 := by
          dsimp [c_inv]; rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith [norm_nonneg L_Ψ.symm.toContinuousLinearMap]
        calc ‖u₁ - u₂‖
            = ‖-(L_Ψ.symm.toContinuousLinearMap ((fderiv ℝ Ψ_fwd (Ψinv z) - L_Ψ.toContinuousLinearMap) (u₁ - u₂)))‖ :=
              congrArg norm h1
          _ = ‖L_Ψ.symm.toContinuousLinearMap ((fderiv ℝ Ψ_fwd (Ψinv z) - L_Ψ.toContinuousLinearMap) (u₁ - u₂))‖ :=
              norm_neg _
          _ ≤ ‖L_Ψ.symm.toContinuousLinearMap‖ * ‖(fderiv ℝ Ψ_fwd (Ψinv z) - L_Ψ.toContinuousLinearMap) (u₁ - u₂)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖L_Ψ.symm.toContinuousLinearMap‖ * (‖fderiv ℝ Ψ_fwd (Ψinv z) - L_Ψ.toContinuousLinearMap‖ * ‖u₁ - u₂‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ‖L_Ψ.symm.toContinuousLinearMap‖ * (c_inv * ‖u₁ - u₂‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz_good.2.le (norm_nonneg _)) (norm_nonneg _)
          _ = (‖L_Ψ.symm.toContinuousLinearMap‖ * c_inv) * ‖u₁ - u₂‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u₁ - u₂)]))
    let Lw_eq : (Euc4 × ℝ) ≃L[ℝ] (Euc4 × ℝ) :=
      (LinearEquiv.ofBijective (fderiv ℝ Ψ_fwd (Ψinv z)).toLinearMap
        ⟨hLw_inj, LinearMap.injective_iff_surjective.mp hLw_inj⟩).toContinuousLinearEquiv
    have hfd_w : HasFDerivAt Ψ_fwd Lw_eq.toContinuousLinearMap (Ψinv z) :=
      (hΨw_at.differentiableAt (by simp)).hasFDerivAt
    have hloc := hΨw_at.to_localInverse hfd_w (by simp)
    rw [hz_right] at hloc
    have hstr := hΨw_at.hasStrictFDerivAt' hfd_w (by simp)
    have hloc_right : ∀ᶠ z' in 𝓝 z, Ψ_fwd (hΨw_at.localInverse hfd_w (by simp) z') = z' := by
      have := hstr.eventually_right_inverse; rwa [hz_right] at this
    have hloc_at_z : hΨw_at.localInverse hfd_w (by simp) z = Ψinv z := by
      have := hΨw_at.localInverse_apply_image hfd_w (by simp); rwa [hz_right] at this
    have hev_eq : Ψinv =ᶠ[𝓝 z] hΨw_at.localInverse hfd_w (by simp) := by
      filter_upwards [hloc_right, hloc.continuousAt.eventually (by rw [hloc_at_z]; exact hz_left)] with z' hz'r hz'l
      calc Ψinv z' = Ψinv (Ψ_fwd (hΨw_at.localInverse hfd_w (by simp) z')) := by rw [hz'r]
        _ = hΨw_at.localInverse hfd_w (by simp) z' := hz'l
    exact hloc.congr_of_eventuallyEq hev_eq
  -- Define `τ(w) := (Ψinv (w, s_q)).2` and `P(w) := dropCoord k (F_fwd (w, τ w))`!
  let τ : Euc4 → ℝ := fun w => (Ψinv (w, s_q)).2
  let P : Euc4 → Euc4 := fun w => dropCoord k (F_fwd (w, τ w))
  have hτ_0 : τ 0 = T₀ := by dsimp [τ]; rw [hΨinv_0]
  have hP_0 : P 0 = 0 := by dsimp [P]; rw [hτ_0, hFfwd_0, dropCoord_insertCoord]
  have hτ_cd0 : ContDiffAt ℝ ∞ τ 0 :=
    contDiffAt_snd.comp (0 : Euc4) (hΨinv_cd.comp (0 : Euc4) (contDiffAt_id.prodMk contDiffAt_const))
  have hP_cd0 : ContDiffAt ℝ ∞ P 0 := by
    have hpair : ContDiffAt ℝ ∞ (fun w : Euc4 => (w, τ w)) 0 := contDiffAt_id.prodMk hτ_cd0
    have hF_at : ContDiffAt ℝ ∞ F_fwd ((fun w : Euc4 => (w, τ w)) 0) := by
      change ContDiffAt ℝ ∞ F_fwd (0, τ 0); rw [hτ_0]; exact hFfwd_cd
    have hFcomp : ContDiffAt ℝ ∞ (fun w : Euc4 => F_fwd (w, τ w)) 0 :=
      ContDiffAt.comp (g := F_fwd) (0 : Euc4) hF_at hpair
    exact (dropCoord k).contDiff.contDiffAt.comp (0 : Euc4) hFcomp
  -- Build the symmetric backward map `P_back` from `φ_q` to `φ_p` to prove `fderiv P 0` is invertible!
  let F_bwd : Euc4 × ℝ → Euc5 := fun p => φ_p (Φ p.2 (φ_q.symm (insertCoord k (p.1, s_q))))
  have hγ₀_bwd : Φ (-T₀) (φ_q.symm (insertCoord k (0, s_q))) = φ_p.symm (insertCoord k (0, s_p)) := by
    rw [← hγ₀_end, hΦ_add, neg_add_cancel, hΦ0]
  have hFbwd_0 : F_bwd (0, -T₀) = insertCoord k (0, s_p) := by
    dsimp only [F_bwd]; rw [hγ₀_bwd, φ_p.right_inv (hcb_p hp0_cb)]
  have hFbwd_cd : ContDiffAt ℝ ∞ F_bwd (0, -T₀) := by
    have hbase_cd : ContMDiffAt (𝓘(ℝ, Euc4 × ℝ)) (𝓘(ℝ, Euc5)) ∞
        (fun p : Euc4 × ℝ => φ_q.symm (insertCoord k (p.1, s_q))) (0, -T₀) :=
      (hφqs_sm.contMDiffAt (φ_q.open_target.mem_nhds (hcb_q hq0_cb))).comp (0, -T₀)
        ((insertCoord k).contDiff.contDiffAt.comp (0, -T₀) (contDiffAt_fst.prodMk contDiffAt_const)).contMDiffAt
    have hΦ_comp : ContMDiffAt (𝓘(ℝ, Euc4 × ℝ)) (𝓘(ℝ, Euc5)) ∞
        (fun p : Euc4 × ℝ => Φ p.2 (φ_q.symm (insertCoord k (p.1, s_q)))) (0, -T₀) :=
      (hΦ_sm (-T₀, φ_q.symm (insertCoord k (0, s_q)))).comp (0, -T₀) (contDiffAt_snd.contMDiffAt.prodMk hbase_cd)
    have hsrc_p : Φ (-T₀) (φ_q.symm (insertCoord k (0, s_q))) ∈ φ_p.source := by
      rw [hγ₀_bwd]; exact φ_p.map_target (hcb_p hp0_cb)
    exact contMDiffAt_iff_contDiffAt.mp ((hφp_sm.contMDiffAt (φ_p.open_source.mem_nhds hsrc_p)).comp (0, -T₀) hΦ_comp)
  have hFbwd_dt : HasDerivAt (fun t : ℝ => F_bwd (0, t)) (morseGrad2 k.1 (insertCoord k (0, s_p))) (-T₀) := by
    have hsrc_p : Φ (-T₀) (φ_q.symm (insertCoord k (0, s_q))) ∈ φ_p.source := by
      rw [hγ₀_bwd]; exact φ_p.map_target (hcb_p hp0_cb)
    have hd := (hΦ_curve (φ_q.symm (insertCoord k (0, s_q)))).2 (-T₀) trivial φ_p hφp_ma hsrc_p
    have hXeq : chartVec φ_p X_cut.toFun (φ_p (Φ (-T₀) (φ_q.symm (insertCoord k (0, s_q))))) =
        morseGrad2 k.1 (insertCoord k (0, s_p)) := by
      rw [hγ₀_bwd, φ_p.right_inv (hcb_p hp0_cb)]
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_p (φ_p.symm (insertCoord k (0, s_p)))
        (X_cut.toFun (φ_p.symm (insertCoord k (0, s_p)))) = _
      rw [hXcut_eq _ (hφp_W₀ ⟨_, hp0_cb, rfl⟩)]
      exact hφp_X _ hp0_cb
    rwa [hXeq] at hd
  have hbk_dt : HasDerivAt (fun t : ℝ => F_bwd (0, t) k) (2 * s_p) (-T₀) := by
    have hd := (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (-T₀) hFbwd_dt
    refine hd.congr_deriv ?_
    unfold morseGrad2 morseGradVec
    have hnot : ¬ (k.1 < k.1) := lt_irrefl _
    change 2 * (if k.1 < k.1 then -(insertCoord k (0, s_p) k) else insertCoord k (0, s_p) k) = 2 * s_p
    simp only [hnot, ↓reduceIte, insertCoord_apply_same]
  let Ψ_bwd : Euc4 × ℝ → Euc4 × ℝ := fun p => (p.1, F_bwd p k)
  have hΨbwd_cd : ContDiffAt ℝ ∞ Ψ_bwd (0, -T₀) :=
    contDiffAt_fst.prodMk ((EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).contDiff.contDiffAt.comp (0, -T₀) hFbwd_cd)
  have hΨbwd_0 : Ψ_bwd (0, -T₀) = (0, s_p) := by
    dsimp only [Ψ_bwd]; rw [hFbwd_0, insertCoord_apply_same]
  have hΨbwd_fd_raw : HasFDerivAt Ψ_bwd (fderiv ℝ Ψ_bwd (0, -T₀)) (0, -T₀) :=
    (hΨbwd_cd.differentiableAt (by simp)).hasFDerivAt
  have hΨbwd_inj : Function.Injective (fderiv ℝ Ψ_bwd (0, -T₀)) := by
    intro v₁ v₂ hEq
    have h0 : fderiv ℝ Ψ_bwd (0, -T₀) (v₁ - v₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hfst : (fderiv ℝ Ψ_bwd (0, -T₀) (v₁ - v₂)).1 = (v₁ - v₂).1 := by
      have hd1 : HasFDerivAt (Prod.fst ∘ Ψ_bwd) (ContinuousLinearMap.fst ℝ Euc4 ℝ) (0, -T₀) := hasFDerivAt_fst
      have hd2 : HasFDerivAt (Prod.fst ∘ Ψ_bwd) ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp (fderiv ℝ Ψ_bwd (0, -T₀))) (0, -T₀) :=
        hasFDerivAt_fst.comp (0, -T₀) hΨbwd_fd_raw
      exact congrArg (fun L : Euc4 × ℝ →L[ℝ] Euc4 => L (v₁ - v₂)) (hd2.unique hd1)
    have hv1 : (v₁ - v₂).1 = 0 := by rw [← hfst, h0]; rfl
    have hsnd : (fderiv ℝ Ψ_bwd (0, -T₀) ((0 : Euc4), (v₁ - v₂).2)).2 = (2 * s_p) * (v₁ - v₂).2 := by
      have hcomp : HasDerivAt (fun t : ℝ => (Ψ_bwd ((0 : Euc4), t)).2)
          ((fderiv ℝ Ψ_bwd (0, -T₀) ((0 : Euc4), 1)).2) (-T₀) := by
        have h1 : HasDerivAt (fun t : ℝ => ((0 : Euc4), t)) ((0 : Euc4), 1) (-T₀) :=
          (hasDerivAt_const (-T₀) (0 : Euc4)).prodMk (hasDerivAt_id (-T₀))
        exact hasFDerivAt_snd.comp_hasDerivAt (-T₀) (hΨbwd_fd_raw.comp_hasDerivAt (-T₀) h1)
      have hval : (fderiv ℝ Ψ_bwd (0, -T₀) ((0 : Euc4), 1)).2 = 2 * s_p := hcomp.unique hbk_dt
      have hsmul : ((0 : Euc4), (v₁ - v₂).2) = (v₁ - v₂).2 • ((0 : Euc4), (1 : ℝ)) := by ext <;> simp
      rw [hsmul, map_smul]; change (v₁ - v₂).2 * (fderiv ℝ Ψ_bwd (0, -T₀) (0, 1)).2 = _
      rw [hval]; ring
    have hv_eq : v₁ - v₂ = ((0 : Euc4), (v₁ - v₂).2) := Prod.ext hv1 rfl
    rw [hv_eq] at h0
    have hmul0 : (2 * s_p) * (v₁ - v₂).2 = 0 := by rw [← hsnd, h0]; rfl
    have hv2 : (v₁ - v₂).2 = 0 := (mul_eq_zero.mp hmul0).resolve_left (by linarith)
    exact sub_eq_zero.mp (Prod.ext hv1 hv2)
  let L_Ψb : (Euc4 × ℝ) ≃L[ℝ] (Euc4 × ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ Ψ_bwd (0, -T₀)).toLinearMap
      ⟨hΨbwd_inj, LinearMap.injective_iff_surjective.mp hΨbwd_inj⟩).toContinuousLinearEquiv
  have hΨbwd_fd : HasFDerivAt Ψ_bwd L_Ψb.toContinuousLinearMap (0, -T₀) := hΨbwd_fd_raw
  have hΨbwd_strict := hΨbwd_cd.hasStrictFDerivAt' hΨbwd_fd (by simp)
  let Ψbinv := hΨbwd_cd.localInverse hΨbwd_fd (by simp)
  have hΨbinv_cd : ContDiffAt ℝ ∞ Ψbinv (0, s_p) := by
    have := hΨbwd_cd.to_localInverse hΨbwd_fd (by simp); rwa [hΨbwd_0] at this
  have hΨbinv_0 : Ψbinv (0, s_p) = (0, -T₀) := by
    have := hΨbwd_cd.localInverse_apply_image hΨbwd_fd (by simp); rwa [hΨbwd_0] at this
  have hΨb_left : ∀ᶠ p in 𝓝 (0, -T₀), Ψbinv (Ψ_bwd p) = p := hΨbwd_strict.eventually_left_inverse
  let τb : Euc4 → ℝ := fun z => (Ψbinv (z, s_p)).2
  let Pb : Euc4 → Euc4 := fun z => dropCoord k (F_bwd (z, τb z))
  have hτb_0 : τb 0 = -T₀ := by dsimp [τb]; rw [hΨbinv_0]
  have hPb_cd0 : ContDiffAt ℝ ∞ Pb 0 := by
    have hτb_cd : ContDiffAt ℝ ∞ τb 0 :=
      contDiffAt_snd.comp (0 : Euc4) (hΨbinv_cd.comp (0 : Euc4) (contDiffAt_id.prodMk contDiffAt_const))
    have hFb_at : ContDiffAt ℝ ∞ F_bwd ((fun z : Euc4 => (z, τb z)) 0) := by
      change ContDiffAt ℝ ∞ F_bwd (0, τb 0); rw [hτb_0]; exact hFbwd_cd
    have hFb_comp : ContDiffAt ℝ ∞ (fun z : Euc4 => F_bwd (z, τb z)) 0 :=
      ContDiffAt.comp (g := F_bwd) (0 : Euc4) hFb_at (contDiffAt_id.prodMk hτb_cd)
    exact (dropCoord k).contDiff.contDiffAt.comp (0 : Euc4) hFb_comp
  -- Verify `Φ (τ w) (φ_p.symm (w, s_p)) = φ_q.symm (P w, s_q)` for `w` near `0`, hence `Pb (P w) = w` near `0`!
  have hhit_ev : ∀ᶠ w in 𝓝 (0 : Euc4),
      Φ (τ w) (φ_p.symm (insertCoord k (w, s_p))) = φ_q.symm (insertCoord k (P w, s_q)) := by
    have h1 : ∀ᶠ w in 𝓝 (0 : Euc4), Ψ_fwd (Ψinv (w, s_q)) = (w, s_q) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hΨ_right
    have hpair_cont : ContinuousAt (fun w : Euc4 => (w, τ w)) 0 := continuousAt_id.prodMk hτ_cd0.continuousAt
    have hΦ_src_ev : ∀ᶠ w in 𝓝 (0 : Euc4), Φ (τ w) (φ_p.symm (insertCoord k (w, s_p))) ∈ φ_q.source := by
      have hsrc0 : Φ (τ 0) (φ_p.symm (insertCoord k (0, s_p))) ∈ φ_q.source := by
        rw [hτ_0, hγ₀_end]; exact φ_q.map_target (hcb_q hq0_cb)
      have hcont : ContinuousAt (fun w : Euc4 => Φ (τ w) (φ_p.symm (insertCoord k (w, s_p)))) 0 := by
        have hb : ContinuousAt (fun w : Euc4 => φ_p.symm (insertCoord k (w, s_p))) 0 :=
          ContinuousAt.comp (g := φ_p.symm)
            (φ_p.continuousOn_symm.continuousAt (φ_p.open_target.mem_nhds (hcb_p hp0_cb)))
            ((insertCoord k).continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
        exact hΦ_sm.continuous.continuousAt.comp (hτ_cd0.continuousAt.prodMk hb)
      exact hcont.preimage_mem_nhds (φ_q.open_source.mem_nhds hsrc0)
    filter_upwards [h1, hΦ_src_ev] with w hw1 hw_src
    have hfst : (Ψinv (w, s_q)).1 = w := by
      have := congrArg Prod.fst hw1; simpa [Ψ_fwd] using this
    have hsnd : F_fwd (w, τ w) k = s_q := by
      have := congrArg Prod.snd hw1
      have hpair : Ψinv (w, s_q) = (w, τ w) := Prod.ext hfst rfl
      rw [hpair] at this; exact this
    have hEq_F : F_fwd (w, τ w) = insertCoord k (P w, s_q) := by
      dsimp only [P]; rw [← hsnd, insertCoord_dropCoord]
    rw [← hEq_F]; exact (φ_q.left_inv hw_src).symm
  have hPbP : (Pb ∘ P) =ᶠ[𝓝 (0 : Euc4)] id := by
    have h1 : ∀ᶠ w in 𝓝 (0 : Euc4), Ψbinv (Ψ_bwd (P w, -τ w)) = (P w, -τ w) := by
      have hc : ContinuousAt (fun w : Euc4 => (P w, -τ w)) 0 := hP_cd0.continuousAt.prodMk hτ_cd0.continuousAt.neg
      have hlim : ∀ᶠ y in 𝓝 ((fun w : Euc4 => (P w, -τ w)) 0), Ψbinv (Ψ_bwd y) = y := by
        change ∀ᶠ y in 𝓝 (P 0, -τ 0), _; rw [hP_0, hτ_0]; exact hΨb_left
      exact hc.eventually hlim
    have h2 : ∀ᶠ w in 𝓝 (0 : Euc4), insertCoord k (w, s_p) ∈ φ_p.target := by
      have hc : ContinuousAt (fun w : Euc4 => insertCoord k (w, s_p)) 0 :=
        (insertCoord k).continuous.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
      exact hc.preimage_mem_nhds (φ_p.open_target.mem_nhds (hcb_p hp0_cb))
    filter_upwards [hhit_ev, h1, h2] with w hw_hit hw_bl hw_pt
    have hFb_val : F_bwd (P w, -τ w) = insertCoord k (w, s_p) := by
      dsimp only [F_bwd]; rw [← hw_hit, hΦ_add, neg_add_cancel, hΦ0, φ_p.right_inv hw_pt]
    have hΨb_val : Ψ_bwd (P w, -τ w) = (P w, s_p) := by
      dsimp only [Ψ_bwd]; rw [hFb_val, insertCoord_apply_same]
    rw [hΨb_val] at hw_bl
    have hτb_eq : τb (P w) = -τ w := congrArg Prod.snd hw_bl
    change dropCoord k (F_bwd (P w, τb (P w))) = w
    rw [hτb_eq, hFb_val, dropCoord_insertCoord]
  have hP_fd_raw : HasFDerivAt P (fderiv ℝ P 0) 0 := (hP_cd0.differentiableAt (by simp)).hasFDerivAt
  have hPb_fd_raw : HasFDerivAt Pb (fderiv ℝ Pb 0) (P 0) := by
    rw [hP_0]; exact (hPb_cd0.differentiableAt (by simp)).hasFDerivAt
  have hcomp_id : (fderiv ℝ Pb 0).comp (fderiv ℝ P 0) = ContinuousLinearMap.id ℝ Euc4 :=
    (hPb_fd_raw.comp 0 hP_fd_raw).unique ((hasFDerivAt_id (0 : Euc4)).congr_of_eventuallyEq hPbP)
  have hLP_inj : Function.Injective (fderiv ℝ P 0) := fun v₁ v₂ hEq => by
    have h1 := congrArg (fderiv ℝ Pb 0) hEq
    have h2 : ∀ v, fderiv ℝ Pb 0 (fderiv ℝ P 0 v) = v := fun v =>
      congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp_id
    rwa [h2 v₁, h2 v₂] at h1
  let L_P : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ P 0).toLinearMap
      ⟨hLP_inj, LinearMap.injective_iff_surjective.mp hLP_inj⟩).toContinuousLinearEquiv
  -- Shrink `r_P > 0` so `P, τ` are `C^∞`, `τ w > 0`, `hhit_ev` holds, AND the trajectory stays in `W₀` on `[0, τ w]`!
  have hW₀_tube : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ t ∈ Set.Icc (0 : ℝ) (τ w),
      Φ t (φ_p.symm (insertCoord k (w, s_p))) ∈ W₀ := by
    have hcont : ContinuousOn (fun p : Euc4 × ℝ => Φ p.2 (φ_p.symm (insertCoord k (p.1, s_p))))
        (Metric.ball (0 : Euc4) (r_p / 4) ×ˢ Set.univ) := by
      have hball_sub : MapsTo (fun p : Euc4 × ℝ => insertCoord k (p.1, s_p))
          (Metric.ball (0 : Euc4) (r_p / 4) ×ˢ Set.univ) φ_p.target := fun p hp => by
        apply hcb_p; rw [Metric.mem_closedBall, dist_zero_right]
        have hw : ‖p.1‖ < r_p / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
        calc ‖insertCoord k (p.1, s_p)‖ ≤ ‖p.1‖ + |s_p| := norm_insertCoord_le k _ _
          _ ≤ r_p := by rw [abs_of_pos hsp]; linarith
      exact hΦ_sm.continuous.comp_continuousOn
        (continuousOn_snd.prodMk (φ_p.continuousOn_symm.comp
          ((insertCoord k).continuous.comp (continuous_fst.prodMk continuous_const)).continuousOn hball_sub))
    have hO_W₀ : IsOpen ((Metric.ball (0 : Euc4) (r_p / 4) ×ˢ Set.univ) ∩
        (fun p : Euc4 × ℝ => Φ p.2 (φ_p.symm (insertCoord k (p.1, s_p)))) ⁻¹' W₀) :=
      hcont.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) hW₀_open
    have hK_sub : ({(0 : Euc4)} ×ˢ Set.Icc (0 : ℝ) T₀) ⊆
        (Metric.ball (0 : Euc4) (r_p / 4) ×ˢ Set.univ) ∩
        (fun p : Euc4 × ℝ => Φ p.2 (φ_p.symm (insertCoord k (p.1, s_p)))) ⁻¹' W₀ := by
      rintro ⟨w, t⟩ ⟨hw, ht⟩
      have hw0 : w = 0 := hw; subst hw0
      exact ⟨⟨Metric.mem_ball_self (by linarith), trivial⟩, hγ₀_W₀ t ht⟩
    obtain ⟨U_w, V_t, hUw_open, hVt_open, h0_Uw, hIcc_Vt, hprod_sub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hO_W₀ hK_sub
    have hT₀_in : T₀ ∈ V_t := hIcc_Vt ⟨hT₀.le, le_rfl⟩
    obtain ⟨ε_t, hεt_pos, hεt_sub⟩ := Metric.isOpen_iff.mp hVt_open T₀ hT₀_in
    have hτ_near : ∀ᶠ w in 𝓝 (0 : Euc4), |τ w - T₀| < ε_t := by
      have := hτ_cd0.continuousAt.eventually (Metric.ball_mem_nhds _ hεt_pos)
      rw [hτ_0] at this; exact this.mono fun w hw => by simpa [Metric.mem_ball, Real.dist_eq] using hw
    filter_upwards [hUw_open.mem_nhds (h0_Uw rfl), hτ_near] with w hwU hwτ t ht
    have ht_Vt : t ∈ V_t := by
      by_cases hle : t ≤ T₀
      · exact hIcc_Vt ⟨ht.1, hle⟩
      · push Not at hle
        apply hεt_sub; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 := (abs_lt.mp hwτ).2
        exact ⟨by linarith, by linarith [ht.2]⟩
    exact (hprod_sub (show (w, t) ∈ U_w ×ˢ V_t from ⟨hwU, ht_Vt⟩)).2
  have hτ_pos_ev : ∀ᶠ w in 𝓝 (0 : Euc4), 0 < τ w :=
    hτ_cd0.continuousAt.eventually (by rw [hτ_0]; exact isOpen_Ioi.mem_nhds hT₀)
  have hτ_sm_ev : ∀ᶠ w in 𝓝 (0 : Euc4), ContDiffAt ℝ ∞ τ w := by
    have h1 : ∀ᶠ w in 𝓝 (0 : Euc4), ContDiffAt ℝ ∞ Ψinv (w, s_q) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hΨinv_ev_sm
    exact h1.mono fun w hw =>
      contDiffAt_snd.comp w (hw.comp w (contDiffAt_id.prodMk contDiffAt_const))
  have hP_sm_ev : ∀ᶠ w in 𝓝 (0 : Euc4), ContDiffAt ℝ ∞ P w := by
    have h1 : ∀ᶠ w in 𝓝 (0 : Euc4), ContDiffAt ℝ ∞ F_fwd (w, τ w) :=
      (continuousAt_id.prodMk hτ_cd0.continuousAt).eventually (by change ∀ᶠ p in 𝓝 (0, τ 0), _; rw [hτ_0]; exact hFfwd_ev)
    filter_upwards [h1, hτ_sm_ev] with w hwF hwτ
    exact (dropCoord k).contDiff.contDiffAt.comp w (ContDiffAt.comp (g := F_fwd) w hwF (contDiffAt_id.prodMk hwτ))
  have hall := (((hP_sm_ev.and hτ_sm_ev).and hτ_pos_ev).and hW₀_tube).and hhit_ev
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hall
  let r_P : ℝ := min r₁ (min (r_p / 8) (r_q / 8))
  have hrP_pos : 0 < r_P := lt_min hr₁_pos (lt_min (by linarith) (by linarith))
  have hrP_lt : r_P < min (r_p / 4) (r_q / 4) := by
    have hle : r_P ≤ min (r_p / 8) (r_q / 8) := min_le_right _ _
    exact lt_min (by linarith [hle.trans (min_le_left _ _)]) (by linarith [hle.trans (min_le_right _ _)])
  have hrP_le1 : r_P ≤ r₁ := min_le_left _ _
  refine ⟨P, τ, L_P, r_P, hrP_pos, hrP_lt, ?_, ?_, hP_0, hτ_0, hP_fd_raw, ?_⟩
  · intro w hw; exact (hr₁_sub (Metric.ball_subset_ball hrP_le1 hw)).1.1.1.1.contDiffWithinAt
  · intro w hw; exact (hr₁_sub (Metric.ball_subset_ball hrP_le1 hw)).1.1.1.2.contDiffWithinAt
  · intro w hw
    have h := hr₁_sub (Metric.ball_subset_ball hrP_le1 hw)
    exact ⟨h.1.1.2, h.1.2, h.2⟩

/-- **Endpoint-to-Endpoint Flow Identification (`flow_eq_of_isIntegralCurve_Icc`)**:
If `Φ` is a global flow of `X_cut` and `c` is continuous on `[a, b]` (`a < b`), is an integral curve
of `X_cut` on `(a, b)`, and satisfies `Φ t_start x = c a`, then `Φ (t_start + (t - a)) x = c t` for
every `t ∈ [a, b]` (in particular `Φ (t_start + (b - a)) x = c b`)! -/
lemma flow_eq_of_isIntegralCurve_Icc
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X_cut : SmoothVectorField 5 M}
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_cont : Continuous (Function.uncurry Φ))
    (hΦ_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {a b t_start : ℝ} (hab : a < b) {x : M} {c : ℝ → M}
    (hc_cont : ContinuousOn c (Set.Icc a b))
    (hc_ic : X_cut.IsIntegralCurve c (Set.Ioo a b))
    (hstart : Φ t_start x = c a) :
    ∀ t ∈ Set.Icc a b, Φ (t_start + (t - a)) x = c t := by
  have hIoo_eq : ∀ t₀ ∈ Set.Ioo a b, Φ (t_start + (t₀ - a)) x = c t₀ := by
    intro t₀ ht₀
    let g : ℝ → M := fun t => Φ (t - t₀) (c t₀)
    have hg_ic : X_cut.IsIntegralCurve g (Set.Ioo a b) := by
      refine ⟨(hΦ_cont.comp ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousOn,
        fun t _ e he hge => ?_⟩
      have hd1 := (hΦ_curve (c t₀)).2 (t - t₀) trivial e he hge
      have hsub : HasDerivAt (fun s : ℝ => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      have hcomp : HasDerivAt (fun τ => e (Φ (τ - t₀) (c t₀))) (chartVec e X_cut.toFun (e (Φ (t - t₀) (c t₀)))) t := by
        have h1 := hd1.scomp t hsub
        rwa [one_smul] at h1
      exact hcomp
    have huniq := X_cut.integralCurve_unique_of_Ioo ht₀ hg_ic hc_ic
      (by dsimp [g]; rw [sub_self, hΦ0])
    have hev_a : g =ᶠ[𝓝[>] a] c := by
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      exact huniq t ht
    have hlim_g : Tendsto g (𝓝[>] a) (𝓝 (Φ (a - t₀) (c t₀))) :=
      ((hΦ_cont.comp ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim_c : Tendsto c (𝓝[>] a) (𝓝 (c a)) :=
      (hc_cont a ⟨le_rfl, hab.le⟩).mono_left
        (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hab) Set.Ioo_subset_Icc_self)))
    have ha_eq : Φ (a - t₀) (c t₀) = c a := tendsto_nhds_unique (hlim_g.congr' hev_a) hlim_c
    calc Φ (t_start + (t₀ - a)) x
        = Φ (t₀ - a) (Φ t_start x) := by rw [hΦ_add]; congr 1; ring
      _ = Φ (t₀ - a) (c a) := by rw [hstart]
      _ = Φ (t₀ - a) (Φ (a - t₀) (c t₀)) := by rw [ha_eq]
      _ = c t₀ := by rw [hΦ_add, show (t₀ - a) + (a - t₀) = 0 by ring, hΦ0]
  intro t ht
  by_cases ha : t = a
  · subst ha; simpa using hstart
  · by_cases hb : t = b
    · rw [hb]
      have hev_b : (fun s => Φ (t_start + (s - a)) x) =ᶠ[𝓝[<] b] c := by
        filter_upwards [Ioo_mem_nhdsLT hab] with s hs
        exact hIoo_eq s hs
      have hlim1 : Tendsto (fun s => Φ (t_start + (s - a)) x) (𝓝[<] b) (𝓝 (Φ (t_start + (b - a)) x)) :=
        ((hΦ_cont.comp ((continuous_const.add (continuous_id.sub continuous_const)).prodMk continuous_const)).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      have hlim2 : Tendsto c (𝓝[<] b) (𝓝 (c b)) :=
        (hc_cont b ⟨hab.le, le_rfl⟩).mono_left
          (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
            (Filter.mem_of_superset (Ioo_mem_nhdsLT hab) Set.Ioo_subset_Icc_self)))
      exact tendsto_nhds_unique (hlim1.congr' hev_b) hlim2
    · exact hIoo_eq t ⟨lt_of_le_of_ne ht.1 (Ne.symm ha), lt_of_le_of_ne ht.2 hb⟩

/-- Untouched vertical `γqMap` curve `τ ↦ φ_q.symm (γqMap k s_q (w, τ))` is an integral curve of any
vector field agreeing with `morseGrad2 (k + 1)` on the curve image. -/
lemma gammaQ_vertical_isIntegralCurve_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M}
    {k : Fin 5} {r_q s_q t_a t_b : ℝ}
    (hrq : 0 < r_q) (hsq : 0 < s_q) (hta : -(1 / 4 : ℝ) < t_a) (htb : t_b ≤ 0)
    {φ_q : OpenPartialHomeomorph M Euc5}
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    {w : Euc4} (hw_fit : 2 * ‖w‖ + 2 * s_q < r_q / 2)
    (hX_eq : ∀ τ ∈ Set.Ioo t_a t_b,
      chartVec φ_q X.toFun (γqMap k s_q (joinLastEuc 4 (w, τ))) =
        morseGrad2 (k.1 + 1) (γqMap k s_q (joinLastEuc 4 (w, τ)))) :
    ContinuousOn (fun τ => φ_q.symm (γqMap k s_q (joinLastEuc 4 (w, τ)))) (Set.Icc t_a t_b) ∧
    X.IsIntegralCurve (fun τ => φ_q.symm (γqMap k s_q (joinLastEuc 4 (w, τ)))) (Set.Ioo t_a t_b) := by
  have hexp_half_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [show Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hmem_cb : ∀ τ ∈ Set.Icc t_a t_b, γqMap k s_q (joinLastEuc 4 (w, τ)) ∈ Metric.closedBall (0 : Euc5) r_q := by
    intro τ hτ
    have ht_lo : -(1 / 4 : ℝ) < τ := lt_of_lt_of_le hta hτ.1
    have ht_hi : τ ≤ 0 := le_trans hτ.2 htb
    have habs : |τ| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
    have he2 : Real.exp (2 * |τ|) ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans hexp_half_le2
    have he_s : Real.exp (-2 * τ) ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans hexp_half_le2
    rw [Metric.mem_closedBall, dist_zero_right]
    unfold γqMap; rw [splitLastEuc_joinLastEuc]
    calc ‖insertCoord k (expScale4 k τ w, s_q * Real.exp (-2 * τ))‖
        ≤ ‖expScale4 k τ w‖ + |s_q * Real.exp (-2 * τ)| := norm_insertCoord_le k _ _
      _ ≤ Real.exp (2 * |τ|) * ‖w‖ + s_q * Real.exp (-2 * τ) := by
            rw [abs_of_pos (mul_pos hsq (Real.exp_pos _))]
            linarith [norm_expScale4_le k τ w]
      _ ≤ 2 * ‖w‖ + 2 * s_q := by
            nlinarith only [he2, he_s, norm_nonneg w, hsq]
      _ ≤ r_q := by linarith
  let y : ℝ → Euc5 := fun τ => γqMap k s_q (joinLastEuc 4 (w, τ))
  have hy_cont : Continuous y :=
    (contDiff_γqMap k s_q).continuous.comp ((joinLastEuc 4).continuous.comp (continuous_const.prodMk continuous_id))
  have hc_cont : ContinuousOn (fun τ => φ_q.symm (y τ)) (Set.Icc t_a t_b) :=
    φ_q.continuousOn_symm.comp hy_cont.continuousOn fun τ hτ => hcb_q (hmem_cb τ hτ)
  refine ⟨hc_cont, hc_cont.mono Set.Ioo_subset_Icc_self, fun τ hτ e he hce => ?_⟩
  have hyt : y τ ∈ φ_q.target := hcb_q (hmem_cb τ ⟨hτ.1.le, hτ.2.le⟩)
  have hsrc : φ_q.symm (y τ) ∈ φ_q.source := φ_q.map_target hyt
  have hz_d : HasDerivAt (fun s => joinLastEuc 4 (w, s)) (joinLastEuc 4 (0, 1)) τ :=
    (joinLastEuc 4).hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_const τ w).prodMk (hasDerivAt_id τ))
  have hy_d : HasDerivAt y (chartVec φ_q X.toFun (y τ)) τ := by
    have hd := ((contDiff_γqMap k s_q).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ hz_d
    rw [fderiv_γqMap_vertical k s_q (joinLastEuc 4 (w, τ)), ← hX_eq τ hτ] at hd
    exact hd
  have hd_φq : HasDerivAt (fun s => φ_q (φ_q.symm (y s))) (chartVec φ_q X.toFun (φ_q (φ_q.symm (y τ)))) τ := by
    have hev : (fun s => φ_q (φ_q.symm (y s))) =ᶠ[𝓝 τ] y :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun s hs => φ_q.right_inv (hcb_q (hmem_cb s ⟨hs.1.le, hs.2.le⟩))
    rw [φ_q.right_inv hyt]; exact hy_d.congr_of_eventuallyEq hev
  exact SmoothVectorField.hasDerivAt_chart_of_chart X hφq_ma he
    (hc_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2)) hsrc hce hd_φq

/-- Helper: `γqMap k s_q (joinLastEuc 4 (w, t))` recovers `t` from the `k`-th coordinate `s_q * e^{-2 t}`,
so disjoint time intervals produce disjoint compact sets! -/
lemma disjoint_gammaQ_time_bands
    (k : Fin 5) {s_q : ℝ} (hsq : 0 < s_q) {A₁ A₂ : Set Euc4} {I₁ I₂ : Set ℝ}
    (hI : Disjoint I₁ I₂) :
    Disjoint (γqMap k s_q '' (joinLastEuc 4 '' (A₁ ×ˢ I₁)))
      (γqMap k s_q '' (joinLastEuc 4 '' (A₂ ×ˢ I₂))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨⟨w₁, t₁⟩, ⟨_, ht₁⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨w₂, t₂⟩, ⟨_, ht₂⟩, hEq⟩, hEq2⟩
  have hk := congrArg (fun u : Euc5 => u k) hEq2
  unfold γqMap at hk
  rw [splitLastEuc_joinLastEuc, insertCoord_apply_same, ← hEq, splitLastEuc_joinLastEuc, insertCoord_apply_same] at hk
  have hexp : Real.exp (-2 * t₁) = Real.exp (-2 * t₂) := mul_left_cancel₀ hsq.ne' hk.symm
  have ht_eq : t₁ = t₂ := by linarith [Real.exp_injective hexp]
  exact Set.disjoint_left.mp hI ht₁ (ht_eq ▸ ht₂)

/-- Helper: finite 4-band pasting of `X₁, X₂, X₃, X₄` (each modifying `X` inside pairwise-disjoint compact
sets `K₁, K₂, K₃, K₄`) into a single `SmoothVectorField 5 M`. -/
lemma paste_four_disjoint_vf_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (X X₁ X₂ X₃ X₄ : SmoothVectorField 5 M)
    {K₁ K₂ K₃ K₄ : Set M}
    (h12 : Disjoint K₁ K₂) (h13 : Disjoint K₁ K₃) (h14 : Disjoint K₁ K₄)
    (h23 : Disjoint K₂ K₃) (h24 : Disjoint K₂ K₄) (h34 : Disjoint K₃ K₄)
    (hX₁_out : ∀ x ∉ K₁, X₁.toFun x = X.toFun x)
    (hX₂_out : ∀ x ∉ K₂, X₂.toFun x = X.toFun x)
    (hX₃_out : ∀ x ∉ K₃, X₃.toFun x = X.toFun x)
    (hX₄_out : ∀ x ∉ K₄, X₄.toFun x = X.toFun x) :
    ∃ X_all : SmoothVectorField 5 M,
      (∀ x ∉ K₁ ∪ K₂ ∪ K₃ ∪ K₄, X_all.toFun x = X.toFun x) ∧
      (∀ x ∉ K₂ ∪ K₃ ∪ K₄, X_all.toFun x = X₁.toFun x) ∧
      (∀ x ∉ K₁ ∪ K₃ ∪ K₄, X_all.toFun x = X₂.toFun x) ∧
      (∀ x ∉ K₁ ∪ K₂ ∪ K₄, X_all.toFun x = X₃.toFun x) ∧
      (∀ x ∉ K₁ ∪ K₂ ∪ K₃, X_all.toFun x = X₄.toFun x) ∧
      (∀ x : M, X_all.toFun x = X₁.toFun x ∨ X_all.toFun x = X₂.toFun x ∨
        X_all.toFun x = X₃.toFun x ∨ X_all.toFun x = X₄.toFun x) := by
  let D₁ := X₁.add X.neg
  let D₂ := X₂.add X.neg
  let D₃ := X₃.add X.neg
  let D₄ := X₄.add X.neg
  let X_all : SmoothVectorField 5 M := (((X.add D₁).add D₂).add D₃).add D₄
  have hD : ∀ (Y : SmoothVectorField 5 M) (K : Set M), (∀ x ∉ K, Y.toFun x = X.toFun x) →
      ∀ x ∉ K, (Y.add X.neg).toFun x = 0 := fun Y K hY x hx => by
    change Y.toFun x + (-1 : ℝ) • X.toFun x = 0
    rw [hY x hx, neg_one_smul, add_neg_cancel]
  have hadd_cancel : ∀ (Y : SmoothVectorField 5 M) (x : M),
      X.toFun x + (Y.add X.neg).toFun x = Y.toFun x := fun Y x => by
    change X.toFun x + (Y.toFun x + (-1 : ℝ) • X.toFun x) = Y.toFun x
    rw [neg_one_smul, add_comm (Y.toFun x), ← add_assoc, add_neg_cancel, zero_add]
  have h1 : ∀ x ∉ K₂ ∪ K₃ ∪ K₄, X_all.toFun x = X₁.toFun x := fun x hx => by
    have h2 := hD X₂ K₂ hX₂_out x fun h => hx (Or.inl (Or.inl h))
    have h3 := hD X₃ K₃ hX₃_out x fun h => hx (Or.inl (Or.inr h))
    have h4 := hD X₄ K₄ hX₄_out x fun h => hx (Or.inr h)
    change (((X.toFun x + D₁.toFun x) + D₂.toFun x) + D₃.toFun x) + D₄.toFun x = X₁.toFun x
    rw [h2, h3, h4, add_zero, add_zero, add_zero, hadd_cancel]
  have h2 : ∀ x ∉ K₁ ∪ K₃ ∪ K₄, X_all.toFun x = X₂.toFun x := fun x hx => by
    have h1' := hD X₁ K₁ hX₁_out x fun h => hx (Or.inl (Or.inl h))
    have h3 := hD X₃ K₃ hX₃_out x fun h => hx (Or.inl (Or.inr h))
    have h4 := hD X₄ K₄ hX₄_out x fun h => hx (Or.inr h)
    change (((X.toFun x + D₁.toFun x) + D₂.toFun x) + D₃.toFun x) + D₄.toFun x = X₂.toFun x
    rw [h1', h3, h4, add_zero, add_zero, add_zero, hadd_cancel]
  have h3 : ∀ x ∉ K₁ ∪ K₂ ∪ K₄, X_all.toFun x = X₃.toFun x := fun x hx => by
    have h1' := hD X₁ K₁ hX₁_out x fun h => hx (Or.inl (Or.inl h))
    have h2' := hD X₂ K₂ hX₂_out x fun h => hx (Or.inl (Or.inr h))
    have h4 := hD X₄ K₄ hX₄_out x fun h => hx (Or.inr h)
    change (((X.toFun x + D₁.toFun x) + D₂.toFun x) + D₃.toFun x) + D₄.toFun x = X₃.toFun x
    rw [h1', h2', h4, add_zero, add_zero, add_zero, hadd_cancel]
  have h4 : ∀ x ∉ K₁ ∪ K₂ ∪ K₃, X_all.toFun x = X₄.toFun x := fun x hx => by
    have h1' := hD X₁ K₁ hX₁_out x fun h => hx (Or.inl (Or.inl h))
    have h2' := hD X₂ K₂ hX₂_out x fun h => hx (Or.inl (Or.inr h))
    have h3' := hD X₃ K₃ hX₃_out x fun h => hx (Or.inr h)
    change (((X.toFun x + D₁.toFun x) + D₂.toFun x) + D₃.toFun x) + D₄.toFun x = X₄.toFun x
    rw [h1', h2', h3', add_zero, add_zero, add_zero, hadd_cancel]
  refine ⟨X_all, ?_, h1, h2, h3, h4, ?_⟩
  · intro x hx
    rw [h1 x fun h => hx (by rcases h with ((h | h) | h) <;> [exact Or.inl (Or.inl (Or.inr h)); exact Or.inl (Or.inr h); exact Or.inr h])]
    exact hX₁_out x fun h => hx (Or.inl (Or.inl (Or.inl h)))
  · intro x
    by_cases hx1 : x ∈ K₁
    · exact Or.inl (h1 x fun h => by rcases h with ((h | h) | h); exact Set.disjoint_left.mp h12 hx1 h; exact Set.disjoint_left.mp h13 hx1 h; exact Set.disjoint_left.mp h14 hx1 h)
    · by_cases hx2 : x ∈ K₂
      · exact Or.inr (Or.inl (h2 x fun h => by rcases h with ((h | h) | h); exact hx1 h; exact Set.disjoint_left.mp h23 hx2 h; exact Set.disjoint_left.mp h24 hx2 h))
      · by_cases hx3 : x ∈ K₃
        · exact Or.inr (Or.inr (Or.inl (h3 x fun h => by rcases h with ((h | h) | h); exact hx1 h; exact hx2 h; exact Set.disjoint_left.mp h34 hx3 h)))
        · exact Or.inr (Or.inr (Or.inr (h4 x fun h => by rcases h with ((h | h) | h); exact hx1 h; exact hx2 h; exact hx3 h)))

/-- Helper: positive-time flow of `morseGrad2 (k + 1)` inside `φ_q.symm '' closedBall 0 r_q'`. -/
private lemma flow_morseGrad2_q_pos_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X_cut : SmoothVectorField 5 M}
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_cont : Continuous (Function.uncurry Φ))
    (hΦ_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {k : Fin 5} {r_q' s_q t_in : ℝ} (hsq : 0 < s_q) (ht_in : 0 < t_in)
    {φ_q' : OpenPartialHomeomorph M Euc5}
    (hφq'_ma : φ_q' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_q' : Metric.closedBall (0 : Euc5) r_q' ⊆ φ_q'.target)
    (hφq'_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q', chartVec φ_q' X_cut.toFun y = morseGrad2 (k.1 + 1) y)
    {u : Euc4} (hu_fit : Real.exp (2 * t_in) * ‖u‖ + s_q ≤ r_q') :
    ∀ τ ∈ Set.Icc (0 : ℝ) t_in,
      Φ τ (φ_q'.symm (insertCoord k (u, s_q))) =
        φ_q'.symm (insertCoord k (expScale4 k τ u, s_q * Real.exp (-2 * τ))) := by
  let y : ℝ → Euc5 := fun τ => insertCoord k (expScale4 k τ u, s_q * Real.exp (-2 * τ))
  have hy_cb : ∀ τ ∈ Set.Icc (0 : ℝ) t_in, y τ ∈ Metric.closedBall (0 : Euc5) r_q' := fun τ hτ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : Real.exp (2 * |τ|) ≤ Real.exp (2 * t_in) := Real.exp_le_exp.mpr (by rw [abs_of_nonneg hτ.1]; linarith [hτ.2])
    have h2 : Real.exp (-2 * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
    calc ‖y τ‖ ≤ ‖expScale4 k τ u‖ + |s_q * Real.exp (-2 * τ)| := norm_insertCoord_le k _ _
      _ ≤ Real.exp (2 * |τ|) * ‖u‖ + s_q * Real.exp (-2 * τ) := by
            rw [abs_of_pos (mul_pos hsq (Real.exp_pos _))]; linarith [norm_expScale4_le k τ u]
      _ ≤ Real.exp (2 * t_in) * ‖u‖ + s_q := by nlinarith only [h1, h2, norm_nonneg u, hsq]
      _ ≤ r_q' := hu_fit
  have hy_cont : Continuous y :=
    (insertCoord k).continuous.comp
      (((contDiff_expScale4 k).continuous.comp (continuous_id.prodMk continuous_const)).prodMk
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
  have hc_cont : ContinuousOn (fun τ => φ_q'.symm (y τ)) (Set.Icc 0 t_in) :=
    φ_q'.continuousOn_symm.comp hy_cont.continuousOn fun τ hτ => hcb_q' (hy_cb τ hτ)
  have hy_deriv : ∀ τ : ℝ, HasDerivAt y (morseGrad2 (k.1 + 1) (y τ)) τ := fun τ => by
    have hdu : HasDerivAt (fun s => Real.exp (-2 * s) • projU4 k u) ((-2 * Real.exp (-2 * τ)) • projU4 k u) τ :=
      ((((hasDerivAt_id' τ).const_mul (-2 : ℝ)).exp).smul_const (projU4 k u)).congr_deriv (by congr 1; ring)
    have hdv : HasDerivAt (fun s => Real.exp (2 * s) • projV4 k u) ((2 * Real.exp (2 * τ)) • projV4 k u) τ :=
      ((((hasDerivAt_id' τ).const_mul (2 : ℝ)).exp).smul_const (projV4 k u)).congr_deriv (by congr 1; ring)
    have hds : HasDerivAt (fun s => s_q * Real.exp (-2 * s)) (-2 * (s_q * Real.exp (-2 * τ))) τ :=
      ((((hasDerivAt_id' τ).const_mul (-2 : ℝ)).exp).const_mul s_q).congr_deriv (by ring)
    have hd := (insertCoord k).hasFDerivAt.comp_hasDerivAt τ ((hdu.add hdv).prodMk hds)
    refine hd.congr_deriv ?_
    ext i; refine Fin.succAboveCases k ?_ ?_ i
    · change (insertCoord k (_, _)) k = _; rw [insertCoord_apply_same]; unfold morseGrad2 morseGradVec y
      have hlt : k.1 < k.1 + 1 := Nat.lt_succ_self _
      change -2 * (s_q * Real.exp (-2 * τ)) = 2 * (if k.1 < k.1 + 1 then -(insertCoord k _ k) else _)
      simp only [hlt, ↓reduceIte, insertCoord_apply_same]; ring
    · intro j
      change (insertCoord k (_, _)) (k.succAbove j) = _; rw [insertCoord_apply_succAbove]; unfold morseGrad2 morseGradVec y
      change (-2 * Real.exp (-2 * τ)) * projU4 k u j + (2 * Real.exp (2 * τ)) * projV4 k u j =
        2 * (if (k.succAbove j).1 < k.1 + 1 then -(insertCoord k _ (k.succAbove j)) else insertCoord k _ (k.succAbove j))
      rw [insertCoord_apply_succAbove]
      have hiff : (k.succAbove j).1 < k.1 + 1 ↔ j.1 < k.1 := by
        by_cases hlt : j.castSucc < k
        · rw [Fin.succAbove_of_castSucc_lt k j hlt]; have hj : j.1 < k.1 := hlt; exact ⟨fun _ => hj, fun _ => by omega⟩
        · rw [Fin.succAbove_of_le_castSucc k j (not_lt.mp hlt)]
          have hj : ¬ (j.1 < k.1) := hlt; change j.1 + 1 < k.1 + 1 ↔ j.1 < k.1; omega
      by_cases hj : j.1 < k.1
      · simp only [hiff.mpr hj, projU4_apply, projV4_apply, expScale4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hj, ↓reduceIte]
        ring
      · simp only [mt hiff.mp hj, projU4_apply, projV4_apply, expScale4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hj, ↓reduceIte]
        ring
  have hc_ic : X_cut.IsIntegralCurve (fun τ => φ_q'.symm (y τ)) (Set.Ioo 0 t_in) := by
    refine ⟨hc_cont.mono Set.Ioo_subset_Icc_self, fun τ hτ e he hce => ?_⟩
    have hcb := hy_cb τ ⟨hτ.1.le, hτ.2.le⟩
    have hyt : y τ ∈ φ_q'.target := hcb_q' hcb
    have hsrc : φ_q'.symm (y τ) ∈ φ_q'.source := φ_q'.map_target hyt
    have hd_φq : HasDerivAt (fun s => φ_q' (φ_q'.symm (y s))) (chartVec φ_q' X_cut.toFun (φ_q' (φ_q'.symm (y τ)))) τ := by
      have hev : (fun s => φ_q' (φ_q'.symm (y s))) =ᶠ[𝓝 τ] y :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun s hs => φ_q'.right_inv (hcb_q' (hy_cb s ⟨hs.1.le, hs.2.le⟩))
      rw [φ_q'.right_inv hyt, hφq'_X _ hcb]; exact (hy_deriv τ).congr_of_eventuallyEq hev
    exact SmoothVectorField.hasDerivAt_chart_of_chart X_cut hφq'_ma he
      (hc_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2)) hsrc hce hd_φq
  have hstart : Φ 0 (φ_q'.symm (insertCoord k (u, s_q))) = φ_q'.symm (y 0) := by
    rw [hΦ0]; dsimp only [y]; rw [expScale4_zero, mul_zero, Real.exp_zero, mul_one]
  intro τ hτ
  have := flow_eq_of_isIntegralCurve_Icc hΦ0 hΦ_add hΦ_cont hΦ_curve ht_in hc_cont hc_ic hstart τ hτ
  rw [zero_add, sub_zero] at this
  exact this

private lemma flow_morseGrad2_q_eq_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X X_cut : SmoothVectorField 5 M} {W₀ : Set M}
    (hXcut_eq : ∀ x ∈ W₀, X_cut.toFun x = X.toFun x)
    {Φ : ℝ → M → M} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {k : Fin 5} {r_q s_q : ℝ} (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 4)
    {φ_q : OpenPartialHomeomorph M Euc5}
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    {w_p : Euc4} (hwp_lt : ‖w_p‖ < r_q / 12) {τ_eval : ℝ} (hτ_eval : |τ_eval| < 1 / 4) :
    Φ τ_eval (φ_q.symm (insertCoord k (w_p, s_q))) =
      φ_q.symm (insertCoord k (expScale4 k τ_eval w_p, s_q * Real.exp (-2 * τ_eval))) := by
  let y_q : ℝ → Euc5 := fun τ => γqMap k s_q (joinLastEuc 4 (w_p, τ))
  let c_q : ℝ → M := fun τ => φ_q.symm (y_q τ)
  have hyq_eq : ∀ τ, y_q τ = insertCoord k (expScale4 k τ w_p, s_q * Real.exp (-2 * τ)) := fun τ => by
    dsimp only [y_q, γqMap]; rw [splitLastEuc_joinLastEuc]
  have he_le2 : ∀ τ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4), Real.exp (2 * |τ|) ≤ 2 := fun τ hτ => by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by norm_num, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    exact (Real.exp_le_exp.mpr (by have habs := abs_lt.mpr hτ; linarith)).trans h2
  have hyq_cb : ∀ τ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4), y_q τ ∈ Metric.closedBall (0 : Euc5) r_q := fun τ hτ => by
    rw [hyq_eq τ]
    have h1 : ‖expScale4 k τ w_p‖ ≤ 2 * ‖w_p‖ :=
      (norm_expScale4_le k τ w_p).trans (mul_le_mul_of_nonneg_right (he_le2 τ hτ) (norm_nonneg _))
    have h2 : |s_q * Real.exp (-2 * τ)| ≤ 2 * s_q := by
      rw [abs_of_pos (mul_pos hsq (Real.exp_pos _))]
      have he2 : Real.exp (-2 * τ) ≤ 2 := (Real.exp_le_exp.mpr (by linarith [neg_abs_le τ])).trans (he_le2 τ hτ)
      nlinarith only [he2, hsq]
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖insertCoord k (expScale4 k τ w_p, s_q * Real.exp (-2 * τ))‖
        ≤ ‖expScale4 k τ w_p‖ + |s_q * Real.exp (-2 * τ)| := norm_insertCoord_le k _ _
      _ ≤ 2 * ‖w_p‖ + 2 * s_q := by linarith
      _ ≤ r_q := by linarith
  have hyq_deriv : ∀ τ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4), HasDerivAt y_q (morseGrad2 (k.1 + 1) (y_q τ)) τ := by
    intro τ _
    have hline : HasDerivAt (fun s => joinLastEuc 4 (w_p, s)) (joinLastEuc 4 (0, 1)) τ :=
      (joinLastEuc 4).hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_const τ w_p).prodMk (hasDerivAt_id' τ))
    have hd := ((contDiff_γqMap k s_q).differentiable (by simp) (joinLastEuc 4 (w_p, τ))).hasFDerivAt.comp_hasDerivAt τ hline
    rw [fderiv_γqMap_vertical] at hd
    exact hd
  have hcq_cont : ContinuousOn c_q (Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) := fun τ hτ =>
    ((φ_q.continuousOn_symm.continuousAt (φ_q.open_target.mem_nhds (hcb_q (hyq_cb τ hτ)))).comp
      (hyq_deriv τ hτ).continuousAt).continuousWithinAt
  have hcq_ic : X_cut.IsIntegralCurve c_q (Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) := by
    refine ⟨hcq_cont, fun τ hτ e he hce => ?_⟩
    have hyt : y_q τ ∈ φ_q.target := hcb_q (hyq_cb τ hτ)
    have hsrc : c_q τ ∈ φ_q.source := φ_q.map_target hyt
    have hXcut_ch : chartVec φ_q X_cut.toFun (y_q τ) = morseGrad2 (k.1 + 1) (y_q τ) := by
      have hmemW : c_q τ ∈ W₀ := hφq_W₀ ⟨y_q τ, hyq_cb τ hτ, rfl⟩
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_q (c_q τ) (X_cut.toFun (c_q τ)) = _
      rw [hXcut_eq (c_q τ) hmemW]; exact hφq_X (y_q τ) (hyq_cb τ hτ)
    have hd_φq : HasDerivAt (fun s => φ_q (c_q s)) (chartVec φ_q X_cut.toFun (φ_q (c_q τ))) τ := by
      have hev : (fun s => φ_q (c_q s)) =ᶠ[𝓝 τ] y_q :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun s hs => φ_q.right_inv (hcb_q (hyq_cb s hs))
      rw [φ_q.right_inv hyt, hXcut_ch]; exact (hyq_deriv τ hτ).congr_of_eventuallyEq hev
    exact SmoothVectorField.hasDerivAt_chart_of_chart X_cut hφq_ma he
      (hcq_cont.continuousAt (isOpen_Ioo.mem_nhds hτ)) hsrc hce hd_φq
  have hΦ_ic : X_cut.IsIntegralCurve (fun τ => Φ τ (φ_q.symm (insertCoord k (w_p, s_q)))) (Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :=
    ⟨(hΦ_curve _).1.mono (Set.subset_univ _), fun τ _ e he hce => (hΦ_curve _).2 τ trivial e he hce⟩
  have h0_eq : Φ 0 (φ_q.symm (insertCoord k (w_p, s_q))) = c_q 0 := by
    rw [hΦ0]; dsimp only [c_q]; rw [hyq_eq, expScale4_zero, mul_zero, Real.exp_zero, mul_one]
  have huniq := X_cut.integralCurve_unique_of_Ioo (by norm_num : (0 : ℝ) ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4))
    hΦ_ic hcq_ic h0_eq τ_eval (abs_lt.mp hτ_eval)
  rw [huniq]; dsimp only [c_q]; rw [hyq_eq]

private lemma norm_single_euc4 (j : Fin 4) : ‖(EuclideanSpace.single j (1 : ℝ) : Euc4)‖ = 1 := by
  simp [EuclideanSpace.single]

private lemma matrix4ToCLM_single_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    matrix4ToCLM M (EuclideanSpace.single j (1 : ℝ)) i = M i j := by
  rw [matrix4ToCLM_apply]; simp [EuclideanSpace.single]

private lemma expScale4_zero_vec (k : Fin 5) (t : ℝ) : expScale4 k t 0 = 0 := by
  simp [expScale4]

private lemma continuous_Mpad_of_deriv {M_pad : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {V₂_raw : ℝ × Euc4 → Euc4} {r₂_core : ℝ} (hr₂core_pos : 0 < r₂_core)
    (hMpad_deriv : ∀ w ∈ Metric.ball (0 : Euc4) r₂_core, ∀ t : ℝ,
      HasDerivAt (fun s => matrix4ToCLM (M_pad s) w) (V₂_raw (t, matrix4ToCLM (M_pad t) w)) t) :
    Continuous (fun p : ℝ × Euc4 => matrix4ToCLM (M_pad p.1) p.2) := by
  have hent : ∀ i j : Fin 4, Continuous (fun s : ℝ => M_pad s i j) := fun i j => by
    let v : Euc4 := (r₂_core / 2) • EuclideanSpace.single j (1 : ℝ)
    have hv_ball : v ∈ Metric.ball (0 : Euc4) r₂_core := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), norm_single_euc4, mul_one]
      linarith
    have hcd : Continuous (fun s : ℝ => (matrix4ToCLM (M_pad s) v) i) :=
      continuous_iff_continuousAt.mpr fun s =>
        ((EuclideanSpace.proj i : Euc4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hMpad_deriv v hv_ball s)).continuousAt
    have hval : (fun s : ℝ => M_pad s i j) = fun s => (r₂_core / 2)⁻¹ * (matrix4ToCLM (M_pad s) v) i := by
      funext s; rw [map_smul]
      change M_pad s i j = (r₂_core / 2)⁻¹ * ((r₂_core / 2) * (matrix4ToCLM (M_pad s) (EuclideanSpace.single j 1)) i)
      rw [matrix4ToCLM_single_apply, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hval]; exact continuous_const.mul hcd
  rw [show (fun p : ℝ × Euc4 => matrix4ToCLM (M_pad p.1) p.2) =
      fun p => (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => ∑ j : Fin 4, M_pad p.1 i j * p.2 j) by
    funext p; ext i; exact matrix4ToCLM_apply (M_pad p.1) p.2 i]
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i =>
    continuous_finsetSum _ fun j _ => (hent i j |>.comp continuous_fst).mul
      ((EuclideanSpace.proj j : Euc4 →L[ℝ] ℝ).continuous.comp continuous_snd))

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [show Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ by rw [Real.exp_neg, inv_inv]]
  exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)

private lemma ray_lieDeriv_pos_q_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M} {k : Fin 5} {q : M} {r_q : ℝ}
    {φ_q' : OpenPartialHomeomorph M Euc5}
    (hφq'_ma : φ_q' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_q' : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q'.target)
    (hφq'_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q'.symm y) = F q + morseQuad (k.1 + 1) 5 y)
    (hφq'_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q' X.toFun y = morseGrad2 (k.1 + 1) y)
    {y : Euc5} (hy : y ∈ Metric.ball (0 : Euc5) r_q) (hyne : y ≠ 0) :
    0 < X.lieDeriv F (φ_q'.symm y) := by
  have hy_cb : y ∈ Metric.closedBall (0 : Euc5) r_q := Metric.ball_subset_closedBall hy
  have hyt : y ∈ φ_q'.target := hcb_q' hy_cb
  have hlie := X.lieDeriv_chart hF hφq'_ma hyt
  rw [hlie, hφq'_X y hy_cb]
  have hev : (F ∘ φ_q'.symm) =ᶠ[𝓝 y] fun z => F q + morseQuad (k.1 + 1) 5 z :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz => hφq'_F z (Metric.ball_subset_closedBall hz)
  rw [hev.fderiv_eq, fderiv_const_add, fderiv_morseQuad_morseGrad2]; positivity

/-- Fast metric-space tube lemma on `E × [a, b]` (avoids `Prod.instTopologicalSpace` vs
`Prod.pseudoMetricSpaceMax` `isDefEq` diamonds on `EuclideanSpace ℝ (Fin 4) × ℝ`). -/
lemma metric_tube_Icc_zero {E : Type*} [PseudoMetricSpace E] {f : E × ℝ → ℝ} {x₀ : E} {a b c : ℝ}
    (hf : ∀ s ∈ Set.Icc a b, ContinuousAt f (x₀, s))
    (hlt : ∀ s ∈ Set.Icc a b, f (x₀, s) < c) :
    ∀ᶠ x in 𝓝 x₀, ∀ s ∈ Set.Icc a b, f (x, s) < c := by
  by_cases hab : a ≤ b
  · have hloc : ∀ s ∈ Set.Icc a b, ∃ δ > 0, ∀ x t, dist x x₀ < δ → |t - s| < δ → f (x, t) < c := by
      intro s hs
      have h1 : ∀ᶠ p in 𝓝 (x₀, s), f p < c := (hf s hs).preimage_mem_nhds (isOpen_Iio.mem_nhds (hlt s hs))
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp h1
      refine ⟨δ, hδ_pos, fun x t hx ht => hδ_sub ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hx, by rwa [Real.dist_eq]⟩
    choose δ hδ_pos hδ_lt using fun s : Set.Icc a b => hloc s.1 s.2
    obtain ⟨T, hT_mem, hT_cov⟩ := (isCompact_Icc (a := a) (b := b)).elim_nhds_subcover
      (fun s : ℝ => if h : s ∈ Set.Icc a b then Metric.ball s (δ ⟨s, h⟩) else ∅)
      (fun s hs => by simp only [hs, ↓reduceDIte]; exact Metric.ball_mem_nhds s (hδ_pos ⟨s, hs⟩))
    have hT_ne : T.Nonempty := by
      obtain ⟨s, hsT, _⟩ := Set.mem_iUnion₂.mp (hT_cov ⟨le_rfl, hab⟩)
      exact ⟨s, hsT⟩
    obtain ⟨s_min, hsmin_mem, hsmin_le⟩ := T.exists_min_image
      (fun s => if h : s ∈ Set.Icc a b then δ ⟨s, h⟩ else 1) hT_ne
    have hsmin_I : s_min ∈ Set.Icc a b := hT_mem s_min hsmin_mem
    let r : ℝ := δ ⟨s_min, hsmin_I⟩
    have hr_pos : 0 < r := hδ_pos ⟨s_min, hsmin_I⟩
    filter_upwards [Metric.ball_mem_nhds x₀ hr_pos] with x hx s hs
    obtain ⟨s₀, hs₀T, hs_ball⟩ := Set.mem_iUnion₂.mp (hT_cov hs)
    have hs₀_I : s₀ ∈ Set.Icc a b := hT_mem s₀ hs₀T
    simp only [hs₀_I, ↓reduceDIte] at hs_ball
    have hr_le : r ≤ δ ⟨s₀, hs₀_I⟩ := by
      have h := hsmin_le s₀ hs₀T
      simpa [r, hsmin_I, hs₀_I] using h
    exact hδ_lt ⟨s₀, hs₀_I⟩ x s (lt_of_lt_of_le (Metric.mem_ball.mp hx) hr_le)
      (by simpa [Metric.mem_ball, Real.dist_eq] using hs_ball)
  · exact Filter.Eventually.of_forall fun _ s hs => absurd (hs.1.trans hs.2) hab

private lemma eventually_F_lt_cthr_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M}
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x) (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {q : M} {r_p r_q s_p s_q T₀ R_cap r_P₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q) (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5) (hT₀_gt : (1 / 5 : ℝ) < T₀)
    (hrP₀_pos : 0 < r_P₀)
    (hRcap_sq : 4 * R_cap ^ 2 < (s_q ^ 2 * (Real.exp (72 / 100) - Real.exp (64 / 100))) / 4)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad (k.1 + 1) 5 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ W₀)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (insertCoord k (0, s_p))) = φ_q.symm (insertCoord k (0, s_q)))
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))))
    {τ₀ : Euc4 → ℝ} (hτ₀_sm : ContDiffOn ℝ ∞ τ₀ (Metric.ball (0 : Euc4) r_P₀)) (hτ₀_0 : τ₀ 0 = T₀) :
    ∀ᶠ w in 𝓝 (0 : Euc4), ∀ t ∈ Set.Icc (0 : ℝ) (τ₀ w - 18 / 100),
      F (Φ₀ t (φ_p.symm (insertCoord k (w, s_p)))) < F q - s_q ^ 2 * Real.exp (64 / 100) - 4 * R_cap ^ 2 := by
  let c_thr : ℝ := F q - s_q ^ 2 * Real.exp (64 / 100) - 4 * R_cap ^ 2
  have hexp_gap : Real.exp (64 / 100 : ℝ) < Real.exp (72 / 100 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  have hF_γ₀_18 : F (Φ₀ (T₀ - 18 / 100) (φ_p.symm (insertCoord k (0, s_p)))) = F q - s_q ^ 2 * Real.exp (72 / 100) := by
    have huniq := flow_morseGrad2_q_eq_5d hXcut₀_eq hΦ₀0 hΦ₀_curve hsq (by linarith only [hsq, hsq_lt]) hφq_ma hcb_q hφq_W₀ hφq_X
      (w_p := 0) (by rw [norm_zero]; positivity) (by norm_num : |-(18 / 100 : ℝ)| < 1 / 4)
    have hstep : Φ₀ (T₀ - 18 / 100) (φ_p.symm (insertCoord k (0, s_p))) =
        Φ₀ (-(18 / 100 : ℝ)) (φ_q.symm (insertCoord k (0, s_q))) := by
      rw [← hγ₀_end, hΦ₀_add]; congr 1; ring
    rw [hstep, huniq, expScale4_zero_vec]
    have hcb : insertCoord k (0, s_q * Real.exp (-2 * -(18 / 100 : ℝ))) ∈ Metric.closedBall (0 : Euc5) r_q := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have he2 : Real.exp (-2 * -(18 / 100 : ℝ)) ≤ 2 := (Real.exp_le_exp.mpr (by norm_num)).trans exp_half_le_two
      calc ‖insertCoord k (0, s_q * Real.exp (-2 * -(18 / 100 : ℝ)))‖
          ≤ ‖(0 : Euc4)‖ + |s_q * Real.exp (-2 * -(18 / 100 : ℝ))| := norm_insertCoord_le k _ _
        _ = s_q * Real.exp (-2 * -(18 / 100 : ℝ)) := by rw [norm_zero, zero_add, abs_of_pos (mul_pos hsq (Real.exp_pos _))]
        _ ≤ r_q := by nlinarith only [he2, hsq, hsq_lt]
    rw [hφq_F _ hcb, morseQuad_q_insertCoord, map_zero, map_zero, norm_zero, zero_pow (by norm_num)]
    have he4 : Real.exp (-2 * -(18 / 100 : ℝ)) ^ 2 = Real.exp (72 / 100) := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, he4]; ring
  have hF_γ₀_mono : MonotoneOn (fun t : ℝ => F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p))))) (Set.Icc (0 : ℝ) T₀) := by
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) T₀,
        HasDerivAt (fun s => F (Φ₀ s (φ_p.symm (insertCoord k (0, s_p)))))
          (X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p))))) t := fun t ht => by
      have hd1 := (hΦ₀_curve (φ_p.symm (insertCoord k (0, s_p)))).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)
      have hlie : X_cut₀.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))) =
          X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))) := by
        change mfderivReal 5 F _ (X_cut₀.toFun _) = mfderivReal 5 F _ (X.toFun _); rw [hXcut₀_eq _ (hγ₀_W₀ t ht)]
      rwa [hlie] at hd1
    exact monotoneOn_of_deriv_nonneg (convex_Icc 0 T₀)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hγ₀_pos t (interior_subset ht)).le)
  have hcont : ContinuousOn (fun p : Euc4 × ℝ => F (Φ₀ p.2 (φ_p.symm (insertCoord k (p.1, s_p)))))
      (Metric.ball (0 : Euc4) (r_p / 4) ×ˢ Set.univ) := by
    have hsub : MapsTo (fun p : Euc4 × ℝ => insertCoord k (p.1, s_p)) (Metric.ball (0 : Euc4) (r_p / 4) ×ˢ Set.univ) φ_p.target := fun p hp => by
      apply hcb_p; rw [Metric.mem_closedBall, dist_zero_right]
      have hw : ‖p.1‖ < r_p / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
      calc ‖insertCoord k (p.1, s_p)‖ ≤ ‖p.1‖ + |s_p| := norm_insertCoord_le k _ _
        _ ≤ r_p := by rw [abs_of_pos hsp]; linarith only [hw, hsp_lt, hrp]
    exact hF.continuous.comp_continuousOn (hΦ₀_sm.continuous.comp_continuousOn
      (continuousOn_snd.prodMk (φ_p.continuousOn_symm.comp
        ((insertCoord k).continuous.comp (continuous_fst.prodMk continuous_const)).continuousOn hsub)))
  have hO : IsOpen ((Metric.ball (0 : Euc4) (r_p / 4) ×ˢ Set.univ) ∩
      (fun p : Euc4 × ℝ => F (Φ₀ p.2 (φ_p.symm (insertCoord k (p.1, s_p))))) ⁻¹' Set.Iio c_thr) :=
    hcont.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) isOpen_Iio
  have hsub : ({(0 : Euc4)} ×ˢ Set.Icc (0 : ℝ) (T₀ - 18 / 100)) ⊆
      ((Metric.ball (0 : Euc4) (r_p / 4) ×ˢ Set.univ) ∩
        (fun p : Euc4 × ℝ => F (Φ₀ p.2 (φ_p.symm (insertCoord k (p.1, s_p))))) ⁻¹' Set.Iio c_thr) := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩; have hw0 : w = 0 := hw; subst hw0
    refine ⟨⟨Metric.mem_ball_self (by positivity), trivial⟩, ?_⟩
    have hle := hF_γ₀_mono ⟨ht.1, by linarith only [ht.2]⟩ ⟨by linarith only [hT₀_gt], by linarith only [hT₀_gt]⟩ ht.2
    dsimp only at hle
    change F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))) < c_thr
    have hgap : 4 * R_cap ^ 2 < s_q ^ 2 * Real.exp (72 / 100) - s_q ^ 2 * Real.exp (64 / 100) := by
      have hpos : 0 < s_q ^ 2 * (Real.exp (72 / 100) - Real.exp (64 / 100)) :=
        mul_pos (sq_pos_of_pos hsq) (sub_pos.mpr hexp_gap)
      nlinarith only [hRcap_sq, hpos]
    rw [hF_γ₀_18] at hle; dsimp only [c_thr]; linarith only [hle, hgap]
  obtain ⟨U_w, V_t, hUw_open, hVt_open, h0_Uw, hIcc_Vt, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hO hsub
  obtain ⟨ε_t, hεt_pos, hεt_sub⟩ := Metric.isOpen_iff.mp hVt_open (T₀ - 18 / 100) (hIcc_Vt ⟨by linarith only [hT₀_gt], le_rfl⟩)
  have hτ_near : ∀ᶠ w in 𝓝 (0 : Euc4), |τ₀ w - T₀| < ε_t := by
    have := (hτ₀_sm.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP₀_pos))).eventually
      (Metric.ball_mem_nhds _ hεt_pos)
    rw [hτ₀_0] at this; exact this.mono fun w hw => by simpa [Metric.mem_ball, Real.dist_eq] using hw
  filter_upwards [hUw_open.mem_nhds (h0_Uw rfl), hτ_near] with w hwU hwτ t ht
  have ht_Vt : t ∈ V_t := by
    by_cases hle : t ≤ T₀ - 18 / 100
    · exact hIcc_Vt ⟨ht.1, hle⟩
    · push Not at hle; apply hεt_sub; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hle, hεt_pos], by linarith only [(abs_lt.mp hwτ).2, ht.2]⟩
  exact (hprod (show (w, t) ∈ U_w ×ˢ V_t from ⟨hwU, ht_Vt⟩)).2

private lemma exists_R1_inner_of_band1_5d
    {P₀ : Euc4 → Euc4} {τ₀ : Euc4 → ℝ} {E_in L_adj : Euc4 ≃L[ℝ] Euc4}
    {H₁ H₁inv : ℝ × Euc4 → Euc4}
    {r_P₀ r_adj r₁_dom R₁ R_cap r_p s_p r_q T₀ : ℝ}
    (hrP₀_pos : 0 < r_P₀) (hradj_pos : 0 < r_adj) (hr₁dom_pos : 0 < r₁_dom)
    (hR₁_pos : 0 < R₁) (hR₁_lt : R₁ < R_cap)
    (hrp : 0 < r_p) (hsp : 0 < s_p) (hrq : 0 < r_q) (hT₀_gt : (1 / 5 : ℝ) < T₀)
    (hP₀_sm : ContDiffOn ℝ ∞ P₀ (Metric.ball (0 : Euc4) r_P₀)) (hP₀_0 : P₀ 0 = 0)
    (hτ₀_sm : ContDiffOn ℝ ∞ τ₀ (Metric.ball (0 : Euc4) r_P₀)) (hτ₀_0 : τ₀ 0 = T₀)
    (hPadj_sm : ContDiffOn ℝ ∞ (fun u => P₀ (E_in u)) (Metric.ball (0 : Euc4) r_adj))
    (hPadj_fd : HasFDerivAt (fun u => P₀ (E_in u)) L_adj.toContinuousLinearMap 0)
    (hH₁_sm : ContDiff ℝ ∞ H₁) (hH₁inv_sm : ContDiff ℝ ∞ H₁inv)
    (hH₁_linv : ∀ t w, H₁inv (t, H₁ (t, w)) = w) (hH₁_zero : ∀ t, H₁ (t, 0) = 0)
    {Q_ev : Euc4 → Prop} (hQ_ev : ∀ᶠ w in 𝓝 (0 : Euc4), Q_ev w) :
    ∃ R₁_inner : ℝ, 0 < R₁_inner ∧ R₁_inner < R₁ ∧ R₁_inner < R_cap ∧
      ∀ z ∈ Metric.closedBall (0 : Euc4) R₁_inner,
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H₁ (s, H₁inv (1, z))‖ ≤ R₁ / 2) ∧
        ∃ u ∈ Metric.ball (0 : Euc4) r₁_dom,
          P₀ (E_in u) = H₁inv (1, z) ∧
          E_in u ∈ Metric.ball (0 : Euc4) r_P₀ ∧
          ‖E_in u‖ < min (r_p / 8) s_p ∧
          ‖P₀ (E_in u)‖ < r_q / 12 ∧
          (1 / 5 : ℝ) < τ₀ (E_in u) ∧
          Q_ev (E_in u) := by
  let P_adj : Euc4 → Euc4 := fun u => P₀ (E_in u)
  have hPadj_0 : P_adj 0 = 0 := by dsimp [P_adj]; rw [map_zero, hP₀_0]
  have hPadj_at : ContDiffAt ℝ ∞ P_adj 0 :=
    hPadj_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hradj_pos))
  have hPadj_strict := hPadj_at.hasStrictFDerivAt' hPadj_fd (by simp)
  obtain ⟨P_adj_inv, hPadj_inv_0, hPadj_inv_cont, hPadj_rinv⟩ :
      ∃ P_adj_inv : Euc4 → Euc4,
        P_adj_inv 0 = 0 ∧ ContinuousAt P_adj_inv 0 ∧ ∀ᶠ y in 𝓝 (0 : Euc4), P_adj (P_adj_inv y) = y := by
    refine ⟨hPadj_at.localInverse hPadj_fd (by simp), ?_, ?_, ?_⟩
    · have := hPadj_at.localInverse_apply_image hPadj_fd (by simp); rwa [hPadj_0] at this
    · have := (hPadj_at.to_localInverse hPadj_fd (by simp)).continuousAt; rwa [hPadj_0] at this
    · have := hPadj_strict.eventually_right_inverse; rwa [hPadj_0] at this
  have hH₁inv_0 : H₁inv (1, 0) = 0 := by
    have := hH₁_linv 1 0; rwa [hH₁_zero 1] at this
  have hH₁inv_cont : ContinuousAt (fun z : Euc4 => H₁inv (1, z)) 0 :=
    (hH₁inv_sm.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
  let g_u : Euc4 → Euc4 := fun z => P_adj_inv (H₁inv (1, z))
  have hgu_0 : g_u 0 = 0 := by dsimp [g_u]; rw [hH₁inv_0, hPadj_inv_0]
  have hgu_cont : ContinuousAt g_u 0 :=
    ContinuousAt.comp (g := P_adj_inv) (f := fun z => H₁inv (1, z))
      (show ContinuousAt P_adj_inv (H₁inv (1, 0)) by rw [hH₁inv_0]; exact hPadj_inv_cont) hH₁inv_cont
  have hg_tube : ∀ᶠ z in 𝓝 (0 : Euc4), ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H₁ (s, H₁inv (1, z))‖ ≤ R₁ / 2 := by
    have hcd : ContDiff ℝ ∞ (fun p : Euc4 × ℝ => H₁ (p.2, H₁inv (1, p.1))) :=
      hH₁_sm.comp (contDiff_snd.prodMk (hH₁inv_sm.comp (contDiff_const.prodMk contDiff_fst)))
    have hcont : Continuous (fun p : Euc4 × ℝ => ‖H₁ (p.2, H₁inv (1, p.1))‖) :=
      continuous_norm.comp hcd.continuous
    refine (metric_tube_Icc_zero (fun s _ => hcont.continuousAt) (fun s _ => by
      rw [hH₁inv_0, hH₁_zero, norm_zero]; positivity)).mono fun z hz s hs => (hz s hs).le
  have hg_u_dom : ∀ᶠ z in 𝓝 (0 : Euc4), g_u z ∈ Metric.ball (0 : Euc4) r₁_dom :=
    hgu_cont.preimage_mem_nhds (by rw [hgu_0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁dom_pos))
  have hg_rinv : ∀ᶠ z in 𝓝 (0 : Euc4), P_adj (g_u z) = H₁inv (1, z) :=
    hH₁inv_cont.eventually (p := fun y => P_adj (P_adj_inv y) = y) (by dsimp only; rw [hH₁inv_0]; exact hPadj_rinv)
  have hg_Ein_cont : ContinuousAt (fun z : Euc4 => E_in (g_u z)) 0 :=
    E_in.continuous.continuousAt.comp hgu_cont
  have hg_Ein_0 : E_in (g_u 0) = 0 := by rw [hgu_0, map_zero]
  have hg_P₀_ball : ∀ᶠ z in 𝓝 (0 : Euc4), E_in (g_u z) ∈ Metric.ball (0 : Euc4) r_P₀ :=
    hg_Ein_cont.preimage_mem_nhds (by rw [hg_Ein_0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP₀_pos))
  have hg_Ein_sm : ∀ᶠ z in 𝓝 (0 : Euc4), ‖E_in (g_u z)‖ < min (r_p / 8) s_p :=
    (continuous_norm.continuousAt.comp hg_Ein_cont).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (by change ‖E_in (g_u 0)‖ < _; rw [hg_Ein_0, norm_zero]; exact lt_min (by positivity) hsp))
  have hg_P₀_sm : ∀ᶠ z in 𝓝 (0 : Euc4), ‖P₀ (E_in (g_u z))‖ < r_q / 12 := by
    have hc : ContinuousAt (fun w : Euc4 => ‖P₀ w‖) 0 :=
      continuous_norm.continuousAt.comp (hP₀_sm.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP₀_pos)))
    have h1 : ∀ᶠ w in 𝓝 (0 : Euc4), ‖P₀ w‖ < r_q / 12 :=
      hc.preimage_mem_nhds (isOpen_Iio.mem_nhds (by change ‖P₀ 0‖ < r_q / 12; rw [hP₀_0, norm_zero]; positivity))
    exact hg_Ein_cont.eventually (p := fun w => ‖P₀ w‖ < r_q / 12) (by dsimp only; rw [hg_Ein_0]; exact h1)
  have hg_τ : ∀ᶠ z in 𝓝 (0 : Euc4), (1 / 5 : ℝ) < τ₀ (E_in (g_u z)) := by
    have h1 : ∀ᶠ w in 𝓝 (0 : Euc4), (1 / 5 : ℝ) < τ₀ w :=
      (hτ₀_sm.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP₀_pos))).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by rwa [hτ₀_0]))
    exact hg_Ein_cont.eventually (p := fun w => (1 / 5 : ℝ) < τ₀ w) (by dsimp only; rw [hg_Ein_0]; exact h1)
  have hg_Q : ∀ᶠ z in 𝓝 (0 : Euc4), Q_ev (E_in (g_u z)) :=
    hg_Ein_cont.eventually (p := Q_ev) (by dsimp only; rw [hg_Ein_0]; exact hQ_ev)
  have hev : ∀ᶠ z in 𝓝 (0 : Euc4),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H₁ (s, H₁inv (1, z))‖ ≤ R₁ / 2) ∧
      g_u z ∈ Metric.ball (0 : Euc4) r₁_dom ∧
      P_adj (g_u z) = H₁inv (1, z) ∧
      E_in (g_u z) ∈ Metric.ball (0 : Euc4) r_P₀ ∧
      ‖E_in (g_u z)‖ < min (r_p / 8) s_p ∧
      ‖P₀ (E_in (g_u z))‖ < r_q / 12 ∧
      (1 / 5 : ℝ) < τ₀ (E_in (g_u z)) ∧
      Q_ev (E_in (g_u z)) := by
    filter_upwards [hg_tube, hg_u_dom, hg_rinv, hg_P₀_ball, hg_Ein_sm, hg_P₀_sm, hg_τ, hg_Q]
      with z a1 a2 a3 a4 a5 a6 a7 a8 using ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨r_in, hrin_pos, hrin_sub⟩ := Metric.mem_nhds_iff.mp hev
  let R₁_inner : ℝ := min (r_in / 2) (R₁ / 2)
  have hR₁in_pos : 0 < R₁_inner := lt_min (by positivity) (by positivity)
  refine ⟨R₁_inner, hR₁in_pos, lt_of_le_of_lt (min_le_right _ _) (by linarith only [hR₁_pos]),
    lt_trans (lt_of_le_of_lt (min_le_right _ _) (by linarith only [hR₁_pos])) hR₁_lt, ?_⟩
  intro z hz
  have hzb : z ∈ Metric.ball (0 : Euc4) r_in := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz; rw [Metric.mem_ball, dist_zero_right]
    have h1 : R₁_inner ≤ r_in / 2 := min_le_left _ _
    linarith only [hz, h1, hrin_pos]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hrin_sub hzb
  exact ⟨a1, g_u z, a2, a3, a4, a5, a6, a7, a8⟩

/-- Helper bundling the 4-band straightened vector field, flow, and core data for `exists_straighten_poincare_to_id_5d`
so the 9-segment orbit trace runs in a small, fast elaboration context. -/
structure FourBandStraightenData
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (F : M → ℝ) (X X_cut₀ : SmoothVectorField 5 M) (W₀ : Set M)
    (Φ₀ : ℝ → M → M) (k : Fin 5) (q : M) (r_p r_q s_p s_q T₀ : ℝ)
    (φ_p φ_q : OpenPartialHomeomorph M Euc5) where
  P₀ : Euc4 → Euc4
  τ₀ : Euc4 → ℝ
  r_P₀ : ℝ
  hrP₀_pos : 0 < r_P₀
  hP₀_0 : P₀ 0 = 0
  hτ₀_0 : τ₀ 0 = T₀
  hP₀_hit : ∀ w ∈ Metric.ball (0 : Euc4) r_P₀,
    0 < τ₀ w ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (τ₀ w), Φ₀ t (φ_p.symm (insertCoord k (w, s_p))) ∈ W₀) ∧
    Φ₀ (τ₀ w) (φ_p.symm (insertCoord k (w, s_p))) = φ_q.symm (insertCoord k (P₀ w, s_q))
  t_in : ℝ
  htin_pos : 0 < t_in
  hetin_pos : Real.exp (2 * t_in) = 5
  hetin_neg : Real.exp (-2 * t_in) = 1 / 5
  E_in : Euc4 ≃L[ℝ] Euc4
  hEin_eq : ∀ u, E_in u = expScale4 k t_in u
  R_cap : ℝ
  hRcap_pos : 0 < R_cap
  hRcap_rq : R_cap ≤ r_q / 24
  su : Bool
  sv : Bool
  φ_q' : OpenPartialHomeomorph M Euc5
  hφq'_ma : φ_q' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M
  hcb_q' : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q'.target
  hφq'_symm : ∀ y, φ_q'.symm y = φ_q.symm ((signFlip5 k su sv).symm y)
  hφq'_img_cb : ∀ r > 0, φ_q'.symm '' Metric.closedBall (0 : Euc5) r = φ_q.symm '' Metric.closedBall (0 : Euc5) r
  hφq'_img_ball : φ_q'.symm '' Metric.ball (0 : Euc5) (r_q / 2) = φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2)
  hφq'_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q'.symm y) = F q + morseQuad (k.1 + 1) 5 y
  hφq'_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q' X.toFun y = morseGrad2 (k.1 + 1) y
  H₁ : ℝ × Euc4 → Euc4
  V₁ : ℝ × Euc4 → Euc4
  R₁ : ℝ
  hR₁_pos : 0 < R₁
  hR₁_lt : R₁ < R_cap
  r₁_dom : ℝ
  hH₁_sm : ContDiff ℝ ∞ H₁
  hH₁_deriv : ∀ t w, HasDerivAt (fun s => H₁ (s, w)) (V₁ (t, H₁ (t, w))) t → True
  hH₁_deriv_raw : ∀ w ∈ Metric.closedBall (0 : Euc4) (R₁ / 2),
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H₁ (s, w)‖ ≤ R₁ / 2 →
      HasDerivAt (fun τ => H₁ (τ, w)) (V₁ (s, H₁ (s, w))) s
  hH₁_0 : ∀ w, H₁ (0, w) = w
  hH₁_zero : ∀ t, H₁ (t, 0) = 0
  M_pad : ℝ → Matrix (Fin 4) (Fin 4) ℝ
  V₂ : ℝ × Euc4 → Euc4
  R₂ : ℝ
  hR₂_pos : 0 < R₂
  hR₂_lt : R₂ < R_cap
  r₂_core : ℝ
  hMpad_cont : Continuous (fun p : ℝ × Euc4 => matrix4ToCLM (M_pad p.1) p.2)
  hMpad_0 : ∀ t, matrix4ToCLM (M_pad t) 0 = 0
  hMpad_start : ∀ w, matrix4ToCLM (M_pad 0) w = w
  hMpad_deriv_V₂ : ∀ w ∈ Metric.ball (0 : Euc4) r₂_core,
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖matrix4ToCLM (M_pad s) w‖ ≤ R₂ / 2 →
      HasDerivAt (fun τ => matrix4ToCLM (M_pad τ) w) (V₂ (s, matrix4ToCLM (M_pad s) w)) s
  P₂ : Euc4 → Euc4
  hP₂_eq : ∀ u, P₂ u = matrix4ToCLM (M_pad 1) (signFlip4 k su sv (H₁ (1, P₀ (E_in u))))
  hP₂_0 : P₂ 0 = 0
  H₃ : ℝ × Euc4 → Euc4
  V₃ : ℝ × Euc4 → Euc4
  R₃ : ℝ
  hR₃_pos : 0 < R₃
  hR₃_lt : R₃ < R_cap
  r₃_lin : ℝ
  hH₃_sm : ContDiff ℝ ∞ H₃
  hH₃_deriv_V₃ : ∀ w : Euc4, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H₃ (s, w)‖ ≤ R₃ / 2 →
    HasDerivAt (fun τ => H₃ (τ, w)) (V₃ (s, H₃ (s, w))) s
  hH₃_0 : ∀ w, H₃ (0, w) = w
  hH₃_zero : ∀ t, H₃ (t, 0) = 0
  hH₃_cancel : ∀ u ∈ Metric.ball (0 : Euc4) r₃_lin, H₃ (1, P₂ u) = u
  r_eq0 : ℝ
  hreq0_pos : 0 < r_eq0
  hreq0_cap : 2 * r_eq0 ≤ R_cap
  T_base : ℝ
  hTbase_pos : 0 < T_base
  Δ : Euc4 → ℝ
  hΔ_eq : ∀ u, Δ u = T_base - τ₀ (E_in u)
  hΔ_nn : ∀ u ∈ Metric.ball (0 : Euc4) (3 * r_eq0), 0 ≤ Δ u
  X₁ : SmoothVectorField 5 M
  X₂ : SmoothVectorField 5 M
  X₃ : SmoothVectorField 5 M
  X₄ : SmoothVectorField 5 M
  X_str : SmoothVectorField 5 M
  X_str_cut : SmoothVectorField 5 M
  K₁ : Set M
  K₂ : Set M
  K₃ : Set M
  K₄ : Set M
  K_str : Set M
  hK₁_eq : K₁ = φ_q.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R₁ ×ˢ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)))))
  hK₁_eq' : K₁ = φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R₁ ×ˢ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)))))
  hK₂_eq : K₂ = φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R₂ ×ˢ Set.Icc (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ)))))
  hK₃_eq : K₃ = φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R₃ ×ˢ Set.Icc (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ)))))
  hK₄_eq : K₄ = φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) (2 * r_eq0) ×ˢ Set.Icc (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ)))))
  hKstr_eq : K_str = K₁ ∪ K₂ ∪ K₃ ∪ K₄
  hKstr_cpt : IsCompact K_str
  hK₁_ball : K₁ ⊆ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2)
  hK₂_ball : K₂ ⊆ φ_q'.symm '' Metric.ball (0 : Euc5) (r_q / 2)
  hK₃_ball : K₃ ⊆ φ_q'.symm '' Metric.ball (0 : Euc5) (r_q / 2)
  hK₄_ball : K₄ ⊆ φ_q'.symm '' Metric.ball (0 : Euc5) (r_q / 2)
  hKstr_ball : K_str ⊆ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2)
  hKstr_disj_inner : Disjoint K_str (φ_q.symm '' Metric.closedBall (0 : Euc5) ((102 / 100 : ℝ) * s_q))
  h12 : Disjoint K₁ K₂
  h13 : Disjoint K₁ K₃
  h14 : Disjoint K₁ K₄
  h23 : Disjoint K₂ K₃
  h24 : Disjoint K₂ K₄
  h34 : Disjoint K₃ K₄
  hXstr_out : ∀ x ∉ K_str, X_str.toFun x = X.toFun x
  hXstr_1 : ∀ x ∉ K₂ ∪ K₃ ∪ K₄, X_str.toFun x = X₁.toFun x
  hXstr_2 : ∀ x ∉ K₁ ∪ K₃ ∪ K₄, X_str.toFun x = X₂.toFun x
  hXstr_3 : ∀ x ∉ K₁ ∪ K₂ ∪ K₄, X_str.toFun x = X₃.toFun x
  hXstr_4 : ∀ x ∉ K₁ ∪ K₂ ∪ K₃, X_str.toFun x = X₄.toFun x
  hXstr_pos : ∀ x : M, 0 < X.lieDeriv F x → 0 < X_str.lieDeriv F x
  hXstr_zero : ∀ x : M, X.lieDeriv F x = 0 → X_str.lieDeriv F x = 0
  hXstrcut_eq : ∀ x ∈ W₀, X_str_cut.toFun x = X_str.toFun x
  hX₁_ic : ∀ γ : ℝ → Euc4, (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (V₁ (s, γ s)) s) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ ≤ R₁) →
    X₁.IsIntegralCurve (fun τ => φ_q.symm (γqMap k s_q (joinLastEuc 4 (γ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ))), τ))))
      (Set.Ioo (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)))
  hX₂_ic : ∀ γ : ℝ → Euc4, (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (V₂ (s, γ s)) s) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ ≤ R₂) →
    X₂.IsIntegralCurve (fun τ => φ_q'.symm (γqMap k s_q (joinLastEuc 4 (γ ((τ - -(12 / 100 : ℝ)) / (-(10 / 100 : ℝ) - -(12 / 100 : ℝ))), τ))))
      (Set.Ioo (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ)))
  hX₃_ic : ∀ γ : ℝ → Euc4, (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (V₃ (s, γ s)) s) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ ≤ R₃) →
    X₃.IsIntegralCurve (fun τ => φ_q'.symm (γqMap k s_q (joinLastEuc 4 (γ ((τ - -(8 / 100 : ℝ)) / (-(6 / 100 : ℝ) - -(8 / 100 : ℝ))), τ))))
      (Set.Ioo (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ)))
  hX₄_ic : ∀ w ∈ Metric.closedBall (0 : Euc4) r_eq0, ∃ σ : ℝ → ℝ,
    ContinuousOn σ (Set.Icc 0 ((-(2 / 100 : ℝ) - -(4 / 100 : ℝ)) + Δ w)) ∧
    σ 0 = -(4 / 100 : ℝ) ∧ σ ((-(2 / 100 : ℝ) - -(4 / 100 : ℝ)) + Δ w) = -(2 / 100 : ℝ) ∧
    (∀ s ∈ Set.Ioo 0 ((-(2 / 100 : ℝ) - -(4 / 100 : ℝ)) + Δ w), σ s ∈ Set.Ioo (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ))) ∧
    X₄.IsIntegralCurve (fun s => φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w, σ s))))
      (Set.Ioo 0 ((-(2 / 100 : ℝ) - -(4 / 100 : ℝ)) + Δ w))
  hγq_tgt_of_band : ∀ {R a b : ℝ}, 0 < R → R ≤ R_cap → -(1 / 4 : ℝ) < a → b ≤ 0 →
    ∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a b)),
      z ∈ Metric.ball (0 : Euc5) (r_q / 2) ∧ z ∈ φ_q'.target
  hS4_cb : ∀ R : ℝ, signFlip4 k su sv '' Metric.closedBall (0 : Euc4) R = Metric.closedBall (0 : Euc4) R
  Φ_str : ℝ → M → M
  hΦs0 : ∀ x, Φ_str 0 x = x
  hΦs_add : ∀ s t x, Φ_str s (Φ_str t x) = Φ_str (s + t) x
  hΦs_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ_str)
  hΦs_curve : ∀ x, X_str_cut.IsIntegralCurve (fun t => Φ_str t x) Set.univ
  r_eq : ℝ
  hreq_pos : 0 < r_eq
  hreq_sub : ∀ w ∈ Metric.ball (0 : Euc4) r_eq,
    let u := E_in.symm w
    w ∈ Metric.ball (0 : Euc4) r_P₀ ∧
    u ∈ Metric.ball (0 : Euc4) r₁_dom ∧
    u ∈ Metric.ball (0 : Euc4) r₃_lin ∧
    u ∈ Metric.closedBall (0 : Euc4) r_eq0 ∧
    5 * ‖u‖ + s_q ≤ (102 / 100 : ℝ) * s_q ∧
    (1 / 5 : ℝ) < τ₀ w ∧
    ‖P₀ w‖ < min (r_q / 12) (R₁ / 2) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H₁ (s, P₀ w)‖ ≤ R₁ / 2) ∧
    ‖signFlip4 k su sv (H₁ (1, P₀ (E_in u)))‖ < min r₂_core (R₂ / 2) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖matrix4ToCLM (M_pad s) (signFlip4 k su sv (H₁ (1, P₀ (E_in u))))‖ ≤ R₂ / 2) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H₃ (s, P₂ u)‖ ≤ R₃ / 2) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (τ₀ w - 18 / 100), Φ₀ t (φ_p.symm (insertCoord k (w, s_p))) ∉ K_str)

/-- Companion backward-tracing bundle for `FourBandStraightenData` (kept small & separate for fast elaboration). -/
structure FourBandBackData
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M}
    {Φ₀ : ℝ → M → M} {k : Fin 5} {q : M} {r_p r_q s_p s_q T₀ : ℝ}
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q) where
  H₁inv : ℝ × Euc4 → Euc4
  R₁_inner : ℝ
  hRcap_bounds : D.R_cap ≤ s_q / 200 ∧
    4 * D.R_cap ^ 2 < (s_q ^ 2 * (Real.exp (72 / 100) - Real.exp (64 / 100))) / 4 ∧
    0 < R₁_inner ∧ R₁_inner < D.R₁ ∧ R₁_inner < D.R_cap ∧
    D.R₂ < R₁_inner ∧ D.R₃ < R₁_inner ∧ 2 * D.r_eq0 < R₁_inner
  hH₁_extra : (∀ t w, H₁inv (t, D.H₁ (t, w)) = w) ∧
    (∀ t z, D.H₁ (t, H₁inv (t, z)) = z) ∧
    (∀ u ∈ Metric.ball (0 : Euc4) D.r₁_dom, projU4 k u = 0 → projU4 k (D.H₁ (1, D.P₀ (D.E_in u))) = 0)
  hV₁_props : ContDiff ℝ ∞ D.V₁ ∧
    (∀ t w, t ∉ Set.Ioo (0 : ℝ) 1 → D.V₁ (t, w) = 0) ∧
    (∀ t w, D.R₁ ≤ ‖w‖ → D.V₁ (t, w) = 0) ∧
    (∀ t w, projV4 k (D.V₁ (t, w)) = 0) ∧
    (∀ t, D.V₁ (t, 0) = 0)
  hV₂_props : ContDiff ℝ ∞ D.V₂ ∧
    (∀ t w, t ∉ Set.Ioo (0 : ℝ) 1 → D.V₂ (t, w) = 0) ∧
    (∀ t w, D.R₂ ≤ ‖w‖ → D.V₂ (t, w) = 0) ∧
    (∀ t w, projU4 k w = 0 → projU4 k (D.V₂ (t, w)) = 0) ∧
    (∀ t, D.V₂ (t, 0) = 0)
  hV₃_props : ContDiff ℝ ∞ D.V₃ ∧
    (∀ t w, t ∉ Set.Ioo (0 : ℝ) 1 → D.V₃ (t, w) = 0) ∧
    (∀ t w, D.R₃ ≤ ‖w‖ → D.V₃ (t, w) = 0) ∧
    (∀ t w, projU4 k w = 0 → projU4 k (D.V₃ (t, w)) = 0) ∧
    (∀ t, D.V₃ (t, 0) = 0)
  hX₄_F_bounds : (∀ x : M, ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ D.X₄.toFun x = α • X.toFun x) ∧
    (∀ x ∈ D.K_str, F q - s_q ^ 2 * Real.exp (64 / 100) - 4 * D.R_cap ^ 2 ≤ F x) ∧
    (∀ x ∈ D.K_str, F x ≤ F q - s_q ^ 2 + 4 * D.R_cap ^ 2)
  hR₁inner_back : ∀ z ∈ Metric.closedBall (0 : Euc4) R₁_inner,
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖D.H₁ (s, H₁inv (1, z))‖ ≤ D.R₁ / 2) ∧
    ∃ u ∈ Metric.ball (0 : Euc4) D.r₁_dom,
      D.P₀ (D.E_in u) = H₁inv (1, z) ∧
      D.E_in u ∈ Metric.ball (0 : Euc4) D.r_P₀ ∧
      ‖D.E_in u‖ < min (r_p / 8) s_p ∧
      ‖D.P₀ (D.E_in u)‖ < r_q / 12 ∧
      (1 / 5 : ℝ) < D.τ₀ (D.E_in u) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (D.τ₀ (D.E_in u) - 18 / 100),
        Φ₀ t (φ_p.symm (insertCoord k (D.E_in u, s_p))) ∉ D.K_str)

set_option maxHeartbeats 800000 in
lemma build_four_band_data_5d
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
    {k : Fin 5} {q : M} {r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hT₀ : 0 < T₀)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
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
      ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0) :
    Nonempty (Σ D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q, FourBandBackData D) := by
  classical
  -- Step 1: Extract the initial smooth Poincaré map `P₀, τ₀, L₀` at `(s_p, s_q)`!
  obtain ⟨P₀, τ₀, L₀, r_P₀, hrP₀_pos, hrP₀_lt, hP₀_sm, hτ₀_sm, hP₀_0, hτ₀_0, hP₀_fd, hP₀_hit⟩ :=
    exists_poincare_map_5d hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
      hsp (by linarith) hsq (by linarith) hT₀ hφp_ma hφq_ma hcb_p hcb_q hφp_W₀ hφq_W₀ hφp_X hφq_X hγ₀_W₀ hγ₀_end
  have htrans₀ : ∀ w : Euc4, projU4 k w = 0 → projV4 k (L₀ w) = 0 → w = 0 :=
    htrans P₀ τ₀ L₀ r_P₀ hrP₀_pos hP₀_0 hτ₀_0 hP₀_fd (fun w hw => (hP₀_hit w hw).2.2)
  -- Check `1 / 5 < T₀` automatically from `hφpq_disj`!
  have hT₀_gt : (1 / 5 : ℝ) < T₀ := by
    by_contra hle; push Not at hle
    have huniq := flow_morseGrad2_q_eq_5d hXcut₀_eq hΦ₀0 hΦ₀_curve hsq (by linarith) hφq_ma hcb_q hφq_W₀ hφq_X
      (w_p := 0) (by rw [norm_zero]; positivity) (by rw [abs_neg, abs_of_pos hT₀]; linarith : |-T₀| < 1 / 4)
    have hback : Φ₀ (-T₀) (φ_q.symm (insertCoord k (0, s_q))) = φ_p.symm (insertCoord k (0, s_p)) := by
      rw [← hγ₀_end, hΦ₀_add, neg_add_cancel, hΦ₀0]
    rw [hback] at huniq
    have hp_in : φ_p.symm (insertCoord k (0, s_p)) ∈ φ_p.symm '' Metric.closedBall (0 : Euc5) r_p :=
      ⟨_, by rw [Metric.mem_closedBall, dist_zero_right]; calc ‖insertCoord k (0, s_p)‖ ≤ ‖(0 : Euc4)‖ + |s_p| := norm_insertCoord_le k _ _
        _ ≤ r_p := by rw [norm_zero, zero_add, abs_of_pos hsp]; linarith, rfl⟩
    have hq_in : φ_q.symm (insertCoord k (expScale4 k (-T₀) 0, s_q * Real.exp (-2 * -T₀))) ∈
        φ_q.symm '' Metric.closedBall (0 : Euc5) r_q := by
      refine ⟨_, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hexp0 : expScale4 k (-T₀) 0 = 0 := by simp [expScale4]
      rw [hexp0]
      have he2 : Real.exp (2 * T₀) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          rw [show Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ by rw [Real.exp_neg, inv_inv]]
          exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
        exact (Real.exp_le_exp.mpr (by linarith)).trans h2
      calc ‖insertCoord k (0, s_q * Real.exp (-2 * -T₀))‖ ≤ ‖(0 : Euc4)‖ + |s_q * Real.exp (-2 * -T₀)| := norm_insertCoord_le k _ _
        _ = s_q * Real.exp (2 * T₀) := by rw [norm_zero, zero_add, abs_of_pos (mul_pos hsq (Real.exp_pos _))]; ring_nf
        _ ≤ r_q := by nlinarith only [he2, hsq, hsq_lt]
    exact Set.disjoint_left.mp hφpq_disj hp_in (huniq ▸ hq_in)
  -- Step 2: Shift input coordinates by `E_in := expScale4CLE k t_in` where `t_in := Real.log 5 / 2` (`e^{-2 t_in} = 1/5`)!
  let t_in : ℝ := Real.log 5 / 2
  have htin_pos : 0 < t_in := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hetin_pos : Real.exp (2 * t_in) = 5 := by
    dsimp [t_in]; rw [show 2 * (Real.log 5 / 2) = Real.log 5 by ring, Real.exp_log (by norm_num)]
  have hetin_neg : Real.exp (-2 * t_in) = 1 / 5 := by
    rw [show -2 * t_in = -(2 * t_in) by ring, Real.exp_neg, hetin_pos]; norm_num
  let E_in : Euc4 ≃L[ℝ] Euc4 := expScale4CLE' k t_in
  have hEin_norm : ∀ u : Euc4, ‖E_in u‖ ≤ 5 * ‖u‖ := fun u => by
    calc ‖expScale4 k t_in u‖ ≤ Real.exp (2 * |t_in|) * ‖u‖ := norm_expScale4_le k t_in u
      _ = 5 * ‖u‖ := by rw [abs_of_pos htin_pos, hetin_pos]
  let P_adj : Euc4 → Euc4 := fun u => P₀ (E_in u)
  let L_adj : Euc4 ≃L[ℝ] Euc4 := E_in.trans L₀
  let r_adj : ℝ := r_P₀ / 6
  have hradj_pos : 0 < r_adj := by positivity
  have hEin_ball : ∀ u ∈ Metric.ball (0 : Euc4) r_adj, E_in u ∈ Metric.ball (0 : Euc4) r_P₀ := fun u hu => by
    rw [Metric.mem_ball, dist_zero_right] at hu ⊢
    calc ‖E_in u‖ ≤ 5 * ‖u‖ := hEin_norm u
      _ < r_P₀ := by dsimp [r_adj] at hu; linarith
  have hPadj_sm : ContDiffOn ℝ ∞ P_adj (Metric.ball (0 : Euc4) r_adj) :=
    hP₀_sm.comp E_in.contDiff.contDiffOn hEin_ball
  have hPadj_0 : P_adj 0 = 0 := by dsimp [P_adj]; rw [map_zero, hP₀_0]
  have hPadj_fd : HasFDerivAt P_adj L_adj.toContinuousLinearMap 0 := by
    have h1 : HasFDerivAt P₀ L₀.toContinuousLinearMap (E_in 0) := by rwa [map_zero]
    exact h1.comp 0 E_in.hasFDerivAt
  have htrans_adj : ∀ u : Euc4, projU4 k u = 0 → projV4 k (L_adj u) = 0 → u = 0 := by
    intro u hu hv
    have hEu : projU4 k (E_in u) = 0 := by
      change projU4 k (expScale4 k t_in u) = 0
      dsimp only [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, hu, smul_zero, smul_zero, add_zero]
    have h0 : E_in u = 0 := htrans₀ (E_in u) hEu hv
    exact E_in.injective (by rwa [map_zero])
  -- Uniform maximum spatial radius `R_max_F` ensuring `F` on Bands 1–4 strictly exceeds `F (γ₀ (T₀ - 18/100))`!
  have hexp_gap : Real.exp (64 / 100 : ℝ) < Real.exp (72 / 100 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  let R_cap : ℝ := min (r_q / 24) (min (s_q / 200) (Real.sqrt ((s_q ^ 2 * (Real.exp (72 / 100) - Real.exp (64 / 100))) / 32)))
  have hRcap_pos : 0 < R_cap :=
    lt_min (by positivity) (lt_min (by positivity) (Real.sqrt_pos.mpr (div_pos (mul_pos (sq_pos_of_pos hsq) (sub_pos.mpr hexp_gap)) (by norm_num))))
  have hRcap_sq : 4 * R_cap ^ 2 < (s_q ^ 2 * (Real.exp (72 / 100) - Real.exp (64 / 100))) / 4 := by
    have h1 : R_cap ≤ Real.sqrt ((s_q ^ 2 * (Real.exp (72 / 100) - Real.exp (64 / 100))) / 32) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : R_cap ^ 2 ≤ (s_q ^ 2 * (Real.exp (72 / 100) - Real.exp (64 / 100))) / 32 := by
      calc R_cap ^ 2 ≤ (Real.sqrt ((s_q ^ 2 * (Real.exp (72 / 100) - Real.exp (64 / 100))) / 32)) ^ 2 :=
            pow_le_pow_left₀ hRcap_pos.le h1 2
        _ = (s_q ^ 2 * (Real.exp (72 / 100) - Real.exp (64 / 100))) / 32 :=
            Real.sq_sqrt (div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hexp_gap.le)) (by norm_num))
    linarith [mul_pos (sq_pos_of_pos hsq) (sub_pos.mpr hexp_gap)]
  have hV_thresh : 0 < (2 / 100 : ℝ) * (2 * Real.exp (-1) * s_q ^ 2) / (2 * Real.exp 1) := by positivity
  -- Band 1 (`I₁ = [-16/100, -14/100]`): Step 2A vertical shear on `P_adj`!
  obtain ⟨H₁, H₁inv, V₁_raw, r₁_core, r₁_dom, hr₁core_pos, _, hr₁dom_pos, hr₁dom_lt,
    hH₁_sm, hH₁inv_sm, hV₁raw_sm, hH₁_linv, hH₁_rinv, hH₁_deriv, hH₁_0, hV₁raw_time, _, _, hV₁raw_presV, hH₁_zero, hP_in_core, hH₁_presU, _⟩ :=
    exists_poincare_step2A_vertical_shear_euc4 k hradj_pos hRcap_pos hPadj_sm hPadj_0 hPadj_fd htrans_adj
  obtain ⟨V₁, R₁, hR₁_pos, hR₁_lt, hV₁_sm, hV₁_time, hV₁_space, hV₁_eq, hV₁_small, hV₁_scale⟩ :=
    exists_spatial_cutoff_small_vf_euc4 hV₁raw_sm hV₁raw_time hRcap_pos hV_thresh
  have hV₁_presV : ∀ t w, projV4 k (V₁ (t, w)) = 0 := fun t w => by
    obtain ⟨c, _, hc⟩ := hV₁_scale t w; rw [hc, map_smul, hV₁raw_presV, smul_zero]
  have hV₁_zero : ∀ t, V₁ (t, 0) = 0 := fun t => by
    obtain ⟨c, _, hc⟩ := hV₁_scale t 0
    have h0 : V₁_raw (t, 0) = 0 := by
      have hd1 := hH₁_deriv t 0; rw [hH₁_zero t] at hd1
      have hd2 : HasDerivAt (fun s => H₁ (s, 0)) 0 t := by
        simpa [hH₁_zero] using hasDerivAt_const t (0 : Euc4)
      exact hd1.unique hd2
    rw [hc, h0, smul_zero]
  -- Threshold `c_thr` and `R₁_inner` (pulled into standalone helpers to keep `build_four_band_data_5d` fast)!
  have hF_lt_cthr := eventually_F_lt_cthr_5d hF hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
    hrp hrq hsp hsp_lt hsq hsq_lt hT₀_gt hrP₀_pos hRcap_sq hφq_ma hcb_p hcb_q hφq_W₀ hφq_F hφq_X hγ₀_W₀ hγ₀_end hγ₀_pos hτ₀_sm hτ₀_0
  obtain ⟨R₁_inner, hR₁inner_pos, hR₁inner_R₁, hR₁inner_lt, hR₁inner_cthr⟩ :=
    exists_R1_inner_of_band1_5d hrP₀_pos hradj_pos hr₁dom_pos hR₁_pos hR₁_lt hrp hsp hrq hT₀_gt
      hP₀_sm hP₀_0 hτ₀_sm hτ₀_0 hPadj_sm hPadj_fd hH₁_sm hH₁inv_sm hH₁_linv hH₁_zero hF_lt_cthr
  have hV₁_bd : ∀ s w, ‖w‖ ≤ R₁ →
      (-(14 / 100 : ℝ) - -(16 / 100 : ℝ))⁻¹ * (2 * Real.exp 1 * ‖w‖ * ‖V₁ (s, w)‖) < 2 * Real.exp (-1) * s_q ^ 2 := by
    intro s w hw
    have h1 := hV₁_small s w hw
    have hsub : (-(14 / 100 : ℝ) - -(16 / 100 : ℝ)) = 2 / 100 := by ring
    rw [hsub]
    have h2 : 2 * Real.exp 1 * (‖w‖ * ‖V₁ (s, w)‖) < (2 / 100 : ℝ) * (2 * Real.exp (-1) * s_q ^ 2) := by
      have := (lt_div_iff₀ (show (0 : ℝ) < 2 * Real.exp 1 by positivity)).mp h1; linarith
    have h3 : (2 / 100 : ℝ)⁻¹ * (2 * Real.exp 1 * ‖w‖ * ‖V₁ (s, w)‖) =
        (2 * Real.exp 1 * (‖w‖ * ‖V₁ (s, w)‖)) / (2 / 100) := by ring
    rw [h3, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 / 100)]; linarith
  obtain ⟨X₁, K₁, hK₁_eq, hK₁_cpt, hK₁_ball, hX₁_out, hX₁_pos, hX₁_zero, hX₁_ic⟩ :=
    exists_gammaQ_collar_twist_5d hF hrq hsq hR₁_pos (t₀ := -(16 / 100 : ℝ)) (t₁ := -(14 / 100 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by have : R₁ < r_q / 24 := lt_of_lt_of_le hR₁_lt (min_le_left _ _); linarith)
      hφq_ma hcb_q hφq_F hφq_X V₁ hV₁_sm hV₁_time hV₁_space hV₁_bd
  -- Compute `P₁(u) := H₁ (1, P_adj u)` and its invertible block-lower derivative `L₁` at `0`, then sign-flip `φ_q`!
  let P₁ : Euc4 → Euc4 := fun u => H₁ (1, P_adj u)
  have hP₁_0 : P₁ 0 = 0 := by dsimp [P₁]; rw [hPadj_0, hH₁_zero]
  have hP₁_sm : ContDiffOn ℝ ∞ P₁ (Metric.ball (0 : Euc4) r₁_dom) :=
    (hH₁_sm.comp (contDiff_const.prodMk contDiff_id)).contDiffOn.comp
      (hPadj_sm.mono (Metric.ball_subset_ball hr₁dom_lt.le)) (Set.mapsTo_univ _ _)
  have hH₁_d0 : HasFDerivAt (fun z : Euc4 => H₁ (1, z)) (fderiv ℝ (fun z => H₁ (1, z)) 0) 0 :=
    ((hH₁_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0).hasFDerivAt
  have hH₁i_d0 : HasFDerivAt (fun z : Euc4 => H₁inv (1, z)) (fderiv ℝ (fun z => H₁inv (1, z)) 0) 0 :=
    ((hH₁inv_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0).hasFDerivAt
  have hH₁_d_inj : Function.Injective (fderiv ℝ (fun z => H₁ (1, z)) 0) := by
    have hcomp : (fderiv ℝ (fun z => H₁inv (1, z)) 0).comp (fderiv ℝ (fun z => H₁ (1, z)) 0) = ContinuousLinearMap.id ℝ Euc4 := by
      have h0 : H₁ (1, 0) = 0 := hH₁_zero 1
      have hH₁i_at : HasFDerivAt (fun z => H₁inv (1, z)) (fderiv ℝ (fun z => H₁inv (1, z)) 0) (H₁ (1, 0)) := by
        rw [h0]; exact hH₁i_d0
      have h1 : HasFDerivAt ((fun z => H₁inv (1, z)) ∘ (fun z => H₁ (1, z)))
          ((fderiv ℝ (fun z => H₁inv (1, z)) 0).comp (fderiv ℝ (fun z => H₁ (1, z)) 0)) 0 :=
        hH₁i_at.comp 0 hH₁_d0
      have h2 : ((fun z => H₁inv (1, z)) ∘ fun z => H₁ (1, z)) = id := funext (hH₁_linv 1)
      rw [h2] at h1; exact h1.unique (hasFDerivAt_id (0 : Euc4))
    intro v₁ v₂ hEq
    have h1 := congrArg (fderiv ℝ (fun z => H₁inv (1, z)) 0) hEq
    have h2 : ∀ v, fderiv ℝ (fun z => H₁inv (1, z)) 0 (fderiv ℝ (fun z => H₁ (1, z)) 0 v) = v := fun v =>
      congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
    rwa [h2 v₁, h2 v₂] at h1
  let dH₁ : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun z => H₁ (1, z)) 0).toLinearMap
      ⟨hH₁_d_inj, LinearMap.injective_iff_surjective.mp hH₁_d_inj⟩).toContinuousLinearEquiv
  let L₁_raw : Euc4 ≃L[ℝ] Euc4 := L_adj.trans dH₁
  have hP₁_fd : HasFDerivAt P₁ L₁_raw.toContinuousLinearMap 0 := by
    have hH₁_at : HasFDerivAt (fun z => H₁ (1, z)) dH₁.toContinuousLinearMap (P_adj 0) := by
      rw [hPadj_0]; exact hH₁_d0
    exact hH₁_at.comp 0 hPadj_fd
  have hL₁_raw_low : IsBlockLower4 k (clmToMatrix4 L₁_raw.toContinuousLinearMap) := by
    intro i j hi hj
    -- For `v = e_j` (`k ≤ j`), `projU4 k e_j = 0`, so `t ↦ projU4 k (P₁ (t • e_j)) = 0` for small `t`, hence `(L₁_raw e_j) i = 0`!
    let ej : Euc4 := EuclideanSpace.single j (1 : ℝ)
    have hej_u : projU4 k ej = 0 := by
      ext m; rw [projU4_apply]; by_cases hm : m.1 < k.1
      · simp only [hm, ↓reduceIte]
        have hne : m ≠ j := fun h => by subst h; omega
        simp [ej, EuclideanSpace.single, hne]
      · simp only [hm, ↓reduceIte]; rfl
    have hev0 : (fun t : ℝ => projU4 k (P₁ (t • ej))) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : Euc4) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • ej ∈ Metric.ball (0 : Euc4) r₁_dom :=
        (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
          (by change Metric.ball (0 : Euc4) r₁_dom ∈ 𝓝 ((0 : ℝ) • ej); rw [zero_smul]
              exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁dom_pos))
      filter_upwards [h1] with t ht
      exact hH₁_presU (t • ej) ht (by rw [map_smul, hej_u, smul_zero])
    have hd1 : HasDerivAt (fun t : ℝ => projU4 k (P₁ (t • ej))) (projU4 k (L₁_raw ej)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => t • ej) ej 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const ej
      have hP₁_at : HasFDerivAt P₁ L₁_raw.toContinuousLinearMap ((0 : ℝ) • ej) := by
        rw [zero_smul]; exact hP₁_fd
      have hcomp1 := hP₁_at.comp_hasDerivAt (0 : ℝ) hlin
      exact (projU4 k).hasFDerivAt.comp_hasDerivAt 0 hcomp1
    have h0 : projU4 k (L₁_raw ej) = 0 := hd1.unique ((hasDerivAt_const (0 : ℝ) (0 : Euc4)).congr_of_eventuallyEq hev0)
    have hi_val := congrArg (fun u : Euc4 => u i) h0
    rw [projU4_apply] at hi_val; simp only [hi, ↓reduceIte] at hi_val
    exact hi_val
  have hL₁_raw_det : (clmToMatrix4 L₁_raw.toContinuousLinearMap).det ≠ 0 := by
    have hmul : clmToMatrix4 L₁_raw.toContinuousLinearMap * clmToMatrix4 L₁_raw.symm.toContinuousLinearMap = 1 := by
      rw [← clmToMatrix4_comp]
      have : L₁_raw.toContinuousLinearMap.comp L₁_raw.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ Euc4 := by
        ext x; simp
      rw [this, clmToMatrix4_id]
    intro h0; have := congrArg Matrix.det hmul; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  obtain ⟨su, sv, hM₁'_low, hM₁'_A, hM₁'_D⟩ := exists_signFlip4_pos_block_dets k _ hL₁_raw_low hL₁_raw_det
  -- Sign-flip `φ_q ↦ φ_q' := φ_q.trans (signFlip5 k su sv)`! Preserves `closedBall`, `morseQuad`, `morseGrad2`!
  let S5 : Euc5 ≃L[ℝ] Euc5 := signFlip5 k su sv
  let S4 : Euc4 ≃L[ℝ] Euc4 := signFlip4 k su sv
  let φ_q' : OpenPartialHomeomorph M Euc5 := φ_q.trans S5.toHomeomorph.toOpenPartialHomeomorph
  obtain ⟨hφq'_ma, _, hφq'_tgt, hφq'_to, hφq'_symm, hφq'_cv⟩ := compose_chart_cle_5d φ_q hφq_ma S5
  have hcb_q' : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q'.target := fun y hy => by
    rw [hφq'_tgt]; refine ⟨S5.symm y, hcb_q ?_, S5.apply_symm_apply y⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    have hinv : ‖S5.symm y‖ = ‖y‖ := by rw [← signFlip5_norm k su sv (S5.symm y), S5.apply_symm_apply]
    linarith
  have hφq'_img_cb : ∀ r > 0, φ_q'.symm '' Metric.closedBall (0 : Euc5) r = φ_q.symm '' Metric.closedBall (0 : Euc5) r := fun r _ => by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; rw [hφq'_symm]
      refine ⟨S5.symm y, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      have hinv : ‖S5.symm y‖ = ‖y‖ := by rw [← signFlip5_norm k su sv (S5.symm y), S5.apply_symm_apply]
      linarith
    · rintro ⟨z, hz, rfl⟩; refine ⟨S5 z, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢; rw [signFlip5_norm]; exact hz
      · rw [hφq'_symm, S5.symm_apply_apply]
  have hφq'_img_ball : φ_q'.symm '' Metric.ball (0 : Euc5) (r_q / 2) = φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; rw [hφq'_symm]; refine ⟨S5.symm y, ?_, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      have hinv : ‖S5.symm y‖ = ‖y‖ := by rw [← signFlip5_norm k su sv (S5.symm y), S5.apply_symm_apply]
      linarith
    · rintro ⟨z, hz, rfl⟩; refine ⟨S5 z, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right] at hz ⊢; rw [signFlip5_norm]; exact hz
      · rw [hφq'_symm, S5.symm_apply_apply]
  have hφq'_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q'.symm y) = F q + morseQuad (k.1 + 1) 5 y := fun y hy => by
    rw [hφq'_symm]
    have hsy : S5.symm y ∈ Metric.closedBall (0 : Euc5) r_q := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      have hinv : ‖S5.symm y‖ = ‖y‖ := by rw [← signFlip5_norm k su sv (S5.symm y), S5.apply_symm_apply]
      linarith
    rw [hφq_F _ hsy, ← signFlip5_morseQuad k su sv (S5.symm y), S5.apply_symm_apply]
  have hφq'_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q' X.toFun y = morseGrad2 (k.1 + 1) y := fun y hy => by
    rw [hφq'_cv X y (hcb_q' hy)]
    have hsy : S5.symm y ∈ Metric.closedBall (0 : Euc5) r_q := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      have hinv : ‖S5.symm y‖ = ‖y‖ := by rw [← signFlip5_norm k su sv (S5.symm y), S5.apply_symm_apply]
      linarith
    rw [hφq_X _ hsy, signFlip5_morseGrad2 k su sv (S5.symm y), S5.apply_symm_apply]
  -- Now in `φ_q'`: `P₁'(u) := S4 (P₁ u)` has `L₁ := L₁_raw.trans S4` with positive block dets!
  let L₁ : Euc4 ≃L[ℝ] Euc4 := L₁_raw.trans S4
  have hL₁_mat : clmToMatrix4 L₁.toContinuousLinearMap =
      clmToMatrix4 S4.toContinuousLinearMap * clmToMatrix4 L₁_raw.toContinuousLinearMap :=
    clmToMatrix4_comp S4.toContinuousLinearMap L₁_raw.toContinuousLinearMap
  have hL₁_low : IsBlockLower4 k (clmToMatrix4 L₁.toContinuousLinearMap) := hL₁_mat ▸ hM₁'_low
  have hL₁_A : 0 < (upperLeftBlock4 k (clmToMatrix4 L₁.toContinuousLinearMap)).det := hL₁_mat ▸ hM₁'_A
  have hL₁_D : 0 < (lowerRightBlock4 k (clmToMatrix4 L₁.toContinuousLinearMap)).det := hL₁_mat ▸ hM₁'_D
  -- Band 2 (`I₂ = [-12/100, -10/100]`): Step 2B block-lower linear path on `L₁`!
  obtain ⟨V₂_raw, M_pad, r₂_core, hr₂core_pos, _, hV₂raw_sm, hV₂raw_time, _, hV₂raw_presU, hV₂raw_zero, hMpad_0, hMpad_start, hMpad_end, hMpad_deriv⟩ :=
    exists_poincare_step2B_block_lower_euc4 k hRcap_pos L₁ hL₁_low hL₁_A hL₁_D
  obtain ⟨V₂, R₂, hR₂_pos, hR₂_inner, hV₂_sm, hV₂_time, hV₂_space, hV₂_eq, hV₂_small, hV₂_scale⟩ :=
    exists_spatial_cutoff_small_vf_euc4 hV₂raw_sm hV₂raw_time hR₁inner_pos hV_thresh
  have hR₂_lt : R₂ < R_cap := lt_trans hR₂_inner hR₁inner_lt
  have hV₂_presU : ∀ t w, projU4 k w = 0 → projU4 k (V₂ (t, w)) = 0 := fun t w hw => by
    obtain ⟨c, _, hc⟩ := hV₂_scale t w; rw [hc, map_smul, hV₂raw_presU t w hw, smul_zero]
  have hV₂_zero : ∀ t, V₂ (t, 0) = 0 := fun t => by
    obtain ⟨c, _, hc⟩ := hV₂_scale t 0; rw [hc, hV₂raw_zero t, smul_zero]
  have hV₂_bd : ∀ s w, ‖w‖ ≤ R₂ →
      (-(10 / 100 : ℝ) - -(12 / 100 : ℝ))⁻¹ * (2 * Real.exp 1 * ‖w‖ * ‖V₂ (s, w)‖) < 2 * Real.exp (-1) * s_q ^ 2 := by
    intro s w hw
    have h1 := hV₂_small s w hw
    have hsub : (-(10 / 100 : ℝ) - -(12 / 100 : ℝ)) = 2 / 100 := by ring
    rw [hsub]
    have h2 : 2 * Real.exp 1 * (‖w‖ * ‖V₂ (s, w)‖) < (2 / 100 : ℝ) * (2 * Real.exp (-1) * s_q ^ 2) := by
      have := (lt_div_iff₀ (show (0 : ℝ) < 2 * Real.exp 1 by positivity)).mp h1; linarith
    have h3 : (2 / 100 : ℝ)⁻¹ * (2 * Real.exp 1 * ‖w‖ * ‖V₂ (s, w)‖) =
        (2 * Real.exp 1 * (‖w‖ * ‖V₂ (s, w)‖)) / (2 / 100) := by ring
    rw [h3, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 / 100)]; linarith
  obtain ⟨X₂, K₂, hK₂_eq, hK₂_cpt, hK₂_ball, hX₂_out, hX₂_pos, hX₂_zero, hX₂_ic⟩ :=
    exists_gammaQ_collar_twist_5d hF hrq hsq hR₂_pos (t₀ := -(12 / 100 : ℝ)) (t₁ := -(10 / 100 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by have : R₂ < r_q / 24 := lt_of_lt_of_le hR₂_lt (min_le_left _ _); linarith)
      hφq'_ma hcb_q' hφq'_F hφq'_X V₂ hV₂_sm hV₂_time hV₂_space hV₂_bd
  -- Band 3 (`I₃ = [-8/100, -6/100]`): Step 2C small-ball straightening on `P₂(u) := L₁.symm (S4 (P₁ u))`!
  let P₂ : Euc4 → Euc4 := fun u => L₁.symm (S4 (P₁ u))
  have hP₂_sm : ContDiffOn ℝ ∞ P₂ (Metric.ball (0 : Euc4) r₁_dom) :=
    (L₁.symm.contDiff.comp S4.contDiff).contDiffOn.comp hP₁_sm (Set.mapsTo_univ _ _)
  have hP₂_0 : P₂ 0 = 0 := by dsimp [P₂]; rw [hP₁_0, map_zero, map_zero]
  have hP₂_fd : HasFDerivAt P₂ (ContinuousLinearMap.id ℝ Euc4) 0 := by
    have h1 : HasFDerivAt (fun u => S4 (P₁ u)) L₁.toContinuousLinearMap 0 :=
      S4.hasFDerivAt.comp 0 hP₁_fd
    have h2 := L₁.symm.hasFDerivAt.comp 0 h1
    have hclm : L₁.symm.toContinuousLinearMap.comp L₁.toContinuousLinearMap = ContinuousLinearMap.id ℝ Euc4 := by
      ext x; simp
    rwa [hclm] at h2
  have hP₂_presU : ∀ u ∈ Metric.ball (0 : Euc4) r₁_dom, projU4 k u = 0 → projU4 k (P₂ u) = 0 := by
    intro u hu huU
    have h1 : projU4 k (P₁ u) = 0 := hH₁_presU u hu huU
    have h2 : projU4 k (S4 (P₁ u)) = 0 := by
      ext j; rw [projU4_apply]; by_cases hj : j.1 < k.1
      · simp only [hj, ↓reduceIte]
        have hpj : P₁ u j = 0 := by have := congrArg (fun v : Euc4 => v j) h1; rw [projU4_apply] at this; simpa [hj] using this
        change (if j.1 = 0 ∧ su ∧ 0 < k.1 then -(P₁ u j) else if j.1 = 3 ∧ sv ∧ k.1 < 4 then -(P₁ u j) else P₁ u j) = 0
        rw [hpj]; split_ifs <;> simp
      · simp only [hj, ↓reduceIte]; rfl
    -- Since `L₁` is block-lower, `L₁.symm` is also block-lower (`isBlockLower4_inv`), hence preserves `{projU4 k = 0}`!
    have hM₁_det : (clmToMatrix4 L₁.toContinuousLinearMap).det ≠ 0 := by
      rw [hL₁_mat, Matrix.det_mul]; refine mul_ne_zero ?_ hL₁_raw_det
      have hm : clmToMatrix4 S4.toContinuousLinearMap * clmToMatrix4 S4.symm.toContinuousLinearMap = 1 := by
        rw [← clmToMatrix4_comp]; have : S4.toContinuousLinearMap.comp S4.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ Euc4 := by ext x; simp
        rw [this, clmToMatrix4_id]
      intro h0; have := congrArg Matrix.det hm; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
    have hM₁inv_eq : (clmToMatrix4 L₁.toContinuousLinearMap)⁻¹ = clmToMatrix4 L₁.symm.toContinuousLinearMap := by
      have hm : clmToMatrix4 L₁.toContinuousLinearMap * clmToMatrix4 L₁.symm.toContinuousLinearMap = 1 := by
        rw [← clmToMatrix4_comp]; have : L₁.toContinuousLinearMap.comp L₁.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ Euc4 := by ext x; simp
        rw [this, clmToMatrix4_id]
      calc (clmToMatrix4 L₁.toContinuousLinearMap)⁻¹
          = (clmToMatrix4 L₁.toContinuousLinearMap)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (clmToMatrix4 L₁.toContinuousLinearMap)⁻¹ * (clmToMatrix4 L₁.toContinuousLinearMap * clmToMatrix4 L₁.symm.toContinuousLinearMap) := by rw [hm]
        _ = ((clmToMatrix4 L₁.toContinuousLinearMap)⁻¹ * clmToMatrix4 L₁.toContinuousLinearMap) * clmToMatrix4 L₁.symm.toContinuousLinearMap := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * clmToMatrix4 L₁.symm.toContinuousLinearMap := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM₁_det)]
        _ = clmToMatrix4 L₁.symm.toContinuousLinearMap := Matrix.one_mul _
    have hinv_low : IsBlockLower4 k (clmToMatrix4 L₁.symm.toContinuousLinearMap) :=
      hM₁inv_eq ▸ (isBlockLower4_inv k hL₁_low hM₁_det).1
    ext i; rw [projU4_apply]; by_cases hi : i.1 < k.1
    · simp only [hi, ↓reduceIte]
      have hmat : L₁.symm (S4 (P₁ u)) = matrix4ToCLM (clmToMatrix4 L₁.symm.toContinuousLinearMap) (S4 (P₁ u)) :=
        (clmToMatrix4_apply_vec L₁.symm.toContinuousLinearMap (S4 (P₁ u))).symm
      change (L₁.symm (S4 (P₁ u))) i = 0
      rw [hmat]; change ∑ j : Fin 4, clmToMatrix4 L₁.symm.toContinuousLinearMap i j * (S4 (P₁ u)) j = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.1 < k.1
      · have hv0 : (S4 (P₁ u)) j = 0 := by have := congrArg (fun v : Euc4 => v j) h2; rw [projU4_apply] at this; simpa [hj] using this
        rw [hv0, mul_zero]
      · rw [hinv_low i j hi (not_lt.mp hj), zero_mul]
    · simp only [hi, ↓reduceIte]; rfl
  obtain ⟨H₃, H₃inv, V₃_raw, r₃_lin, hr₃lin_pos, hr₃lin_lt, hH₃_sm, _, hV₃raw_sm, _, _, hH₃_deriv, hH₃_0, hV₃raw_time, _, hV₃raw_presU, hH₃_zero, hH₃_cancel⟩ :=
    exists_poincare_step2C_small_ball_euc4 k hr₁dom_pos hRcap_pos hP₂_sm hP₂_0 hP₂_fd hP₂_presU
  obtain ⟨V₃, R₃, hR₃_pos, hR₃_inner, hV₃_sm, hV₃_time, hV₃_space, hV₃_eq, hV₃_small, hV₃_scale⟩ :=
    exists_spatial_cutoff_small_vf_euc4 hV₃raw_sm hV₃raw_time hR₁inner_pos hV_thresh
  have hR₃_lt : R₃ < R_cap := lt_trans hR₃_inner hR₁inner_lt
  have hV₃_presU : ∀ t w, projU4 k w = 0 → projU4 k (V₃ (t, w)) = 0 := fun t w hw => by
    obtain ⟨c, _, hc⟩ := hV₃_scale t w; rw [hc, map_smul, (hV₃raw_presU t w hw).2, smul_zero]
  have hV₃_zero : ∀ t, V₃ (t, 0) = 0 := fun t => by
    obtain ⟨c, _, hc⟩ := hV₃_scale t 0; rw [hc, (hH₃_zero t).2, smul_zero]
  have hV₃_bd : ∀ s w, ‖w‖ ≤ R₃ →
      (-(6 / 100 : ℝ) - -(8 / 100 : ℝ))⁻¹ * (2 * Real.exp 1 * ‖w‖ * ‖V₃ (s, w)‖) < 2 * Real.exp (-1) * s_q ^ 2 := by
    intro s w hw
    have h1 := hV₃_small s w hw
    have hsub : (-(6 / 100 : ℝ) - -(8 / 100 : ℝ)) = 2 / 100 := by ring
    rw [hsub]
    have h2 : 2 * Real.exp 1 * (‖w‖ * ‖V₃ (s, w)‖) < (2 / 100 : ℝ) * (2 * Real.exp (-1) * s_q ^ 2) := by
      have := (lt_div_iff₀ (show (0 : ℝ) < 2 * Real.exp 1 by positivity)).mp h1; linarith
    have h3 : (2 / 100 : ℝ)⁻¹ * (2 * Real.exp 1 * ‖w‖ * ‖V₃ (s, w)‖) =
        (2 * Real.exp 1 * (‖w‖ * ‖V₃ (s, w)‖)) / (2 / 100) := by ring
    rw [h3, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 / 100)]; linarith
  obtain ⟨X₃, K₃, hK₃_eq, hK₃_cpt, hK₃_ball, hX₃_out, hX₃_pos, hX₃_zero, hX₃_ic⟩ :=
    exists_gammaQ_collar_twist_5d hF hrq hsq hR₃_pos (t₀ := -(8 / 100 : ℝ)) (t₁ := -(6 / 100 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by have : R₃ < r_q / 24 := lt_of_lt_of_le hR₃_lt (min_le_left _ _); linarith)
      hφq'_ma hcb_q' hφq'_F hφq'_X V₃ hV₃_sm hV₃_time hV₃_space hV₃_bd
  -- Band 4 (`I₄ = [-4/100, -2/100]`): time equalization `Δ(u) := T_base - τ₀ (E_in u)`!
  let r_eq0 : ℝ := min (r_adj / 4) (min (r₃_lin / 4) (R₁_inner / 8))
  have hreq0_pos : 0 < r_eq0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hreq0_inner : 2 * r_eq0 < R₁_inner := by
    have h1 : r_eq0 ≤ R₁_inner / 8 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h1, hR₁inner_pos]
  have hτ_adj_sm : ContDiffOn ℝ ∞ (fun u : Euc4 => τ₀ (E_in u)) (Metric.ball (0 : Euc4) (3 * r_eq0)) := by
    refine hτ₀_sm.comp E_in.contDiff.contDiffOn fun u hu => ?_
    apply hEin_ball; rw [Metric.mem_ball, dist_zero_right] at hu ⊢
    have h1 : r_eq0 ≤ r_adj / 4 := min_le_left _ _; linarith
  obtain ⟨u_max, _, hu_max⟩ := (isCompact_closedBall (0 : Euc4) (3 * r_eq0)).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    ((hτ₀_sm.comp E_in.contDiff.contDiffOn fun u hu => by
      apply hEin_ball; rw [Metric.mem_closedBall, dist_zero_right] at hu; rw [Metric.mem_ball, dist_zero_right]
      have h1 : r_eq0 ≤ r_adj / 4 := min_le_left _ _; linarith).continuousOn)
  let T_base : ℝ := max (T₀ + 1) (τ₀ (E_in u_max) + 1)
  have hTbase_pos : 0 < T_base := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let Δ : Euc4 → ℝ := fun u => T_base - τ₀ (E_in u)
  have hΔ_sm : ContDiffOn ℝ ∞ Δ (Metric.ball (0 : Euc4) (3 * r_eq0)) := contDiffOn_const.sub hτ_adj_sm
  have hΔ_nn : ∀ u ∈ Metric.ball (0 : Euc4) (3 * r_eq0), 0 ≤ Δ u := fun u hu => by
    dsimp [Δ]; have h1 : τ₀ (E_in u) ≤ τ₀ (E_in u_max) := hu_max (Metric.ball_subset_closedBall hu)
    have h2 : τ₀ (E_in u_max) + 1 ≤ T_base := le_max_right _ _; linarith
  obtain ⟨X₄, K₄, hK₄_eq, hK₄_cpt, hK₄_ball, hX₄_out, hX₄_scale, hX₄_pos, hX₄_zero, hX₄_ic⟩ :=
    exists_gammaQ_time_equalize_5d (F := F) hrq hsq hreq0_pos (t₀ := -(4 / 100 : ℝ)) (t₁ := -(2 / 100 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by have : R_cap ≤ r_q / 24 := min_le_left _ _; linarith only [hreq0_inner, hR₁inner_lt, this, hsq, hsq_lt])
      hφq'_ma hcb_q' hφq'_X Δ hΔ_sm hΔ_nn
  -- Verify `K₁, K₂, K₃, K₄` are pairwise disjoint, compact, inside `φ_q.symm '' ball 0 (r_q/2)`, and disjoint from `closedBall 0 (102/100 * s_q)`!
  have hK_disj_of_time : ∀ {A₁ A₂ : Set Euc4} {I₁ I₂ : Set ℝ},
      (∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (A₁ ×ˢ I₁)), z ∈ φ_q'.target) →
      (∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (A₂ ×ˢ I₂)), z ∈ φ_q'.target) →
      Disjoint I₁ I₂ →
      Disjoint (φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (A₁ ×ˢ I₁))))
        (φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (A₂ ×ˢ I₂)))) := by
    intro A₁ A₂ I₁ I₂ hsub₁ hsub₂ hI
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    have hy_eq : y₁ = y₂ := φ_q'.symm.injOn (hsub₁ y₁ hy₁) (hsub₂ y₂ hy₂) hEq.symm
    exact Set.disjoint_left.mp (disjoint_gammaQ_time_bands k hsq hI) hy₁ (hy_eq ▸ hy₂)
  have hK₁_eq' : K₁ = φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' ((S4 '' Metric.closedBall (0 : Euc4) R₁) ×ˢ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))))) := by
    rw [hK₁_eq]; ext x; constructor
    · rintro ⟨_, ⟨_, ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨γqMap k s_q (joinLastEuc 4 (S4 w, t)), ⟨_, ⟨⟨S4 w, t⟩, ⟨⟨w, hw, rfl⟩, ht⟩, rfl⟩, rfl⟩, ?_⟩
      rw [hφq'_symm, ← signFlip5_γqMap k su sv s_q w t, S5.symm_apply_apply]
    · rintro ⟨_, ⟨_, ⟨⟨_, t⟩, ⟨⟨w, hw, rfl⟩, ht⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨γqMap k s_q (joinLastEuc 4 (w, t)), ⟨_, ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩, rfl⟩, ?_⟩
      rw [hφq'_symm, ← signFlip5_γqMap k su sv s_q w t, S5.symm_apply_apply]
  have hγq_tgt_of_band : ∀ {R : ℝ} {a b : ℝ}, 0 < R → R ≤ R_cap → -(1 / 4 : ℝ) < a → b ≤ 0 →
      ∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a b)),
        z ∈ Metric.ball (0 : Euc5) (r_q / 2) ∧ z ∈ φ_q'.target := by
    intro R a b hR hRle ha hb
    rintro _ ⟨_, ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩, rfl⟩
    have hw_le : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [show Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    have ht_lo : -(1 / 4 : ℝ) < t := lt_of_lt_of_le ha ht.1
    have ht_hi : t ≤ 0 := le_trans ht.2 hb
    have habs : |t| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
    have he1 : Real.exp (2 * |t|) ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans hexp_half
    have he2 : Real.exp (-2 * t) ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans hexp_half
    have hball : γqMap k s_q (joinLastEuc 4 (w, t)) ∈ Metric.ball (0 : Euc5) (r_q / 2) := by
      rw [Metric.mem_ball, dist_zero_right]; unfold γqMap; rw [splitLastEuc_joinLastEuc]
      have hR_rq : R ≤ r_q / 24 := hRle.trans (min_le_left _ _)
      calc ‖insertCoord k (expScale4 k t w, s_q * Real.exp (-2 * t))‖
          ≤ ‖expScale4 k t w‖ + |s_q * Real.exp (-2 * t)| := norm_insertCoord_le k _ _
        _ ≤ Real.exp (2 * |t|) * ‖w‖ + s_q * Real.exp (-2 * t) := by
              rw [abs_of_pos (mul_pos hsq (Real.exp_pos _))]; linarith [norm_expScale4_le k t w]
        _ ≤ 2 * R + 2 * s_q := by nlinarith only [he1, he2, hw_le, norm_nonneg w, hsq]
        _ < r_q / 2 := by linarith
    exact ⟨hball, hcb_q' (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hball))⟩
  have hS4_cb : ∀ R : ℝ, S4 '' Metric.closedBall (0 : Euc4) R = Metric.closedBall (0 : Euc4) R := fun R => by
    have hnorm : ∀ w : Euc4, ‖S4 w‖ = ‖w‖ := fun w => by
      have hsq' : ‖S4 w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ‖if i.1 = 0 ∧ su ∧ 0 < k.1 then -w i else if i.1 = 3 ∧ sv ∧ k.1 < 4 then -w i else w i‖ ^ 2 = ‖w i‖ ^ 2
        split_ifs <;> simp
      nlinarith only [hsq', norm_nonneg (S4 w), norm_nonneg w]
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢; rw [hnorm]; exact hz
    · intro hw; refine ⟨S4.symm w, ?_, S4.apply_symm_apply w⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
      have hinv : ‖S4.symm w‖ = ‖w‖ := by rw [← hnorm (S4.symm w), S4.apply_symm_apply]
      linarith
  rw [hS4_cb] at hK₁_eq'
  have htgt₁ : ∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R₁ ×ˢ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)))), z ∈ φ_q'.target :=
    fun z hz => (hγq_tgt_of_band hR₁_pos hR₁_lt.le (by norm_num) (by norm_num) z hz).2
  have htgt₂ : ∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R₂ ×ˢ Set.Icc (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ)))), z ∈ φ_q'.target :=
    fun z hz => (hγq_tgt_of_band hR₂_pos hR₂_lt.le (by norm_num) (by norm_num) z hz).2
  have htgt₃ : ∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R₃ ×ˢ Set.Icc (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ)))), z ∈ φ_q'.target :=
    fun z hz => (hγq_tgt_of_band hR₃_pos hR₃_lt.le (by norm_num) (by norm_num) z hz).2
  have hreq0_cap : 2 * r_eq0 ≤ R_cap := le_of_lt (lt_trans hreq0_inner hR₁inner_lt)
  have htgt₄ : ∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) (2 * r_eq0) ×ˢ Set.Icc (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ)))), z ∈ φ_q'.target :=
    fun z hz => (hγq_tgt_of_band (by positivity : 0 < 2 * r_eq0) hreq0_cap (by norm_num) (by norm_num) z hz).2
  have hI_disj : ∀ {a₁ b₁ a₂ b₂ : ℝ}, b₁ < a₂ → Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := fun h => by
    rw [Set.disjoint_left]; intro t ht₁ ht₂; linarith [ht₁.2, ht₂.1]
  have h12 : Disjoint K₁ K₂ := by rw [hK₁_eq', hK₂_eq]; exact hK_disj_of_time htgt₁ htgt₂ (hI_disj (by norm_num))
  have h13 : Disjoint K₁ K₃ := by rw [hK₁_eq', hK₃_eq]; exact hK_disj_of_time htgt₁ htgt₃ (hI_disj (by norm_num))
  have h14 : Disjoint K₁ K₄ := by rw [hK₁_eq', hK₄_eq]; exact hK_disj_of_time htgt₁ htgt₄ (hI_disj (by norm_num))
  have h23 : Disjoint K₂ K₃ := by rw [hK₂_eq, hK₃_eq]; exact hK_disj_of_time htgt₂ htgt₃ (hI_disj (by norm_num))
  have h24 : Disjoint K₂ K₄ := by rw [hK₂_eq, hK₄_eq]; exact hK_disj_of_time htgt₂ htgt₄ (hI_disj (by norm_num))
  have h34 : Disjoint K₃ K₄ := by rw [hK₃_eq, hK₄_eq]; exact hK_disj_of_time htgt₃ htgt₄ (hI_disj (by norm_num))
  -- Paste all 4 bands into ONE smooth vector field `X_str`!
  obtain ⟨X_str, hXstr_out, hXstr_1, hXstr_2, hXstr_3, hXstr_4, hXstr_cases⟩ :=
    paste_four_disjoint_vf_5d X X₁ X₂ X₃ X₄ h12 h13 h14 h23 h24 h34 hX₁_out hX₂_out hX₃_out hX₄_out
  let K_str : Set M := K₁ ∪ K₂ ∪ K₃ ∪ K₄
  have hKstr_cpt : IsCompact K_str := ((hK₁_cpt.union hK₂_cpt).union hK₃_cpt).union hK₄_cpt
  have hKstr_ball : K_str ⊆ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) := by
    refine Set.union_subset (Set.union_subset (Set.union_subset hK₁_ball ?_) ?_) ?_
    · rw [← hφq'_img_ball]; exact hK₂_ball
    · rw [← hφq'_img_ball]; exact hK₃_ball
    · rw [← hφq'_img_ball]; exact hK₄_ball
  have hKstr_disj_inner : Disjoint K_str (φ_q.symm '' Metric.closedBall (0 : Euc5) ((102 / 100 : ℝ) * s_q)) := by
    rw [← hφq'_img_cb ((102 / 100 : ℝ) * s_q) (by positivity)]
    have hband_disj : ∀ {R a b : ℝ}, 0 < R → R ≤ R_cap → -(1 / 4 : ℝ) < a → b ≤ -(2 / 100 : ℝ) →
        Disjoint (φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a b))))
          (φ_q'.symm '' Metric.closedBall (0 : Euc5) ((102 / 100 : ℝ) * s_q)) := by
      intro R a b hR hRle ha hb
      rw [Set.disjoint_left]
      rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
      have hy₁_tgt : y₁ ∈ φ_q'.target := (hγq_tgt_of_band hR hRle ha (by linarith) y₁ hy₁).2
      have hy₂_tgt : y₂ ∈ φ_q'.target := hcb_q' (Metric.closedBall_subset_closedBall (by linarith) hy₂)
      have hy_eq : y₁ = y₂ := φ_q'.symm.injOn hy₁_tgt hy₂_tgt hEq.symm
      rcases hy₁ with ⟨_, ⟨⟨w, t⟩, ⟨_, ht⟩, rfl⟩, rfl⟩
      have hge : (104 / 100 : ℝ) * s_q ≤ γqMap k s_q (joinLastEuc 4 (w, t)) k := by
        unfold γqMap; rw [splitLastEuc_joinLastEuc, insertCoord_apply_same]
        have he : (104 / 100 : ℝ) ≤ Real.exp (-2 * t) := by
          have := Real.add_one_le_exp (-2 * t); linarith [ht.2]
        nlinarith only [he, hsq]
      have hnorm_ge : (104 / 100 : ℝ) * s_q ≤ ‖y₂‖ := by
        rw [← hy_eq]
        have h1 : |γqMap k s_q (joinLastEuc 4 (w, t)) k| ≤ ‖γqMap k s_q (joinLastEuc 4 (w, t))‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ k
        have h2 : (104 / 100 : ℝ) * s_q ≤ |γqMap k s_q (joinLastEuc 4 (w, t)) k| :=
          le_trans hge (le_abs_self _)
        linarith
      rw [Metric.mem_closedBall, dist_zero_right] at hy₂; linarith
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_
    · rw [hK₁_eq']; exact hband_disj hR₁_pos hR₁_lt.le (by norm_num) (by norm_num)
    · rw [hK₂_eq]; exact hband_disj hR₂_pos hR₂_lt.le (by norm_num) (by norm_num)
    · rw [hK₃_eq]; exact hband_disj hR₃_pos hR₃_lt.le (by norm_num) (by norm_num)
    · rw [hK₄_eq]; exact hband_disj (by positivity) hreq0_cap (by norm_num) (by norm_num)
  have hXstr_pos : ∀ x : M, 0 < X.lieDeriv F x → 0 < X_str.lieDeriv F x := fun x hx => by
    change 0 < mfderivReal 5 F x (X_str.toFun x)
    rcases hXstr_cases x with h | h | h | h <;> rw [h]
    · exact hX₁_pos x hx
    · exact hX₂_pos x hx
    · exact hX₃_pos x hx
    · exact hX₄_pos x hx
  have hXstr_zero : ∀ x : M, X.lieDeriv F x = 0 → X_str.lieDeriv F x = 0 := fun x hx => by
    change mfderivReal 5 F x (X_str.toFun x) = 0
    rcases hXstr_cases x with h | h | h | h <;> rw [h]
    · exact hX₁_zero x hx
    · exact hX₂_zero x hx
    · exact hX₃_zero x hx
    · exact hX₄_zero x hx
  -- Build global `C^∞` flow `Φ_str` of `X_str_cut := X_cut₀ + (X_str - X)` (compactly supported on `K_cut₀ ∪ K_str`)!
  let X_str_cut : SmoothVectorField 5 M := X_cut₀.add (X_str.add X.neg)
  have hXstrcut_eq : ∀ x ∈ W₀, X_str_cut.toFun x = X_str.toFun x := fun x hx => by
    change X_cut₀.toFun x + (X_str.toFun x + (-1 : ℝ) • X.toFun x) = X_str.toFun x
    rw [hXcut₀_eq x hx, neg_one_smul, add_comm (X_str.toFun x), ← add_assoc, add_neg_cancel, zero_add]
  have hXstrcut_van : ∀ x ∉ K_cut₀ ∪ K_str, X_str_cut.toFun x = 0 := fun x hx => by
    change X_cut₀.toFun x + (X_str.toFun x + (-1 : ℝ) • X.toFun x) = 0
    rw [hXcut₀_van x fun h => hx (Or.inl h), hXstr_out x fun h => hx (Or.inr h), neg_one_smul, add_neg_cancel, add_zero]
  obtain ⟨Φ_str, hΦs0, hΦs_add, _, hΦs_sm, hΦs_curve, _⟩ :=
    SmoothVectorField.exists_global_smooth_flow_compact_support X_str_cut (hKcut₀_cpt.union hKstr_cpt) hXstrcut_van
  -- Lower bound on `F` over `K_str`: `∀ x ∈ K_str, F q - s_q^2 * e^{64/100} - 4 * R_cap^2 ≤ F x`!
  have hKstr_F_lb : ∀ x ∈ K_str, F q - s_q ^ 2 * Real.exp (64 / 100) - 4 * R_cap ^ 2 ≤ F x := by
    have hband_F : ∀ {R a b : ℝ}, 0 < R → R ≤ R_cap → -(16 / 100 : ℝ) ≤ a → b ≤ 0 →
        ∀ x ∈ φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a b))),
          F q - s_q ^ 2 * Real.exp (64 / 100) - 4 * R_cap ^ 2 ≤ F x := by
      intro R a b hR hRle ha hb
      rintro _ ⟨_, ⟨_, ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩, rfl⟩, rfl⟩
      have hcb : γqMap k s_q (joinLastEuc 4 (w, t)) ∈ Metric.closedBall (0 : Euc5) r_q :=
        Metric.closedBall_subset_closedBall (by linarith only [hrq])
          (Metric.ball_subset_closedBall (hγq_tgt_of_band hR hRle (by linarith only [ha]) hb _
            ⟨_, ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩, rfl⟩).1)
      rw [hφq'_F _ hcb]
      unfold γqMap; rw [splitLastEuc_joinLastEuc, morseQuad_q_insertCoord]
      have hw_le : ‖w‖ ≤ R_cap := le_trans (by rwa [Metric.mem_closedBall, dist_zero_right] at hw) hRle
      have ht_lo : -(16 / 100 : ℝ) ≤ t := le_trans ha ht.1
      have ht_hi : t ≤ 0 := le_trans ht.2 hb
      have he1 : Real.exp (2 * |t|) ≤ 2 :=
        (Real.exp_le_exp.mpr (by have habs : |t| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith only [ht_lo, ht_hi]
                                 linarith only [habs])).trans exp_half_le_two
      have hu_le : ‖projU4 k (expScale4 k t w)‖ ≤ 2 * R_cap :=
        calc ‖projU4 k (expScale4 k t w)‖ ≤ ‖expScale4 k t w‖ := norm_projU4_le k _
          _ ≤ Real.exp (2 * |t|) * ‖w‖ := norm_expScale4_le k t w
          _ ≤ 2 * R_cap := by nlinarith only [he1, hw_le, norm_nonneg w, hRcap_pos]
      have hu_sq : ‖projU4 k (expScale4 k t w)‖ ^ 2 ≤ 4 * R_cap ^ 2 := by
        calc ‖projU4 k (expScale4 k t w)‖ ^ 2 ≤ (2 * R_cap) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_le 2
          _ = 4 * R_cap ^ 2 := by ring
      have hs_sq : (s_q * Real.exp (-2 * t)) ^ 2 ≤ s_q ^ 2 * Real.exp (64 / 100) := by
        have he4 : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
        rw [mul_pow, he4]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht_lo])) (sq_nonneg s_q)
      have hv_nn : 0 ≤ ‖projV4 k (expScale4 k t w)‖ ^ 2 := sq_nonneg _
      linarith only [hu_sq, hs_sq, hv_nn]
    intro x hx
    rcases hx with ((h1 | h2) | h3) | h4
    · rw [hK₁_eq'] at h1; exact hband_F hR₁_pos hR₁_lt.le le_rfl (by norm_num) x h1
    · rw [hK₂_eq] at h2; exact hband_F hR₂_pos hR₂_lt.le (by norm_num) (by norm_num) x h2
    · rw [hK₃_eq] at h3; exact hband_F hR₃_pos hR₃_lt.le (by norm_num) (by norm_num) x h3
    · rw [hK₄_eq] at h4; exact hband_F (by positivity) hreq0_cap (by norm_num) (by norm_num) x h4
  -- Upper bound on `F` over `K_str`: `∀ x ∈ K_str, F x ≤ F q - s_q^2 + 4 * R_cap^2`!
  have hKstr_F_ub : ∀ x ∈ K_str, F x ≤ F q - s_q ^ 2 + 4 * R_cap ^ 2 := by
    have hband_F_ub : ∀ {R a b : ℝ}, 0 < R → R ≤ R_cap → -(16 / 100 : ℝ) ≤ a → b ≤ 0 →
        ∀ x ∈ φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a b))),
          F x ≤ F q - s_q ^ 2 + 4 * R_cap ^ 2 := by
      intro R a b hR hRle ha hb
      rintro _ ⟨_, ⟨_, ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩, rfl⟩, rfl⟩
      have hcb : γqMap k s_q (joinLastEuc 4 (w, t)) ∈ Metric.closedBall (0 : Euc5) r_q :=
        Metric.closedBall_subset_closedBall (by linarith only [hrq])
          (Metric.ball_subset_closedBall (hγq_tgt_of_band hR hRle (by linarith only [ha]) hb _
            ⟨_, ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩, rfl⟩).1)
      rw [hφq'_F _ hcb]
      unfold γqMap; rw [splitLastEuc_joinLastEuc, morseQuad_q_insertCoord]
      have hw_le : ‖w‖ ≤ R_cap := le_trans (by rwa [Metric.mem_closedBall, dist_zero_right] at hw) hRle
      have ht_lo : -(16 / 100 : ℝ) ≤ t := le_trans ha ht.1
      have ht_hi : t ≤ 0 := le_trans ht.2 hb
      have he1 : Real.exp (2 * |t|) ≤ 2 :=
        (Real.exp_le_exp.mpr (by have habs : |t| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith only [ht_lo, ht_hi]
                                 linarith only [habs])).trans exp_half_le_two
      have hv_le : ‖projV4 k (expScale4 k t w)‖ ≤ 2 * R_cap :=
        calc ‖projV4 k (expScale4 k t w)‖ ≤ ‖expScale4 k t w‖ := norm_projV4_le k _
          _ ≤ Real.exp (2 * |t|) * ‖w‖ := norm_expScale4_le k t w
          _ ≤ 2 * R_cap := by nlinarith only [he1, hw_le, norm_nonneg w, hRcap_pos]
      have hv_sq : ‖projV4 k (expScale4 k t w)‖ ^ 2 ≤ 4 * R_cap ^ 2 := by
        calc ‖projV4 k (expScale4 k t w)‖ ^ 2 ≤ (2 * R_cap) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
          _ = 4 * R_cap ^ 2 := by ring
      have hs_sq : s_q ^ 2 ≤ (s_q * Real.exp (-2 * t)) ^ 2 := by
        have he1' : (1 : ℝ) ≤ Real.exp (-2 * t) := Real.one_le_exp (by linarith only [ht_hi])
        have h1 : s_q ≤ s_q * Real.exp (-2 * t) := by nlinarith only [he1', hsq]
        exact pow_le_pow_left₀ hsq.le h1 2
      have hu_nn : 0 ≤ ‖projU4 k (expScale4 k t w)‖ ^ 2 := sq_nonneg _
      linarith only [hv_sq, hs_sq, hu_nn]
    intro x hx
    rcases hx with ((h1 | h2) | h3) | h4
    · rw [hK₁_eq'] at h1; exact hband_F_ub hR₁_pos hR₁_lt.le le_rfl (by norm_num) x h1
    · rw [hK₂_eq] at h2; exact hband_F_ub hR₂_pos hR₂_lt.le (by norm_num) (by norm_num) x h2
    · rw [hK₃_eq] at h3; exact hband_F_ub hR₃_pos hR₃_lt.le (by norm_num) (by norm_num) x h3
    · rw [hK₄_eq] at h4; exact hband_F_ub (by positivity) hreq0_cap (by norm_num) (by norm_num) x h4
  have hR₁inner_back : ∀ z ∈ Metric.closedBall (0 : Euc4) R₁_inner,
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H₁ (s, H₁inv (1, z))‖ ≤ R₁ / 2) ∧
      ∃ u ∈ Metric.ball (0 : Euc4) r₁_dom,
        P₀ (E_in u) = H₁inv (1, z) ∧
        E_in u ∈ Metric.ball (0 : Euc4) r_P₀ ∧
        ‖E_in u‖ < min (r_p / 8) s_p ∧
        ‖P₀ (E_in u)‖ < r_q / 12 ∧
        (1 / 5 : ℝ) < τ₀ (E_in u) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (τ₀ (E_in u) - 18 / 100),
          Φ₀ t (φ_p.symm (insertCoord k (E_in u, s_p))) ∉ K_str) := by
    intro z hz
    obtain ⟨h1, u, hu, h2, h3, h4, h5, h6, h7⟩ := hR₁inner_cthr z hz
    exact ⟨h1, u, hu, h2, h3, h4, h5, h6, fun t ht hmem => by
      have hlt := h7 t ht
      have hge := hKstr_F_lb _ hmem
      linarith only [hlt, hge]⟩
  -- Shrink `r_eq` via continuity of `P₀, H₁, M_pad, H₃, τ₀` and `Φ₀` at `0`!
  have hev_all : ∀ᶠ w in 𝓝 (0 : Euc4),
      let u := E_in.symm w
      w ∈ Metric.ball (0 : Euc4) r_P₀ ∧
      u ∈ Metric.ball (0 : Euc4) r₁_dom ∧
      u ∈ Metric.ball (0 : Euc4) r₃_lin ∧
      u ∈ Metric.closedBall (0 : Euc4) r_eq0 ∧
      5 * ‖u‖ + s_q ≤ (102 / 100 : ℝ) * s_q ∧
      (1 / 5 : ℝ) < τ₀ w ∧
      ‖P₀ w‖ < min (r_q / 12) (R₁ / 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H₁ (s, P₀ w)‖ ≤ R₁ / 2) ∧
      ‖S4 (P₁ u)‖ < min r₂_core (R₂ / 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖matrix4ToCLM (M_pad s) (S4 (P₁ u))‖ ≤ R₂ / 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H₃ (s, P₂ u)‖ ≤ R₃ / 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (τ₀ w - 18 / 100), Φ₀ t (φ_p.symm (insertCoord k (w, s_p))) ∉ K_str) := by
    have h1 : ∀ᶠ w in 𝓝 (0 : Euc4), w ∈ Metric.ball (0 : Euc4) r_P₀ :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP₀_pos)
    have h2 : ∀ᶠ w in 𝓝 (0 : Euc4), E_in.symm w ∈ Metric.ball (0 : Euc4) r₁_dom :=
      E_in.symm.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁dom_pos))
    have h3 : ∀ᶠ w in 𝓝 (0 : Euc4), E_in.symm w ∈ Metric.ball (0 : Euc4) r₃_lin :=
      E_in.symm.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₃lin_pos))
    have h4 : ∀ᶠ w in 𝓝 (0 : Euc4), E_in.symm w ∈ Metric.closedBall (0 : Euc4) r_eq0 :=
      E_in.symm.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.closedBall_mem_nhds _ hreq0_pos)
    have h5 : ∀ᶠ w in 𝓝 (0 : Euc4), 5 * ‖E_in.symm w‖ + s_q ≤ (102 / 100 : ℝ) * s_q := by
      have hc : ContinuousAt (fun w : Euc4 => 5 * ‖E_in.symm w‖ + s_q) 0 :=
        (continuous_const.mul (continuous_norm.comp E_in.symm.continuous)).add continuous_const |>.continuousAt
      exact Filter.mem_of_superset (hc.preimage_mem_nhds (isOpen_Iio.mem_nhds
        (show 5 * ‖E_in.symm 0‖ + s_q < (102 / 100 : ℝ) * s_q by rw [map_zero, norm_zero]; linarith only [hsq])))
        fun w (hw : 5 * ‖E_in.symm w‖ + s_q < (102 / 100 : ℝ) * s_q) => hw.le
    have h6 : ∀ᶠ w in 𝓝 (0 : Euc4), (1 / 5 : ℝ) < τ₀ w :=
      (hτ₀_sm.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP₀_pos))).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by rwa [hτ₀_0]))
    have h7 : ∀ᶠ w in 𝓝 (0 : Euc4), ‖P₀ w‖ < min (r_q / 12) (R₁ / 2) :=
      (continuous_norm.continuousAt.comp (hP₀_sm.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP₀_pos)))).preimage_mem_nhds
        (isOpen_Iio.mem_nhds (by change ‖P₀ 0‖ < _; rw [hP₀_0, norm_zero]; exact lt_min (by positivity) (by positivity)))
    have h8 : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H₁ (s, P₀ w)‖ ≤ R₁ / 2 := by
      have hcont : ContinuousOn (fun p : Euc4 × ℝ => ‖H₁ (p.2, P₀ p.1)‖) (Metric.ball (0 : Euc4) r_P₀ ×ˢ Set.univ) :=
        continuous_norm.comp_continuousOn (hH₁_sm.continuous.comp_continuousOn
          (continuousOn_snd.prodMk (hP₀_sm.continuousOn.comp continuousOn_fst fun p hp => hp.1)))
      have hO : IsOpen ((Metric.ball (0 : Euc4) r_P₀ ×ˢ Set.univ) ∩ (fun p : Euc4 × ℝ => ‖H₁ (p.2, P₀ p.1)‖) ⁻¹' Set.Iio (R₁ / 2)) :=
        hcont.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) isOpen_Iio
      have hsub : ({(0 : Euc4)} ×ˢ Set.Icc (0 : ℝ) 1) ⊆
          ((Metric.ball (0 : Euc4) r_P₀ ×ˢ Set.univ) ∩ (fun p : Euc4 × ℝ => ‖H₁ (p.2, P₀ p.1)‖) ⁻¹' Set.Iio (R₁ / 2)) := by
        rintro ⟨w, s⟩ ⟨hw, _⟩; have hw0 : w = 0 := hw; subst hw0
        refine ⟨⟨Metric.mem_ball_self hrP₀_pos, trivial⟩, ?_⟩
        change ‖H₁ (s, P₀ 0)‖ < R₁ / 2; rw [hP₀_0, hH₁_zero, norm_zero]; positivity
      obtain ⟨U_w, V_s, hUw_open, _, h0_Uw, hIcc_V, hprod⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hO hsub
      filter_upwards [hUw_open.mem_nhds (h0_Uw rfl)] with w hw s hs
      exact le_of_lt (hprod (show (w, s) ∈ U_w ×ˢ V_s from ⟨hw, hIcc_V hs⟩)).2
    have h9 : ∀ᶠ w in 𝓝 (0 : Euc4), ‖S4 (P₁ (E_in.symm w))‖ < min r₂_core (R₂ / 2) := by
      have hP1c : ContinuousAt (fun w : Euc4 => ‖S4 (P₁ (E_in.symm w))‖) 0 := by
        have hE0 : ContinuousAt (fun w : Euc4 => E_in.symm w) 0 := E_in.symm.continuous.continuousAt
        have hP10 : ContinuousAt P₁ (E_in.symm 0) := by
          rw [map_zero]; exact hP₁_sm.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁dom_pos))
        exact continuous_norm.continuousAt.comp (S4.continuous.continuousAt.comp (hP10.comp hE0))
      exact hP1c.preimage_mem_nhds (isOpen_Iio.mem_nhds (by change ‖S4 (P₁ (E_in.symm 0))‖ < _; rw [map_zero, hP₁_0, map_zero, norm_zero]; exact lt_min hr₂core_pos (by positivity)))
    have h10 : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖matrix4ToCLM (M_pad s) (S4 (P₁ (E_in.symm w)))‖ ≤ R₂ / 2 := by
      have hMcont : Continuous (fun p : ℝ × Euc4 => matrix4ToCLM (M_pad p.1) p.2) :=
        continuous_Mpad_of_deriv hr₂core_pos hMpad_deriv
      have hdom_open : IsOpen (E_in.symm ⁻¹' Metric.ball (0 : Euc4) r₁_dom) :=
        Metric.isOpen_ball.preimage E_in.symm.continuous
      have hcont : ContinuousOn (fun p : Euc4 × ℝ => ‖matrix4ToCLM (M_pad p.2) (S4 (P₁ (E_in.symm p.1)))‖)
          ((E_in.symm ⁻¹' Metric.ball (0 : Euc4) r₁_dom) ×ˢ Set.univ) :=
        continuous_norm.comp_continuousOn (hMcont.comp_continuousOn
          (continuousOn_snd.prodMk (S4.continuous.comp_continuousOn
            (hP₁_sm.continuousOn.comp (E_in.symm.continuous.comp continuous_fst).continuousOn fun p hp => (by exact hp.1)))))
      have hO : IsOpen (((E_in.symm ⁻¹' Metric.ball (0 : Euc4) r₁_dom) ×ˢ Set.univ) ∩
          (fun p : Euc4 × ℝ => ‖matrix4ToCLM (M_pad p.2) (S4 (P₁ (E_in.symm p.1)))‖) ⁻¹' Set.Iio (R₂ / 2)) :=
        hcont.isOpen_inter_preimage (hdom_open.prod isOpen_univ) isOpen_Iio
      have hsub : ({(0 : Euc4)} ×ˢ Set.Icc (0 : ℝ) 1) ⊆
          (((E_in.symm ⁻¹' Metric.ball (0 : Euc4) r₁_dom) ×ˢ Set.univ) ∩
            (fun p : Euc4 × ℝ => ‖matrix4ToCLM (M_pad p.2) (S4 (P₁ (E_in.symm p.1)))‖) ⁻¹' Set.Iio (R₂ / 2)) := by
        rintro ⟨w, s⟩ ⟨hw, _⟩; have hw0 : w = 0 := hw; subst hw0
        refine ⟨⟨by change E_in.symm 0 ∈ Metric.ball (0 : Euc4) r₁_dom; rw [map_zero]; exact Metric.mem_ball_self hr₁dom_pos, trivial⟩, ?_⟩
        change ‖matrix4ToCLM (M_pad s) (S4 (P₁ (E_in.symm 0)))‖ < R₂ / 2
        rw [map_zero, hP₁_0, map_zero, hMpad_0, norm_zero]; positivity
      obtain ⟨U_w, V_s, hUw_open, _, h0_Uw, hIcc_V, hprod⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hO hsub
      filter_upwards [hUw_open.mem_nhds (h0_Uw rfl)] with w hw s hs
      exact le_of_lt (hprod (show (w, s) ∈ U_w ×ˢ V_s from ⟨hw, hIcc_V hs⟩)).2
    have h11 : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖H₃ (s, P₂ (E_in.symm w))‖ ≤ R₃ / 2 := by
      have hdom_open : IsOpen (E_in.symm ⁻¹' Metric.ball (0 : Euc4) r₁_dom) :=
        Metric.isOpen_ball.preimage E_in.symm.continuous
      have hcont : ContinuousOn (fun p : Euc4 × ℝ => ‖H₃ (p.2, P₂ (E_in.symm p.1))‖)
          ((E_in.symm ⁻¹' Metric.ball (0 : Euc4) r₁_dom) ×ˢ Set.univ) :=
        continuous_norm.comp_continuousOn (hH₃_sm.continuous.comp_continuousOn
          (continuousOn_snd.prodMk (hP₂_sm.continuousOn.comp (E_in.symm.continuous.comp continuous_fst).continuousOn fun p hp => hp.1)))
      have hO : IsOpen (((E_in.symm ⁻¹' Metric.ball (0 : Euc4) r₁_dom) ×ˢ Set.univ) ∩
          (fun p : Euc4 × ℝ => ‖H₃ (p.2, P₂ (E_in.symm p.1))‖) ⁻¹' Set.Iio (R₃ / 2)) :=
        hcont.isOpen_inter_preimage (hdom_open.prod isOpen_univ) isOpen_Iio
      have hsub : ({(0 : Euc4)} ×ˢ Set.Icc (0 : ℝ) 1) ⊆
          (((E_in.symm ⁻¹' Metric.ball (0 : Euc4) r₁_dom) ×ˢ Set.univ) ∩
            (fun p : Euc4 × ℝ => ‖H₃ (p.2, P₂ (E_in.symm p.1))‖) ⁻¹' Set.Iio (R₃ / 2)) := by
        rintro ⟨w, s⟩ ⟨hw, _⟩; have hw0 : w = 0 := hw; subst hw0
        refine ⟨⟨by change E_in.symm 0 ∈ Metric.ball (0 : Euc4) r₁_dom; rw [map_zero]; exact Metric.mem_ball_self hr₁dom_pos, trivial⟩, ?_⟩
        change ‖H₃ (s, P₂ (E_in.symm 0))‖ < R₃ / 2
        rw [map_zero, hP₂_0, (hH₃_zero s).1, norm_zero]; positivity
      obtain ⟨U_w, V_s, hUw_open, _, h0_Uw, hIcc_V, hprod⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hO hsub
      filter_upwards [hUw_open.mem_nhds (h0_Uw rfl)] with w hw s hs
      exact le_of_lt (hprod (show (w, s) ∈ U_w ×ˢ V_s from ⟨hw, hIcc_V hs⟩)).2
    have h12' : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ t ∈ Set.Icc (0 : ℝ) (τ₀ w - 18 / 100),
        Φ₀ t (φ_p.symm (insertCoord k (w, s_p))) ∉ K_str := by
      filter_upwards [hF_lt_cthr] with w hw t ht hmemK
      have hlt := hw t ht
      have hge := hKstr_F_lb _ hmemK
      linarith only [hlt, hge]
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12'] with w a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  obtain ⟨r_eq, hreq_pos, hreq_sub⟩ := Metric.mem_nhds_iff.mp hev_all
  let D_out : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q :=
    ⟨P₀, τ₀, r_P₀, hrP₀_pos, hP₀_0, hτ₀_0, hP₀_hit, t_in, htin_pos, hetin_pos, hetin_neg,
      E_in, fun _ => rfl, R_cap, hRcap_pos, min_le_left _ _,
      su, sv, φ_q', hφq'_ma, hcb_q', hφq'_symm,
      hφq'_img_cb, hφq'_img_ball, hφq'_F, hφq'_X, H₁, V₁, R₁, hR₁_pos, hR₁_lt, r₁_dom, hH₁_sm,
      fun _ _ _ => trivial,
      fun w _ s _ hbd => by rw [hV₁_eq s (H₁ (s, w)) hbd]; exact hH₁_deriv s w,
      hH₁_0, hH₁_zero,
      M_pad, V₂, R₂, hR₂_pos, hR₂_lt, r₂_core,
      continuous_Mpad_of_deriv hr₂core_pos hMpad_deriv, hMpad_0, hMpad_start,
      fun w hw s _ hbd => by rw [hV₂_eq s (matrix4ToCLM (M_pad s) w) hbd]; exact hMpad_deriv w hw s,
      P₂, fun u => by dsimp only [P₂, P₁, P_adj]; rw [hMpad_end], hP₂_0,
      H₃, V₃, R₃, hR₃_pos, hR₃_lt, r₃_lin, hH₃_sm,
      fun w s _ hbd => by rw [hV₃_eq s (H₃ (s, w)) hbd]; exact hH₃_deriv s w,
      hH₃_0, fun t => (hH₃_zero t).1, hH₃_cancel,
      r_eq0, hreq0_pos, hreq0_cap, T_base, hTbase_pos, Δ, fun _ => rfl, hΔ_nn,
      X₁, X₂, X₃, X₄, X_str, X_str_cut, K₁, K₂, K₃, K₄, K_str,
      hK₁_eq, hK₁_eq', hK₂_eq, hK₃_eq, hK₄_eq, rfl, hKstr_cpt,
      hK₁_ball, hK₂_ball, hK₃_ball, hK₄_ball, hKstr_ball, hKstr_disj_inner,
      h12, h13, h14, h23, h24, h34,
      hXstr_out, hXstr_1, hXstr_2, hXstr_3, hXstr_4, hXstr_pos, hXstr_zero, hXstrcut_eq,
      hX₁_ic, hX₂_ic, hX₃_ic, hX₄_ic, hγq_tgt_of_band, hS4_cb,
      Φ_str, hΦs0, hΦs_add, hΦs_sm, hΦs_curve, r_eq, hreq_pos, hreq_sub⟩
  refine ⟨⟨D_out, ⟨H₁inv, R₁_inner,
    ⟨(min_le_right _ _).trans (min_le_left _ _), hRcap_sq, hR₁inner_pos, hR₁inner_R₁, hR₁inner_lt,
      hR₂_inner, hR₃_inner, hreq0_inner⟩,
    ⟨hH₁_linv, hH₁_rinv, hH₁_presU⟩,
    ⟨hV₁_sm, hV₁_time, hV₁_space, hV₁_presV, hV₁_zero⟩,
    ⟨hV₂_sm, hV₂_time, hV₂_space, hV₂_presU, hV₂_zero⟩,
    ⟨hV₃_sm, hV₃_time, hV₃_space, hV₃_presU, hV₃_zero⟩,
    ⟨hX₄_scale, hKstr_F_lb, hKstr_F_ub⟩,
    hR₁inner_back⟩⟩⟩

set_option maxHeartbeats 600000 in
/-- **Möbius Cancellation Chart from `FourBandStraightenData`**:
Given `D : FourBandStraightenData`, runs the 11-segment orbit trace and constructs the maximal-atlas
chart `ψ_ch` on `{y | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x}` with explicit Piece P & Piece Q
boundary formulas and `chartVec ψ_ch D.X_str.toFun = modelMorseVF k`. -/
theorem exists_mobius_cancel_chart_of_fourBand_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M}
    {W₀ : Set M} (hW₀_open : IsOpen W₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x)
    (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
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
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2)
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))))
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q) :
    ∃ (ψ_ch : OpenPartialHomeomorph M Euc5) (R_ch δ_x : ℝ),
      0 < R_ch ∧ 0 < δ_x ∧ δ_x < 1 / 4 ∧
      ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x} ∧
      ψ_ch.source ⊆ W₀ ∧
      ψ_ch.symm (EuclideanSpace.single k (-1 : ℝ)) = p ∧
      ψ_ch.symm (EuclideanSpace.single k (1 : ℝ)) = q ∧
      (∀ y ∈ ψ_ch.target, y k < -Real.tanh ((D.T_base + D.t_in) / 2) →
        ψ_ch.symm y = φ_p.symm (insertCoord k (expScale4 k ((D.T_base + D.t_in) / 2) (dropCoord k y), mobiusSP s_p (D.T_base + D.t_in) (y k)))) ∧
      (∀ y ∈ ψ_ch.target, Real.tanh ((D.T_base + D.t_in) / 2) < y k →
        ψ_ch.symm y = D.φ_q'.symm (insertCoord k (expScale4 k (-(D.T_base + D.t_in) / 2) (dropCoord k y), mobiusSQ (s_q / 5) (D.T_base + D.t_in) (y k)))) ∧
      (∀ y ∈ ψ_ch.target, chartVec ψ_ch D.X_str.toFun y = modelMorseVF k y) := by
  classical
  let S4 := signFlip4 k D.su D.sv
  let S5 := signFlip5 k D.su D.sv
  let T_big : ℝ := D.T_base + D.t_in
  have hTbig_pos : 0 < T_big := add_pos D.hTbase_pos D.htin_pos
  let r_q' : ℝ := (102 / 100 : ℝ) * s_q
  let s_q' : ℝ := s_q / 5
  have hrq'_pos : 0 < r_q' := by positivity
  have hsq'_pos : 0 < s_q' := by positivity
  have hsq'_lt : s_q' < r_q' / 4 := by dsimp [r_q', s_q']; linarith only [hsq]
  have hcb_q'_sub : Metric.closedBall (0 : Euc5) r_q' ⊆ Metric.closedBall (0 : Euc5) r_q :=
    Metric.closedBall_subset_closedBall (by dsimp [r_q']; linarith only [hsq, hsq_lt])
  have hray_pos : ∀ y ∈ Metric.ball (0 : Euc5) r_q, y ≠ 0 → 0 < X.lieDeriv F (D.φ_q'.symm y) :=
    fun _ hy hyne => ray_lieDeriv_pos_q_5d hF D.hφq'_ma D.hcb_q' D.hφq'_F D.hφq'_X hy hyne
  have hK_disj_of_time : ∀ {A₁ A₂ : Set Euc4} {I₁ I₂ : Set ℝ},
      (∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (A₁ ×ˢ I₁)), z ∈ D.φ_q'.target) →
      (∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (A₂ ×ˢ I₂)), z ∈ D.φ_q'.target) →
      Disjoint I₁ I₂ →
      Disjoint (D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (A₁ ×ˢ I₁))))
        (D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (A₂ ×ˢ I₂)))) := by
    intro A₁ A₂ I₁ I₂ hsub₁ hsub₂ hI
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    have hy_eq : y₁ = y₂ := D.φ_q'.symm.injOn (hsub₁ y₁ hy₁) (hsub₂ y₂ hy₂) hEq.symm
    exact Set.disjoint_left.mp (disjoint_gammaQ_time_bands k hsq hI) hy₁ (hy_eq ▸ hy₂)
  have htgt₁ : ∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) D.R₁ ×ˢ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)))), z ∈ D.φ_q'.target :=
    fun z hz => (D.hγq_tgt_of_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) z hz).2
  have htgt₂ : ∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) D.R₂ ×ˢ Set.Icc (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ)))), z ∈ D.φ_q'.target :=
    fun z hz => (D.hγq_tgt_of_band D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) z hz).2
  have htgt₃ : ∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) D.R₃ ×ˢ Set.Icc (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ)))), z ∈ D.φ_q'.target :=
    fun z hz => (D.hγq_tgt_of_band D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) z hz).2
  have htgt₄ : ∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) (2 * D.r_eq0) ×ˢ Set.Icc (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ)))), z ∈ D.φ_q'.target :=
    fun z hz => (D.hγq_tgt_of_band (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) z hz).2
  have hP_id_str_full : ∀ w ∈ Metric.ball (0 : Euc4) D.r_eq,
      (∀ t ∈ Set.Icc (0 : ℝ) T_big, D.Φ_str t (φ_p.symm (insertCoord k (w, s_p))) ∈ W₀) ∧
      D.Φ_str T_big (φ_p.symm (insertCoord k (w, s_p))) = D.φ_q'.symm (insertCoord k (w, s_q')) ∧
      (w = 0 → ∀ t ∈ Set.Icc (0 : ℝ) T_big, 0 < D.X_str.lieDeriv F (D.Φ_str t (φ_p.symm (insertCoord k (0, s_p))))) := by
    intro w hw
    obtain ⟨hw_P₀, hu_dom, hu_lin, hu_eq0, hu_fit, hτw_gt, hP₀_small, hH₁_bd, hS4P₁_small, hM_bd, hH₃_bd, hseg0_out⟩ :=
      D.hreq_sub w hw
    let u : Euc4 := D.E_in.symm w
    have hE_u : D.E_in u = w := D.E_in.apply_symm_apply w
    have hhit := D.hP₀_hit w hw_P₀
    let x₀ : M := φ_p.symm (insertCoord k (w, s_p))
    let P₁u : Euc4 := D.H₁ (1, D.P₀ w)
    have hP₁u_eq : D.H₁ (1, D.P₀ (D.E_in u)) = P₁u := by dsimp [P₁u]; rw [hE_u]
    rw [hP₁u_eq] at hS4P₁_small hM_bd
    have hP₂u_eq : D.P₂ u = matrix4ToCLM (D.M_pad 1) (S4 P₁u) := by rw [D.hP₂_eq, hE_u]
    -- Helper: lift any integral curve of `Y` to `D.X_str_cut`!
    have hlift_W₀ : ∀ {Y : SmoothVectorField 5 M} {c : ℝ → M} {a b : ℝ},
        Y.IsIntegralCurve c (Set.Ioo a b) →
        (∀ t ∈ Set.Ioo a b, c t ∈ W₀ ∧ D.X_str.toFun (c t) = Y.toFun (c t)) →
        D.X_str_cut.IsIntegralCurve c (Set.Ioo a b) := by
      intro Y c a b hc hEq
      refine ⟨hc.1, fun t ht e he hce => ?_⟩
      have h1 := hc.2 t ht e he hce
      have hcv : chartVec e D.X_str_cut.toFun (e (c t)) = chartVec e Y.toFun (e (c t)) := by
        change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e (c t))) (D.X_str_cut.toFun (e.symm (e (c t)))) =
          mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e (c t))) (Y.toFun (e.symm (e (c t))))
        rw [e.left_inv hce, D.hXstrcut_eq _ (hEq t ht).1, (hEq t ht).2]
      rwa [← hcv] at h1
    -- Segment 0A (`[0, τ₀ w - 18/100]`): `Φ_str = Φ₀` (disjoint from `K_str`)!
    have hseg0A : ∀ t ∈ Set.Icc (0 : ℝ) (D.τ₀ w - 18 / 100), D.Φ_str t x₀ = Φ₀ t x₀ := by
      have h0A_ic : D.X_str_cut.IsIntegralCurve (fun t => Φ₀ t x₀) (Set.Ioo 0 (D.τ₀ w - 18 / 100)) :=
        hlift_W₀ ⟨(hΦ₀_curve x₀).1.mono (Set.subset_univ _), fun t _ e he hce => (hΦ₀_curve x₀).2 t trivial e he hce⟩
          fun t ht => ⟨hhit.2.1 t ⟨ht.1.le, by linarith only [ht.2]⟩,
            D.hXstr_out _ (hseg0_out t ⟨ht.1.le, ht.2.le⟩) |>.trans (hXcut₀_eq _ (hhit.2.1 t ⟨ht.1.le, by linarith only [ht.2]⟩)).symm⟩
      have h0A_cont : ContinuousOn (fun t => Φ₀ t x₀) (Set.Icc 0 (D.τ₀ w - 18 / 100)) :=
        (hΦ₀_sm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      have hflow := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
        (by linarith only [hτw_gt] : (0 : ℝ) < D.τ₀ w - 18 / 100) h0A_cont h0A_ic (by rw [D.hΦs0, hΦ₀0])
      intro t ht; have := hflow t ht; rwa [zero_add, sub_zero] at this
    -- Segment 0B (`[τ₀ w - 18/100, τ₀ w - 16/100]`): untouched vertical `γqMap` in `φ_q`!
    have hP₀_back : ∀ τ ∈ Set.Icc (-(18 / 100 : ℝ)) (-(16 / 100 : ℝ)),
        Φ₀ (D.τ₀ w + τ) x₀ = φ_q.symm (γqMap k s_q (joinLastEuc 4 (D.P₀ w, τ))) := by
      intro τ hτ
      have huniq := flow_morseGrad2_q_eq_5d hXcut₀_eq hΦ₀0 hΦ₀_curve hsq (by linarith only [hsq, hsq_lt]) hφq_ma hcb_q hφq_W₀ hφq_X
        (lt_of_lt_of_le hP₀_small (min_le_left _ _)) (by rw [abs_lt]; constructor <;> linarith only [hτ.1, hτ.2] : |τ| < 1 / 4)
      have h1 : Φ₀ (D.τ₀ w + τ) x₀ = Φ₀ τ (φ_q.symm (insertCoord k (D.P₀ w, s_q))) := by
        rw [← hhit.2.2, hΦ₀_add]; congr 1; ring
      rw [h1, huniq]; unfold γqMap; rw [splitLastEuc_joinLastEuc]
    have hseg0B : ∀ τ ∈ Set.Icc (-(18 / 100 : ℝ)) (-(16 / 100 : ℝ)),
        D.Φ_str (D.τ₀ w + τ) x₀ = φ_q.symm (γqMap k s_q (joinLastEuc 4 (D.P₀ w, τ))) ∧
        D.Φ_str (D.τ₀ w + τ) x₀ ∈ W₀ := by
      have h0B_vert := gammaQ_vertical_isIntegralCurve_5d hrq hsq (t_a := -(18 / 100 : ℝ)) (t_b := -(16 / 100 : ℝ))
        (by norm_num) (by norm_num) hφq_ma hcb_q (w := D.P₀ w)
        (by have h1 : ‖D.P₀ w‖ < D.R₁ / 2 := lt_of_lt_of_le hP₀_small (min_le_right _ _)
            linarith only [h1, D.hR₁_pos, D.hR₁_lt, D.hRcap_rq, hsq, hsq_lt, hrq])
        (fun τ hτ => by
          have h1 : ‖D.P₀ w‖ ≤ D.R_cap := le_trans (lt_of_lt_of_le hP₀_small (min_le_right _ _)).le (by linarith only [D.hR₁_pos, D.hR₁_lt])
          have hb := (D.hγq_tgt_of_band D.hRcap_pos le_rfl (by norm_num) (by norm_num)
            (γqMap k s_q (joinLastEuc 4 (D.P₀ w, τ))) ⟨_, ⟨⟨D.P₀ w, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact h1, ⟨hτ.1.le, hτ.2.le⟩⟩, rfl⟩, rfl⟩).1
          exact hφq_X _ (Metric.closedBall_subset_closedBall (by linarith only [hrq]) (Metric.ball_subset_closedBall hb)))
      have h0B_notK : ∀ τ ∈ Set.Ioo (-(18 / 100 : ℝ)) (-(16 / 100 : ℝ)),
          φ_q.symm (γqMap k s_q (joinLastEuc 4 (D.P₀ w, τ))) ∉ D.K_str := by
        intro τ hτ hmem
        have hEq' : φ_q.symm (γqMap k s_q (joinLastEuc 4 (D.P₀ w, τ))) =
            D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (S4 (D.P₀ w), τ))) := by
          rw [D.hφq'_symm, ← signFlip5_γqMap k D.su D.sv s_q (D.P₀ w) τ, S5.symm_apply_apply]
        have hS4_le : ‖S4 (D.P₀ w)‖ ≤ D.R_cap := by
          have h1 : S4 (D.P₀ w) ∈ S4 '' Metric.closedBall (0 : Euc4) D.R_cap :=
            ⟨D.P₀ w, by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [lt_of_lt_of_le hP₀_small (min_le_right _ _), D.hR₁_pos, D.hR₁_lt], rfl⟩
          rw [D.hS4_cb] at h1; rwa [Metric.mem_closedBall, dist_zero_right] at h1
        have hmem_pre : D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (S4 (D.P₀ w), τ))) ∈
            D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) D.R_cap ×ˢ Set.Ioo (-(18 / 100 : ℝ)) (-(16 / 100 : ℝ))))) :=
          ⟨_, ⟨_, ⟨⟨S4 (D.P₀ w), τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hS4_le, hτ⟩, rfl⟩, rfl⟩, rfl⟩
        have htgt0 : ∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) D.R_cap ×ˢ Set.Ioo (-(18 / 100 : ℝ)) (-(16 / 100 : ℝ)))), z ∈ D.φ_q'.target :=
          fun z hz => (D.hγq_tgt_of_band D.hRcap_pos le_rfl (by norm_num) (by norm_num) z
            (Set.image_mono (Set.image_mono (Set.prod_mono subset_rfl Set.Ioo_subset_Icc_self)) hz)).2
        have hI_lt : ∀ {a b : ℝ}, -(16 / 100 : ℝ) ≤ a → Disjoint (Set.Ioo (-(18 / 100 : ℝ)) (-(16 / 100 : ℝ))) (Set.Icc a b) := fun h => by
          rw [Set.disjoint_left]; intro s hs1 hs2; linarith only [hs1.2, hs2.1, h]
        rw [hEq', D.hKstr_eq] at hmem
        rcases hmem with ((h1 | h2) | h3) | h4
        · rw [D.hK₁_eq'] at h1; exact Set.disjoint_left.mp (hK_disj_of_time htgt0 htgt₁ (hI_lt le_rfl)) hmem_pre h1
        · rw [D.hK₂_eq] at h2; exact Set.disjoint_left.mp (hK_disj_of_time htgt0 htgt₂ (hI_lt (by norm_num))) hmem_pre h2
        · rw [D.hK₃_eq] at h3; exact Set.disjoint_left.mp (hK_disj_of_time htgt0 htgt₃ (hI_lt (by norm_num))) hmem_pre h3
        · rw [D.hK₄_eq] at h4; exact Set.disjoint_left.mp (hK_disj_of_time htgt0 htgt₄ (hI_lt (by norm_num))) hmem_pre h4
      have h0B_W₀ : ∀ τ ∈ Set.Icc (-(18 / 100 : ℝ)) (-(16 / 100 : ℝ)),
          φ_q.symm (γqMap k s_q (joinLastEuc 4 (D.P₀ w, τ))) ∈ W₀ := fun τ hτ => by
        rw [← hP₀_back τ hτ]; exact hhit.2.1 (D.τ₀ w + τ) ⟨by linarith only [hτw_gt, hτ.1], by linarith only [hτ.2]⟩
      have h0B_ic : D.X_str_cut.IsIntegralCurve (fun τ => φ_q.symm (γqMap k s_q (joinLastEuc 4 (D.P₀ w, τ))))
          (Set.Ioo (-(18 / 100 : ℝ)) (-(16 / 100 : ℝ))) :=
        hlift_W₀ h0B_vert.2 fun τ hτ => ⟨h0B_W₀ τ ⟨hτ.1.le, hτ.2.le⟩, D.hXstr_out _ (h0B_notK τ hτ)⟩
      have hstart : D.Φ_str (D.τ₀ w - 18 / 100) x₀ = φ_q.symm (γqMap k s_q (joinLastEuc 4 (D.P₀ w, -(18 / 100 : ℝ)))) := by
        rw [hseg0A _ ⟨by linarith only [hτw_gt], le_rfl⟩, show D.τ₀ w - 18 / 100 = D.τ₀ w + -(18 / 100 : ℝ) by ring]
        exact hP₀_back _ ⟨le_rfl, by norm_num⟩
      have heq := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
        (by norm_num : -(18 / 100 : ℝ) < -(16 / 100 : ℝ)) h0B_vert.1 h0B_ic hstart
      intro τ hτ
      have h1 := heq τ hτ
      rw [show D.τ₀ w - 18 / 100 + (τ - -(18 / 100 : ℝ)) = D.τ₀ w + τ by ring] at h1
      exact ⟨h1, by rw [h1]; exact h0B_W₀ τ hτ⟩
    -- Segment 1 (Band 1 `[-16/100, -14/100]`): `H₁(·, P₀ w)` takes `P₀ w` to `P₁u`!
    have hseg1 : ∀ τ ∈ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)),
        D.Φ_str (D.τ₀ w + τ) x₀ =
          φ_q.symm (γqMap k s_q (joinLastEuc 4 (D.H₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ)), D.P₀ w), τ))) ∧
        D.Φ_str (D.τ₀ w + τ) x₀ ∈ W₀ := by
      let γ₁ : ℝ → Euc4 := fun s => D.H₁ (s, D.P₀ w)
      have hP₀_cb : D.P₀ w ∈ Metric.closedBall (0 : Euc4) (D.R₁ / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (lt_of_lt_of_le hP₀_small (min_le_right _ _)).le
      have hγ₁_ic := D.hX₁_ic γ₁
        (fun s hs => D.hH₁_deriv_raw (D.P₀ w) hP₀_cb s hs (hH₁_bd s hs))
        (fun s hs => le_trans (hH₁_bd s hs) (by linarith only [D.hR₁_pos]))
      let c₁ : ℝ → M := fun τ => φ_q.symm (γqMap k s_q (joinLastEuc 4 (γ₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ))), τ)))
      have hc₁_K₁ : ∀ τ ∈ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)), c₁ τ ∈ D.K₁ := fun τ hτ => by
        rw [D.hK₁_eq]
        have hs : (τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith only [hτ.1]) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith only [hτ.2])⟩
        refine ⟨_, ⟨_, ⟨⟨γ₁ _, τ⟩, ⟨?_, hτ⟩, rfl⟩, rfl⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hH₁_bd _ hs, D.hR₁_pos]
      have hc₁_cont : ContinuousOn c₁ (Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))) := by
        have hy_cont : Continuous (fun τ : ℝ => γqMap k s_q (joinLastEuc 4 (γ₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ))), τ))) :=
          (contDiff_γqMap k s_q).continuous.comp ((joinLastEuc 4).continuous.comp
            ((D.hH₁_sm.continuous.comp (((continuous_id.sub continuous_const).div_const _).prodMk continuous_const)).prodMk continuous_id))
        refine φ_q.continuousOn_symm.comp hy_cont.continuousOn fun τ hτ => ?_
        have hs : (τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith only [hτ.1]) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith only [hτ.2])⟩
        have hball : γqMap k s_q (joinLastEuc 4 (γ₁ ((τ - -(16 / 100 : ℝ)) / (-(14 / 100 : ℝ) - -(16 / 100 : ℝ))), τ)) ∈ Metric.ball (0 : Euc5) (r_q / 2) :=
          (D.hγq_tgt_of_band D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) _
            ⟨_, ⟨⟨γ₁ _, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hH₁_bd _ hs, D.hR₁_pos], hτ⟩, rfl⟩, rfl⟩).1
        exact hcb_q (Metric.closedBall_subset_closedBall (by linarith only [hrq]) (Metric.ball_subset_closedBall hball))
      have hc₁_W₀ : ∀ τ ∈ Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ)), c₁ τ ∈ W₀ := fun τ hτ =>
        hφq_W₀ (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) (D.hK₁_ball (hc₁_K₁ τ hτ)))
      have hc₁_ic : D.X_str_cut.IsIntegralCurve c₁ (Set.Ioo (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))) :=
        hlift_W₀ hγ₁_ic fun τ hτ => by
          have hk := hc₁_K₁ τ ⟨hτ.1.le, hτ.2.le⟩
          refine ⟨hc₁_W₀ τ ⟨hτ.1.le, hτ.2.le⟩, D.hXstr_1 _ fun h => ?_⟩
          rcases h with (h2 | h3) | h4
          · exact Set.disjoint_left.mp D.h12 hk h2
          · exact Set.disjoint_left.mp D.h13 hk h3
          · exact Set.disjoint_left.mp D.h14 hk h4
      have hstart : D.Φ_str (D.τ₀ w + -(16 / 100 : ℝ)) x₀ = c₁ (-(16 / 100 : ℝ)) := by
        rw [(hseg0B _ ⟨by norm_num, le_rfl⟩).1]; dsimp [c₁, γ₁]; rw [sub_self, zero_div, D.hH₁_0]
      have heq := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
        (by norm_num : -(16 / 100 : ℝ) < -(14 / 100 : ℝ)) hc₁_cont hc₁_ic hstart
      intro τ hτ
      have h1 := heq τ hτ
      rw [show D.τ₀ w + -(16 / 100 : ℝ) + (τ - -(16 / 100 : ℝ)) = D.τ₀ w + τ by ring] at h1
      exact ⟨h1, by rw [h1]; exact hc₁_W₀ τ hτ⟩
    -- Reusable helper for untouched vertical gaps in `φ_q'`!
    have hgap_q' : ∀ {w_g : Euc4} {t_a t_b t_off : ℝ},
        ‖w_g‖ ≤ D.R_cap → -(14 / 100 : ℝ) ≤ t_a → t_a < t_b → t_b ≤ 0 →
        Disjoint (Set.Ioo t_a t_b) (Set.Icc (-(16 / 100 : ℝ)) (-(14 / 100 : ℝ))) →
        Disjoint (Set.Ioo t_a t_b) (Set.Icc (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ))) →
        Disjoint (Set.Ioo t_a t_b) (Set.Icc (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ))) →
        Disjoint (Set.Ioo t_a t_b) (Set.Icc (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ))) →
        D.Φ_str (t_off + t_a) x₀ = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, t_a))) →
        ∀ τ ∈ Set.Icc t_a t_b,
          D.Φ_str (t_off + τ) x₀ = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, τ))) ∧
          D.Φ_str (t_off + τ) x₀ ∈ W₀ := by
      intro w_g t_a t_b t_off hwg hta_ge hlt htb_le hd1 hd2 hd3 hd4 hstart
      have hcb_g : ∀ τ ∈ Set.Icc t_a t_b, γqMap k s_q (joinLastEuc 4 (w_g, τ)) ∈ Metric.ball (0 : Euc5) (r_q / 2) := fun τ hτ =>
        (D.hγq_tgt_of_band D.hRcap_pos le_rfl (by linarith only [hta_ge]) htb_le _
          ⟨_, ⟨⟨w_g, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hwg, hτ⟩, rfl⟩, rfl⟩).1
      have hvert := gammaQ_vertical_isIntegralCurve_5d hrq hsq (by linarith only [hta_ge] : -(1 / 4 : ℝ) < t_a) htb_le D.hφq'_ma D.hcb_q'
        (by linarith only [hwg, D.hRcap_rq, hsq, hsq_lt])
        (fun τ hτ => D.hφq'_X _ (Metric.closedBall_subset_closedBall (by linarith only [hrq]) (Metric.ball_subset_closedBall (hcb_g τ ⟨hτ.1.le, hτ.2.le⟩))))
      have hnotK : ∀ τ ∈ Set.Ioo t_a t_b, D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, τ))) ∉ D.K_str := fun τ hτ hmem => by
        have hmem_pre : D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, τ))) ∈
            D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) D.R_cap ×ˢ Set.Ioo t_a t_b))) :=
          ⟨_, ⟨_, ⟨⟨w_g, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hwg, hτ⟩, rfl⟩, rfl⟩, rfl⟩
        have htgt_g : ∀ z ∈ γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) D.R_cap ×ˢ Set.Ioo t_a t_b)), z ∈ D.φ_q'.target :=
          fun z hz => (D.hγq_tgt_of_band D.hRcap_pos le_rfl (by linarith only [hta_ge]) htb_le z
            (Set.image_mono (Set.image_mono (Set.prod_mono subset_rfl Set.Ioo_subset_Icc_self)) hz)).2
        rw [D.hKstr_eq] at hmem
        rcases hmem with ((h1 | h2) | h3) | h4
        · rw [D.hK₁_eq'] at h1; exact Set.disjoint_left.mp (hK_disj_of_time htgt_g htgt₁ hd1) hmem_pre h1
        · rw [D.hK₂_eq] at h2; exact Set.disjoint_left.mp (hK_disj_of_time htgt_g htgt₂ hd2) hmem_pre h2
        · rw [D.hK₃_eq] at h3; exact Set.disjoint_left.mp (hK_disj_of_time htgt_g htgt₃ hd3) hmem_pre h3
        · rw [D.hK₄_eq] at h4; exact Set.disjoint_left.mp (hK_disj_of_time htgt_g htgt₄ hd4) hmem_pre h4
      have hW₀_g : ∀ τ ∈ Set.Icc t_a t_b, D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, τ))) ∈ W₀ := fun τ hτ => by
        have h1 : D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (w_g, τ))) ∈ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) := by
          rw [← D.hφq'_img_ball]; exact ⟨_, hcb_g τ hτ, rfl⟩
        exact hφq_W₀ (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) h1)
      have hic := hlift_W₀ hvert.2 fun τ hτ => ⟨hW₀_g τ ⟨hτ.1.le, hτ.2.le⟩, D.hXstr_out _ (hnotK τ hτ)⟩
      have heq := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve hlt hvert.1 hic hstart
      intro τ hτ
      have h1 := heq τ hτ
      rw [show t_off + t_a + (τ - t_a) = t_off + τ by ring] at h1
      exact ⟨h1, by rw [h1]; exact hW₀_g τ hτ⟩
    -- Gap 1→2 (`[-14/100, -12/100]`): constant `S4 P₁u` in `φ_q'`!
    have hgap12_start : D.Φ_str (D.τ₀ w + -(14 / 100 : ℝ)) x₀ = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (S4 P₁u, -(14 / 100 : ℝ)))) := by
      rw [(hseg1 _ ⟨by norm_num, le_rfl⟩).1, div_self (by norm_num : (-(14 / 100 : ℝ) - -(16 / 100 : ℝ)) ≠ 0)]
      rw [D.hφq'_symm, ← signFlip5_γqMap k D.su D.sv s_q P₁u (-(14 / 100 : ℝ)), S5.symm_apply_apply]
    have hgap12 := hgap_q' (w_g := S4 P₁u) (t_off := D.τ₀ w)
      (by linarith only [lt_of_lt_of_le hS4P₁_small (min_le_right _ _), D.hR₂_pos, D.hR₂_lt]) le_rfl (by norm_num : -(14 / 100 : ℝ) < -(12 / 100 : ℝ)) (by norm_num)
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1]) hgap12_start
    -- Segment 2 (Band 2 `[-12/100, -10/100]`): `M_pad` takes `S4 P₁u` to `P₂ u`!
    have hseg2 : ∀ τ ∈ Set.Icc (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ)),
        D.Φ_str (D.τ₀ w + τ) x₀ =
          D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (matrix4ToCLM (D.M_pad ((τ - -(12 / 100 : ℝ)) / (-(10 / 100 : ℝ) - -(12 / 100 : ℝ)))) (S4 P₁u), τ))) ∧
        D.Φ_str (D.τ₀ w + τ) x₀ ∈ W₀ := by
      let γ₂ : ℝ → Euc4 := fun s => matrix4ToCLM (D.M_pad s) (S4 P₁u)
      have hS4_core : S4 P₁u ∈ Metric.ball (0 : Euc4) D.r₂_core := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hS4P₁_small (min_le_left _ _)
      have hγ₂_ic := D.hX₂_ic γ₂
        (fun s hs => D.hMpad_deriv_V₂ (S4 P₁u) hS4_core s hs (hM_bd s hs))
        (fun s hs => le_trans (hM_bd s hs) (by linarith only [D.hR₂_pos]))
      let c₂ : ℝ → M := fun τ => D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (γ₂ ((τ - -(12 / 100 : ℝ)) / (-(10 / 100 : ℝ) - -(12 / 100 : ℝ))), τ)))
      have hc₂_K₂ : ∀ τ ∈ Set.Icc (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ)), c₂ τ ∈ D.K₂ := fun τ hτ => by
        rw [D.hK₂_eq]
        have hs : (τ - -(12 / 100 : ℝ)) / (-(10 / 100 : ℝ) - -(12 / 100 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith only [hτ.1]) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith only [hτ.2])⟩
        refine ⟨_, ⟨_, ⟨⟨γ₂ _, τ⟩, ⟨?_, hτ⟩, rfl⟩, rfl⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hM_bd _ hs, D.hR₂_pos]
      have hγ₂_cont : Continuous γ₂ := D.hMpad_cont.comp (continuous_id.prodMk continuous_const)
      have hc₂_cont : ContinuousOn c₂ (Set.Icc (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ))) := by
        have hy_cont : Continuous (fun τ : ℝ => γqMap k s_q (joinLastEuc 4 (γ₂ ((τ - -(12 / 100 : ℝ)) / (-(10 / 100 : ℝ) - -(12 / 100 : ℝ))), τ))) :=
          (contDiff_γqMap k s_q).continuous.comp ((joinLastEuc 4).continuous.comp
            ((hγ₂_cont.comp ((continuous_id.sub continuous_const).div_const _)).prodMk continuous_id))
        refine D.φ_q'.continuousOn_symm.comp hy_cont.continuousOn fun τ hτ => ?_
        have hs : (τ - -(12 / 100 : ℝ)) / (-(10 / 100 : ℝ) - -(12 / 100 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith only [hτ.1]) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith only [hτ.2])⟩
        exact (D.hγq_tgt_of_band D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) _
          ⟨_, ⟨⟨γ₂ _, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hM_bd _ hs, D.hR₂_pos], hτ⟩, rfl⟩, rfl⟩).2
      have hc₂_W₀ : ∀ τ ∈ Set.Icc (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ)), c₂ τ ∈ W₀ := fun τ hτ => by
        have h1 : c₂ τ ∈ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) := by
          rw [← D.hφq'_img_ball]; exact D.hK₂_ball (hc₂_K₂ τ hτ)
        exact hφq_W₀ (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) h1)
      have hc₂_ic : D.X_str_cut.IsIntegralCurve c₂ (Set.Ioo (-(12 / 100 : ℝ)) (-(10 / 100 : ℝ))) :=
        hlift_W₀ hγ₂_ic fun τ hτ => by
          have hk := hc₂_K₂ τ ⟨hτ.1.le, hτ.2.le⟩
          refine ⟨hc₂_W₀ τ ⟨hτ.1.le, hτ.2.le⟩, D.hXstr_2 _ fun h => ?_⟩
          rcases h with (h1 | h3) | h4
          · exact Set.disjoint_left.mp D.h12 h1 hk
          · exact Set.disjoint_left.mp D.h23 hk h3
          · exact Set.disjoint_left.mp D.h24 hk h4
      have hstart : D.Φ_str (D.τ₀ w + -(12 / 100 : ℝ)) x₀ = c₂ (-(12 / 100 : ℝ)) := by
        rw [(hgap12 _ ⟨by norm_num, le_rfl⟩).1]; dsimp [c₂, γ₂]; rw [sub_self, zero_div, D.hMpad_start]
      have heq := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
        (by norm_num : -(12 / 100 : ℝ) < -(10 / 100 : ℝ)) hc₂_cont hc₂_ic hstart
      intro τ hτ
      have h1 := heq τ hτ
      rw [show D.τ₀ w + -(12 / 100 : ℝ) + (τ - -(12 / 100 : ℝ)) = D.τ₀ w + τ by ring] at h1
      exact ⟨h1, by rw [h1]; exact hc₂_W₀ τ hτ⟩
    -- Gap 2→3 (`[-10/100, -8/100]`): constant `P₂ u` in `φ_q'`!
    have hgap23_start : D.Φ_str (D.τ₀ w + -(10 / 100 : ℝ)) x₀ = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (D.P₂ u, -(10 / 100 : ℝ)))) := by
      rw [(hseg2 _ ⟨by norm_num, le_rfl⟩).1, div_self (by norm_num : (-(10 / 100 : ℝ) - -(12 / 100 : ℝ)) ≠ 0), hP₂u_eq]
    have hP₂_le_cap : ‖D.P₂ u‖ ≤ D.R_cap := by
      have h1 := hM_bd 1 ⟨zero_le_one, le_rfl⟩; rw [← hP₂u_eq] at h1; linarith only [h1, D.hR₂_pos, D.hR₂_lt]
    have hgap23 := hgap_q' (w_g := D.P₂ u) (t_off := D.τ₀ w)
      hP₂_le_cap (by norm_num) (by norm_num : -(10 / 100 : ℝ) < -(8 / 100 : ℝ)) (by norm_num)
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1]) hgap23_start
    -- Segment 3 (Band 3 `[-8/100, -6/100]`): `H₃(·, P₂ u)` takes `P₂ u` to `H₃(1, P₂ u) = u`!
    have hseg3 : ∀ τ ∈ Set.Icc (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ)),
        D.Φ_str (D.τ₀ w + τ) x₀ =
          D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (D.H₃ ((τ - -(8 / 100 : ℝ)) / (-(6 / 100 : ℝ) - -(8 / 100 : ℝ)), D.P₂ u), τ))) ∧
        D.Φ_str (D.τ₀ w + τ) x₀ ∈ W₀ := by
      let γ₃ : ℝ → Euc4 := fun s => D.H₃ (s, D.P₂ u)
      have hγ₃_ic := D.hX₃_ic γ₃
        (fun s hs => D.hH₃_deriv_V₃ (D.P₂ u) s hs (hH₃_bd s hs))
        (fun s hs => le_trans (hH₃_bd s hs) (by linarith only [D.hR₃_pos]))
      let c₃ : ℝ → M := fun τ => D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (γ₃ ((τ - -(8 / 100 : ℝ)) / (-(6 / 100 : ℝ) - -(8 / 100 : ℝ))), τ)))
      have hc₃_K₃ : ∀ τ ∈ Set.Icc (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ)), c₃ τ ∈ D.K₃ := fun τ hτ => by
        rw [D.hK₃_eq]
        have hs : (τ - -(8 / 100 : ℝ)) / (-(6 / 100 : ℝ) - -(8 / 100 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith only [hτ.1]) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith only [hτ.2])⟩
        refine ⟨_, ⟨_, ⟨⟨γ₃ _, τ⟩, ⟨?_, hτ⟩, rfl⟩, rfl⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hH₃_bd _ hs, D.hR₃_pos]
      have hc₃_cont : ContinuousOn c₃ (Set.Icc (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ))) := by
        have hy_cont : Continuous (fun τ : ℝ => γqMap k s_q (joinLastEuc 4 (γ₃ ((τ - -(8 / 100 : ℝ)) / (-(6 / 100 : ℝ) - -(8 / 100 : ℝ))), τ))) :=
          (contDiff_γqMap k s_q).continuous.comp ((joinLastEuc 4).continuous.comp
            ((D.hH₃_sm.continuous.comp (((continuous_id.sub continuous_const).div_const _).prodMk continuous_const)).prodMk continuous_id))
        refine D.φ_q'.continuousOn_symm.comp hy_cont.continuousOn fun τ hτ => ?_
        have hs : (τ - -(8 / 100 : ℝ)) / (-(6 / 100 : ℝ) - -(8 / 100 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith only [hτ.1]) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith only [hτ.2])⟩
        exact (D.hγq_tgt_of_band D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) _
          ⟨_, ⟨⟨γ₃ _, τ⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hH₃_bd _ hs, D.hR₃_pos], hτ⟩, rfl⟩, rfl⟩).2
      have hc₃_W₀ : ∀ τ ∈ Set.Icc (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ)), c₃ τ ∈ W₀ := fun τ hτ => by
        have h1 : c₃ τ ∈ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) := by
          rw [← D.hφq'_img_ball]; exact D.hK₃_ball (hc₃_K₃ τ hτ)
        exact hφq_W₀ (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) h1)
      have hc₃_ic : D.X_str_cut.IsIntegralCurve c₃ (Set.Ioo (-(8 / 100 : ℝ)) (-(6 / 100 : ℝ))) :=
        hlift_W₀ hγ₃_ic fun τ hτ => by
          have hk := hc₃_K₃ τ ⟨hτ.1.le, hτ.2.le⟩
          refine ⟨hc₃_W₀ τ ⟨hτ.1.le, hτ.2.le⟩, D.hXstr_3 _ fun h => ?_⟩
          rcases h with (h1 | h2) | h4
          · exact Set.disjoint_left.mp D.h13 h1 hk
          · exact Set.disjoint_left.mp D.h23 h2 hk
          · exact Set.disjoint_left.mp D.h34 hk h4
      have hstart : D.Φ_str (D.τ₀ w + -(8 / 100 : ℝ)) x₀ = c₃ (-(8 / 100 : ℝ)) := by
        rw [(hgap23 _ ⟨by norm_num, le_rfl⟩).1]; dsimp [c₃, γ₃]; rw [sub_self, zero_div, D.hH₃_0]
      have heq := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
        (by norm_num : -(8 / 100 : ℝ) < -(6 / 100 : ℝ)) hc₃_cont hc₃_ic hstart
      intro τ hτ
      have h1 := heq τ hτ
      rw [show D.τ₀ w + -(8 / 100 : ℝ) + (τ - -(8 / 100 : ℝ)) = D.τ₀ w + τ by ring] at h1
      exact ⟨h1, by rw [h1]; exact hc₃_W₀ τ hτ⟩
    -- Gap 3→4 (`[-6/100, -4/100]`): constant `u` in `φ_q'`!
    have hgap34_start : D.Φ_str (D.τ₀ w + -(6 / 100 : ℝ)) x₀ = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (u, -(6 / 100 : ℝ)))) := by
      rw [(hseg3 _ ⟨by norm_num, le_rfl⟩).1, div_self (by norm_num : (-(6 / 100 : ℝ) - -(8 / 100 : ℝ)) ≠ 0),
        D.hH₃_cancel u hu_lin]
    have hu_le_cap : ‖u‖ ≤ D.R_cap := by
      have h1 : ‖u‖ ≤ D.r_eq0 := by rwa [Metric.mem_closedBall, dist_zero_right] at hu_eq0
      linarith only [h1, D.hreq0_pos, D.hreq0_cap]
    have hgap34 := hgap_q' (w_g := u) (t_off := D.τ₀ w)
      hu_le_cap (by norm_num) (by norm_num : -(6 / 100 : ℝ) < -(4 / 100 : ℝ)) (by norm_num)
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.2, h2.1]) hgap34_start
    -- Segment 4 (Band 4 `[-4/100, -2/100]`): time equalization adding `Δ u = T_base - τ₀ w`!
    obtain ⟨σ, hσ_cont, hσ_0, hσ_end, hσ_Ioo, hσ_ic⟩ := D.hX₄_ic u hu_eq0
    let L₄ : ℝ := (-(2 / 100 : ℝ) - -(4 / 100 : ℝ)) + D.Δ u
    have hΔu_eq : D.Δ u = D.T_base - D.τ₀ w := by rw [D.hΔ_eq, hE_u]
    have hL₄_pos : 0 < L₄ := by
      have hnn : 0 ≤ D.Δ u := D.hΔ_nn u (Metric.closedBall_subset_ball (by linarith only [D.hreq0_pos]) hu_eq0)
      dsimp [L₄]; linarith only [hnn]
    have hseg4 : ∀ s ∈ Set.Icc (0 : ℝ) L₄,
        D.Φ_str ((D.τ₀ w - 4 / 100) + s) x₀ = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (u, σ s))) ∧
        D.Φ_str ((D.τ₀ w - 4 / 100) + s) x₀ ∈ W₀ := by
      let c₄ : ℝ → M := fun s => D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (u, σ s)))
      have hσ_Icc : ∀ s ∈ Set.Icc (0 : ℝ) L₄, σ s ∈ Set.Icc (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ)) := fun s hs => by
        by_cases h0 : s = 0
        · rw [h0, hσ_0]; exact ⟨le_rfl, by norm_num⟩
        · by_cases h1 : s = L₄
          · rw [h1, hσ_end]; exact ⟨by norm_num, le_rfl⟩
          · have ho := hσ_Ioo s ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
            exact ⟨ho.1.le, ho.2.le⟩
      have hc₄_K₄ : ∀ s ∈ Set.Icc (0 : ℝ) L₄, c₄ s ∈ D.K₄ := fun s hs => by
        rw [D.hK₄_eq]
        refine ⟨_, ⟨_, ⟨⟨u, σ s⟩, ⟨?_, hσ_Icc s hs⟩, rfl⟩, rfl⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hu_eq0 ⊢; linarith only [hu_eq0, D.hreq0_pos]
      have hc₄_cont : ContinuousOn c₄ (Set.Icc 0 L₄) := by
        have hy_cont : ContinuousOn (fun s => γqMap k s_q (joinLastEuc 4 (u, σ s))) (Set.Icc 0 L₄) :=
          (contDiff_γqMap k s_q).continuous.comp_continuousOn ((joinLastEuc 4).continuous.comp_continuousOn
            (continuousOn_const.prodMk hσ_cont))
        refine D.φ_q'.continuousOn_symm.comp hy_cont fun s hs => ?_
        exact (D.hγq_tgt_of_band (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) _
          ⟨_, ⟨⟨u, σ s⟩, ⟨Metric.closedBall_subset_closedBall (by linarith only [D.hreq0_pos]) hu_eq0, hσ_Icc s hs⟩, rfl⟩, rfl⟩).2
      have hc₄_W₀ : ∀ s ∈ Set.Icc (0 : ℝ) L₄, c₄ s ∈ W₀ := fun s hs => by
        have h1 : c₄ s ∈ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) := by
          rw [← D.hφq'_img_ball]; exact D.hK₄_ball (hc₄_K₄ s hs)
        exact hφq_W₀ (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) h1)
      have hc₄_ic : D.X_str_cut.IsIntegralCurve c₄ (Set.Ioo 0 L₄) :=
        hlift_W₀ hσ_ic fun s hs => by
          have hk := hc₄_K₄ s ⟨hs.1.le, hs.2.le⟩
          refine ⟨hc₄_W₀ s ⟨hs.1.le, hs.2.le⟩, D.hXstr_4 _ fun h => ?_⟩
          rcases h with (h1 | h2) | h3
          · exact Set.disjoint_left.mp D.h14 h1 hk
          · exact Set.disjoint_left.mp D.h24 h2 hk
          · exact Set.disjoint_left.mp D.h34 h3 hk
      have hstart : D.Φ_str (D.τ₀ w - 4 / 100) x₀ = c₄ 0 := by
        dsimp only [c₄]
        rw [show D.τ₀ w - 4 / 100 = D.τ₀ w + -(4 / 100 : ℝ) by ring, (hgap34 _ ⟨by norm_num, le_rfl⟩).1, hσ_0]
      have heq := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve hL₄_pos hc₄_cont hc₄_ic hstart
      intro s hs
      have h1 := heq s hs; rw [sub_zero] at h1
      exact ⟨h1, by rw [h1]; exact hc₄_W₀ s hs⟩
    -- Gap 4→5 (`[-2/100, 0]`): constant `u` arriving at `(u, s_q)` at EXACT time `T_base`!
    have hgap45_start : D.Φ_str (D.T_base + -(2 / 100 : ℝ)) x₀ = D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (u, -(2 / 100 : ℝ)))) := by
      have h1 := (hseg4 L₄ ⟨hL₄_pos.le, le_rfl⟩).1
      rw [hσ_end, show (D.τ₀ w - 4 / 100) + L₄ = D.T_base + -(2 / 100 : ℝ) by dsimp [L₄]; rw [hΔu_eq]; ring] at h1
      exact h1
    have hgap45 := hgap_q' (w_g := u) (t_off := D.T_base)
      hu_le_cap (by norm_num) (by norm_num : -(2 / 100 : ℝ) < 0) le_rfl
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2])
      (by rw [Set.disjoint_left]; intro s h1 h2; linarith only [h1.1, h2.2]) hgap45_start
    -- Final segment (`[T_base, T_base + t_in]`): untouched `morseGrad2 (k + 1)` inside `closedBall 0 r_q'`!
    have hφq'_Xstr_inner : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q', chartVec D.φ_q' D.X_str_cut.toFun y = morseGrad2 (k.1 + 1) y := by
      intro y hy
      have hmem_cb : D.φ_q'.symm y ∈ φ_q.symm '' Metric.closedBall (0 : Euc5) r_q' := by
        rw [← D.hφq'_img_cb r_q' hrq'_pos]; exact ⟨y, hy, rfl⟩
      have hnotK : D.φ_q'.symm y ∉ D.K_str := fun h => Set.disjoint_left.mp D.hKstr_disj_inner h hmem_cb
      have hW₀_y : D.φ_q'.symm y ∈ W₀ := hφq_W₀ (Set.image_mono hcb_q'_sub hmem_cb)
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) D.φ_q' (D.φ_q'.symm y) (D.X_str_cut.toFun (D.φ_q'.symm y)) = _
      rw [D.hXstrcut_eq _ hW₀_y, D.hXstr_out _ hnotK]
      exact D.hφq'_X y (hcb_q'_sub hy)
    have hseg5 : ∀ τ ∈ Set.Icc (0 : ℝ) D.t_in,
        D.Φ_str (D.T_base + τ) x₀ = D.φ_q'.symm (insertCoord k (expScale4 k τ u, s_q * Real.exp (-2 * τ))) ∧
        D.Φ_str (D.T_base + τ) x₀ ∈ W₀ := by
      have hbase_at : D.Φ_str D.T_base x₀ = D.φ_q'.symm (insertCoord k (u, s_q)) := by
        have h1 := (hgap45 0 ⟨by norm_num, le_rfl⟩).1
        rw [add_zero] at h1; rw [h1]; dsimp only [γqMap]
        rw [splitLastEuc_joinLastEuc]; dsimp only
        rw [expScale4_zero, mul_zero, Real.exp_zero, mul_one]
      have hpos := flow_morseGrad2_q_pos_5d D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve hsq D.htin_pos
        D.hφq'_ma (hcb_q'_sub.trans D.hcb_q') hφq'_Xstr_inner (by rw [D.hetin_pos]; exact hu_fit)
      intro τ hτ
      have hEq : D.Φ_str (D.T_base + τ) x₀ = D.φ_q'.symm (insertCoord k (expScale4 k τ u, s_q * Real.exp (-2 * τ))) := by
        rw [show D.T_base + τ = τ + D.T_base by ring, ← D.hΦs_add, hbase_at, hpos τ hτ]
      refine ⟨hEq, ?_⟩
      rw [hEq]
      have hy_cb : insertCoord k (expScale4 k τ u, s_q * Real.exp (-2 * τ)) ∈ Metric.closedBall (0 : Euc5) r_q' := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have he1 : Real.exp (2 * |τ|) ≤ 5 := by
          rw [abs_of_nonneg hτ.1, ← D.hetin_pos]; exact Real.exp_le_exp.mpr (by linarith only [hτ.2])
        have he2 : Real.exp (-2 * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hτ.1])
        calc ‖insertCoord k (expScale4 k τ u, s_q * Real.exp (-2 * τ))‖
            ≤ ‖expScale4 k τ u‖ + |s_q * Real.exp (-2 * τ)| := norm_insertCoord_le k _ _
          _ ≤ Real.exp (2 * |τ|) * ‖u‖ + s_q * Real.exp (-2 * τ) := by
                rw [abs_of_pos (mul_pos hsq (Real.exp_pos _))]; linarith only [norm_expScale4_le k τ u]
          _ ≤ 5 * ‖u‖ + s_q := by nlinarith only [he1, he2, norm_nonneg u, hsq]
          _ ≤ r_q' := hu_fit
      have hmem : D.φ_q'.symm (insertCoord k (expScale4 k τ u, s_q * Real.exp (-2 * τ))) ∈ φ_q.symm '' Metric.closedBall (0 : Euc5) r_q := by
        rw [← D.hφq'_img_cb r_q hrq]; exact ⟨_, hcb_q'_sub hy_cb, rfl⟩
      exact hφq_W₀ hmem
    refine ⟨?_, ?_, ?_⟩
    · -- Cover `[0, T_big]` by the 11 consecutive intervals!
      intro t ht
      by_cases c0A : t ≤ D.τ₀ w - 18 / 100
      · rw [hseg0A t ⟨ht.1, c0A⟩]; exact hhit.2.1 t ⟨ht.1, by linarith only [c0A]⟩
      · by_cases c0B : t ≤ D.τ₀ w - 16 / 100
        · have h := (hseg0B (t - D.τ₀ w) ⟨by linarith only [c0A], by linarith only [c0B]⟩).2
          rwa [show D.τ₀ w + (t - D.τ₀ w) = t by ring] at h
        · by_cases c1 : t ≤ D.τ₀ w - 14 / 100
          · have h := (hseg1 (t - D.τ₀ w) ⟨by linarith only [c0B], by linarith only [c1]⟩).2
            rwa [show D.τ₀ w + (t - D.τ₀ w) = t by ring] at h
          · by_cases c12 : t ≤ D.τ₀ w - 12 / 100
            · have h := (hgap12 (t - D.τ₀ w) ⟨by linarith only [c1], by linarith only [c12]⟩).2
              rwa [show D.τ₀ w + (t - D.τ₀ w) = t by ring] at h
            · by_cases c2 : t ≤ D.τ₀ w - 10 / 100
              · have h := (hseg2 (t - D.τ₀ w) ⟨by linarith only [c12], by linarith only [c2]⟩).2
                rwa [show D.τ₀ w + (t - D.τ₀ w) = t by ring] at h
              · by_cases c23 : t ≤ D.τ₀ w - 8 / 100
                · have h := (hgap23 (t - D.τ₀ w) ⟨by linarith only [c2], by linarith only [c23]⟩).2
                  rwa [show D.τ₀ w + (t - D.τ₀ w) = t by ring] at h
                · by_cases c3 : t ≤ D.τ₀ w - 6 / 100
                  · have h := (hseg3 (t - D.τ₀ w) ⟨by linarith only [c23], by linarith only [c3]⟩).2
                    rwa [show D.τ₀ w + (t - D.τ₀ w) = t by ring] at h
                  · by_cases c34 : t ≤ D.τ₀ w - 4 / 100
                    · have h := (hgap34 (t - D.τ₀ w) ⟨by linarith only [c3], by linarith only [c34]⟩).2
                      rwa [show D.τ₀ w + (t - D.τ₀ w) = t by ring] at h
                    · by_cases c4 : t ≤ D.T_base - 2 / 100
                      · have hs_le : t - (D.τ₀ w - 4 / 100) ≤ L₄ := by dsimp [L₄]; rw [hΔu_eq]; linarith only [c4]
                        have h := (hseg4 (t - (D.τ₀ w - 4 / 100)) ⟨by linarith only [c34], hs_le⟩).2
                        rwa [show (D.τ₀ w - 4 / 100) + (t - (D.τ₀ w - 4 / 100)) = t by ring] at h
                      · by_cases c45 : t ≤ D.T_base
                        · have h := (hgap45 (t - D.T_base) ⟨by linarith only [c4], by linarith only [c45]⟩).2
                          rwa [show D.T_base + (t - D.T_base) = t by ring] at h
                        · have h := (hseg5 (t - D.T_base) ⟨by linarith only [c45], by linarith only [ht.2]⟩).2
                          rwa [show D.T_base + (t - D.T_base) = t by ring] at h
    · -- Endpoint at `t = T_big = T_base + t_in`!
      have h5 := (hseg5 D.t_in ⟨D.htin_pos.le, le_rfl⟩).1
      rw [h5]
      have hw_back : expScale4 k D.t_in u = w := by rw [← D.hEin_eq, hE_u]
      have hsq_back : s_q * Real.exp (-2 * D.t_in) = s_q' := by rw [D.hetin_neg]; dsimp [s_q']; ring
      rw [hw_back, hsq_back]
    · -- Positivity of `X_str.lieDeriv F` along `w = 0` for ALL `t ∈ [0, T_big]`!
      intro hw0 t ht
      subst hw0
      apply D.hXstr_pos
      have hu0 : u = 0 := map_zero _
      have hP1u0 : P₁u = 0 := by dsimp [P₁u]; rw [D.hP₀_0, D.hH₁_zero]
      have hP2u0 : D.P₂ u = 0 := by rw [hu0, D.hP₂_0]
      have hγq_pos : ∀ s : ℝ, -(18 / 100 : ℝ) ≤ s → s ≤ 0 →
          0 < X.lieDeriv F (D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (0, s)))) := fun s hs1 hs2 => by
        apply hray_pos
        · have hb := (D.hγq_tgt_of_band D.hRcap_pos le_rfl (by norm_num : -(1 / 4 : ℝ) < -(18 / 100 : ℝ)) le_rfl
            _ ⟨_, ⟨⟨0, s⟩, ⟨Metric.mem_closedBall_self D.hRcap_pos.le, ⟨hs1, hs2⟩⟩, rfl⟩, rfl⟩).1
          exact Metric.ball_subset_ball (by linarith only [hrq]) hb
        · intro h0; have hk := congrArg (fun z : Euc5 => z k) h0
          unfold γqMap at hk; rw [splitLastEuc_joinLastEuc, insertCoord_apply_same] at hk
          exact (mul_pos hsq (Real.exp_pos _)).ne' hk
      have hγq_eq_q : ∀ s : ℝ, φ_q.symm (γqMap k s_q (joinLastEuc 4 (0, s))) =
          D.φ_q'.symm (γqMap k s_q (joinLastEuc 4 (0, s))) := fun s => by
        have h0 := signFlip5_γqMap k D.su D.sv s_q 0 s
        rw [map_zero] at h0
        rw [D.hφq'_symm]
        conv_rhs => rw [← h0]
        rw [S5.symm_apply_apply]
      by_cases c0A : t ≤ D.τ₀ 0 - 18 / 100
      · rw [hseg0A t ⟨ht.1, c0A⟩]; exact hγ₀_pos t ⟨ht.1, by rw [D.hτ₀_0] at c0A; linarith only [c0A]⟩
      · by_cases c0B : t ≤ D.τ₀ 0 - 16 / 100
        · have h := (hseg0B (t - D.τ₀ 0) ⟨by linarith only [c0A], by linarith only [c0B]⟩).1
          rw [show D.τ₀ 0 + (t - D.τ₀ 0) = t by ring, D.hP₀_0, hγq_eq_q] at h
          rw [h]; exact hγq_pos (t - D.τ₀ 0) (by linarith only [c0A]) (by linarith only [c0B])
        · by_cases c1 : t ≤ D.τ₀ 0 - 14 / 100
          · have h := (hseg1 (t - D.τ₀ 0) ⟨by linarith only [c0B], by linarith only [c1]⟩).1
            rw [show D.τ₀ 0 + (t - D.τ₀ 0) = t by ring, D.hP₀_0, D.hH₁_zero, hγq_eq_q] at h
            rw [h]; exact hγq_pos (t - D.τ₀ 0) (by linarith only [c0B]) (by linarith only [c1])
          · by_cases c12 : t ≤ D.τ₀ 0 - 12 / 100
            · have h := (hgap12 (t - D.τ₀ 0) ⟨by linarith only [c1], by linarith only [c12]⟩).1
              rw [show D.τ₀ 0 + (t - D.τ₀ 0) = t by ring, hP1u0, map_zero] at h
              rw [h]; exact hγq_pos (t - D.τ₀ 0) (by linarith only [c1]) (by linarith only [c12])
            · by_cases c2 : t ≤ D.τ₀ 0 - 10 / 100
              · have h := (hseg2 (t - D.τ₀ 0) ⟨by linarith only [c12], by linarith only [c2]⟩).1
                rw [show D.τ₀ 0 + (t - D.τ₀ 0) = t by ring, hP1u0, map_zero, D.hMpad_0] at h
                rw [h]; exact hγq_pos (t - D.τ₀ 0) (by linarith only [c12]) (by linarith only [c2])
              · by_cases c23 : t ≤ D.τ₀ 0 - 8 / 100
                · have h := (hgap23 (t - D.τ₀ 0) ⟨by linarith only [c2], by linarith only [c23]⟩).1
                  rw [show D.τ₀ 0 + (t - D.τ₀ 0) = t by ring, hP2u0] at h
                  rw [h]; exact hγq_pos (t - D.τ₀ 0) (by linarith only [c2]) (by linarith only [c23])
                · by_cases c3 : t ≤ D.τ₀ 0 - 6 / 100
                  · have h := (hseg3 (t - D.τ₀ 0) ⟨by linarith only [c23], by linarith only [c3]⟩).1
                    rw [show D.τ₀ 0 + (t - D.τ₀ 0) = t by ring, hP2u0, D.hH₃_zero] at h
                    rw [h]; exact hγq_pos (t - D.τ₀ 0) (by linarith only [c23]) (by linarith only [c3])
                  · by_cases c34 : t ≤ D.τ₀ 0 - 4 / 100
                    · have h := (hgap34 (t - D.τ₀ 0) ⟨by linarith only [c3], by linarith only [c34]⟩).1
                      rw [show D.τ₀ 0 + (t - D.τ₀ 0) = t by ring, hu0] at h
                      rw [h]; exact hγq_pos (t - D.τ₀ 0) (by linarith only [c3]) (by linarith only [c34])
                    · by_cases c4 : t ≤ D.T_base - 2 / 100
                      · have hs_le : t - (D.τ₀ 0 - 4 / 100) ≤ L₄ := by dsimp [L₄]; rw [hΔu_eq]; linarith only [c4]
                        have h := (hseg4 (t - (D.τ₀ 0 - 4 / 100)) ⟨by linarith only [c34], hs_le⟩).1
                        rw [show (D.τ₀ 0 - 4 / 100) + (t - (D.τ₀ 0 - 4 / 100)) = t by ring, hu0] at h
                        rw [h]
                        have hσ_bd : σ (t - (D.τ₀ 0 - 4 / 100)) ∈ Set.Icc (-(4 / 100 : ℝ)) (-(2 / 100 : ℝ)) := by
                          by_cases hs0 : t - (D.τ₀ 0 - 4 / 100) = 0
                          · rw [hs0, hσ_0]; exact ⟨le_rfl, by norm_num⟩
                          · by_cases hs1 : t - (D.τ₀ 0 - 4 / 100) = L₄
                            · rw [hs1, hσ_end]; exact ⟨by norm_num, le_rfl⟩
                            · have ho := hσ_Ioo _ ⟨lt_of_le_of_ne (by linarith only [c34]) (Ne.symm hs0), lt_of_le_of_ne hs_le hs1⟩
                              exact ⟨ho.1.le, ho.2.le⟩
                        exact hγq_pos _ (by linarith only [hσ_bd.1]) (by linarith only [hσ_bd.2])
                      · by_cases c45 : t ≤ D.T_base
                        · have h := (hgap45 (t - D.T_base) ⟨by linarith only [c4], by linarith only [c45]⟩).1
                          rw [show D.T_base + (t - D.T_base) = t by ring, hu0] at h
                          rw [h]; exact hγq_pos (t - D.T_base) (by linarith only [c4]) (by linarith only [c45])
                        · have h := (hseg5 (t - D.T_base) ⟨by linarith only [c45], by linarith only [ht.2]⟩).1
                          rw [show D.T_base + (t - D.T_base) = t by ring, hu0, expScale4_zero_vec] at h
                          rw [h]
                          apply hray_pos
                          · rw [Metric.mem_ball, dist_zero_right]
                            have he1 : Real.exp (-2 * (t - D.T_base)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [c45])
                            calc ‖insertCoord k (0, s_q * Real.exp (-2 * (t - D.T_base)))‖
                                ≤ ‖(0 : Euc4)‖ + |s_q * Real.exp (-2 * (t - D.T_base))| := norm_insertCoord_le k _ _
                              _ = s_q * Real.exp (-2 * (t - D.T_base)) := by rw [norm_zero, zero_add, abs_of_pos (mul_pos hsq (Real.exp_pos _))]
                              _ < r_q := by nlinarith only [he1, hsq, hsq_lt]
                          · intro h0; have hk := congrArg (fun z : Euc5 => z k) h0
                            rw [insertCoord_apply_same] at hk; exact (mul_pos hsq (Real.exp_pos _)).ne' hk
  have hP_id_str : ∀ w ∈ Metric.ball (0 : Euc4) D.r_eq,
      (∀ t ∈ Set.Icc (0 : ℝ) T_big, D.Φ_str t (φ_p.symm (insertCoord k (w, s_p))) ∈ W₀) ∧
      D.Φ_str T_big (φ_p.symm (insertCoord k (w, s_p))) = D.φ_q'.symm (insertCoord k (w, s_q')) := fun w hw =>
    ⟨(hP_id_str_full w hw).1, (hP_id_str_full w hw).2.1⟩
  have hγ₀_pos_str : ∀ t ∈ Set.Icc (0 : ℝ) T_big,
      0 < D.X_str.lieDeriv F (D.Φ_str t (φ_p.symm (insertCoord k (0, s_p)))) :=
    (hP_id_str_full 0 (Metric.mem_ball_self D.hreq_pos)).2.2 rfl
  -- Invoke `exists_mobius_cancel_chart_5d` on `(D.X_str, D.X_str_cut, D.Φ_str, φ_p, D.φ_q', r_p, r_q', s_p, s_q', T_big)`!
  have hφp_Xstr : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p D.X_str.toFun y = morseGrad2 k.1 y := fun y hy => by
    have hnotK : φ_p.symm y ∉ D.K_str := fun h =>
      Set.disjoint_left.mp hφpq_disj ⟨y, hy, rfl⟩
        (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) (D.hKstr_ball h))
    change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_p (φ_p.symm y) (D.X_str.toFun (φ_p.symm y)) = _
    rw [D.hXstr_out _ hnotK]; exact hφp_X y hy
  have hφq'_Xstr : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q', chartVec D.φ_q' D.X_str.toFun y = morseGrad2 (k.1 + 1) y := fun y hy => by
    have hmem : D.φ_q'.symm y ∈ φ_q.symm '' Metric.closedBall (0 : Euc5) r_q' := by
      rw [← D.hφq'_img_cb r_q' hrq'_pos]; exact ⟨y, hy, rfl⟩
    have hnotK : D.φ_q'.symm y ∉ D.K_str := fun h => Set.disjoint_left.mp D.hKstr_disj_inner h hmem
    change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) D.φ_q' (D.φ_q'.symm y) (D.X_str.toFun (D.φ_q'.symm y)) = _
    rw [D.hXstr_out _ hnotK]; exact D.hφq'_X y (hcb_q'_sub hy)
  have hφq'_zero : D.φ_q'.symm 0 = q := by rw [D.hφq'_symm, map_zero, hq_zero]
  have hφq'_W₀ : D.φ_q'.symm '' Metric.closedBall (0 : Euc5) r_q' ⊆ W₀ := by
    rw [D.hφq'_img_cb r_q' hrq'_pos]; exact (Set.image_mono hcb_q'_sub).trans hφq_W₀
  have hφpq'_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p) (D.φ_q'.symm '' Metric.closedBall (0 : Euc5) r_q') := by
    rw [D.hφq'_img_cb r_q' hrq'_pos]; exact hφpq_disj.mono_right (Set.image_mono hcb_q'_sub)
  have hFpq'_lt : F p + r_p ^ 2 < F q - r_q' ^ 2 := by
    have hle : r_q' ^ 2 ≤ r_q ^ 2 := pow_le_pow_left₀ hrq'_pos.le (by dsimp [r_q']; linarith only [hsq, hsq_lt]) 2
    linarith only [hFpq_lt, hle]
  obtain ⟨ψ_ch, R_ch, δ_x, hRch_pos, hδx_pos, hδx_lt, hψch_ma, hψch_tgt, hψch_W₀, hp_ch, hq_ch, hP_piece, hQ_piece, hψch_X⟩ :=
    exists_mobius_cancel_chart_5d hF hW₀_open D.hXstrcut_eq D.hΦs0 D.hΦs_add D.hΦs_sm D.hΦs_curve
      hrp hrq'_pos hsp hsp_lt hsq'_pos hsq'_lt D.hreq_pos hTbig_pos
      hφp_ma D.hφq'_ma hcb_p (hcb_q'_sub.trans D.hcb_q') hp_zero hφq'_zero hφp_W₀ hφq'_W₀ hφpq'_disj
      hφp_F (fun y hy => D.hφq'_F y (hcb_q'_sub hy)) hφp_Xstr hφq'_Xstr hFpq'_lt hP_id_str hγ₀_pos_str
  exact ⟨ψ_ch, R_ch, δ_x, hRch_pos, hδx_pos, hδx_lt, hψch_ma, hψch_tgt, hψch_W₀, hp_ch, hq_ch, hP_piece, hQ_piece, hψch_X⟩

/-- **Part 4A — 4-Band Poincaré Straightening + Exact Möbius Cancellation Chart**:
Chains Bands 1–4 (`Step 2A` → `signFlip5` → `Step 2B` → `Step 2C` → `exists_gammaQ_time_equalize_5d`)
localized inside 4 pairwise-disjoint compact `γqMap` time shells in `φ_q.symm '' ball 0 (r_q / 2)`,
and invokes `exists_mobius_cancel_chart_5d` to build a maximal-atlas chart `ψ_ch` pushing
`modelMorseVF k` identically onto the straightened vector field `X_straight`! -/
theorem exists_straighten_poincare_to_id_5d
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
    {k : Fin 5} {p q : M} {r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hT₀ : 0 < T₀)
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
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2)
    (hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ W₀)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (insertCoord k (0, s_p))) = φ_q.symm (insertCoord k (0, s_q)))
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))))
    (htrans : ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ w) (φ_p.symm (insertCoord k (w, s_p))) = φ_q.symm (insertCoord k (P w, s_q))) →
      ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0) :
    ∃ (X_str : SmoothVectorField 5 M) (K_str : Set M)
      (ψ_ch : OpenPartialHomeomorph M Euc5) (R_ch δ_x : ℝ),
      IsCompact K_str ∧
      K_str ⊆ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) ∧
      Disjoint K_str (φ_q.symm '' Metric.closedBall (0 : Euc5) ((102 / 100 : ℝ) * s_q)) ∧
      (∀ x ∉ K_str, X_str.toFun x = X.toFun x) ∧
      (∀ x : M, 0 < X.lieDeriv F x → 0 < X_str.lieDeriv F x) ∧
      (∀ x : M, X.lieDeriv F x = 0 → X_str.lieDeriv F x = 0) ∧
      0 < R_ch ∧ 0 < δ_x ∧ δ_x < 1 / 4 ∧
      ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x} ∧
      ψ_ch.source ⊆ W₀ ∧
      ψ_ch.symm (EuclideanSpace.single k (-1 : ℝ)) = p ∧
      ψ_ch.symm (EuclideanSpace.single k (1 : ℝ)) = q ∧
      (∀ y ∈ ψ_ch.target, chartVec ψ_ch X_str.toFun y = modelMorseVF k y) := by
  obtain ⟨⟨D, _⟩⟩ := build_four_band_data_5d hF hW₀_open hKcut₀_cpt hXcut₀_eq hXcut₀_van
    hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp hsp_lt hsq hsq_lt hT₀
    hφp_ma hφq_ma hcb_p hcb_q hφp_W₀ hφq_W₀ hφpq_disj hφq_F hφp_X hφq_X hγ₀_W₀ hγ₀_end hγ₀_pos htrans
  obtain ⟨ψ_ch, R_ch, δ_x, hRch_pos, hδx_pos, hδx_lt, hψch_ma, hψch_tgt, hψch_W₀, hp_ch, hq_ch, _, _, hψch_X⟩ :=
    exists_mobius_cancel_chart_of_fourBand_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
      hrp hrq hsp hsp_lt hsq hsq_lt hφp_ma hφq_ma hcb_p hcb_q hp_zero hq_zero
      hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφp_X hφq_X hFpq_lt hγ₀_pos D
  exact ⟨D.X_str, D.K_str, ψ_ch, R_ch, δ_x, D.hKstr_cpt, D.hKstr_ball, D.hKstr_disj_inner,
    D.hXstr_out, D.hXstr_pos, D.hXstr_zero, hRch_pos, hδx_pos, hδx_lt, hψch_ma, hψch_tgt, hψch_W₀, hp_ch, hq_ch, hψch_X⟩

end Part4AMilnorStraighten

end Poincare4DModern.Outer
