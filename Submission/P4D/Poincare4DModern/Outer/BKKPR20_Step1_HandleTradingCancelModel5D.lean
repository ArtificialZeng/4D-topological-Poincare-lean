import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingLocalModels5D
import Submission.P4D.Poincare4DModern.DiffTop.MilnorGradientFlow5D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Handle Trading — Milnor First Cancellation Local Model & Flow-Time Height Reconstruction

This helper module provides the two analytic engines behind Milnor's First Cancellation Theorem
(Milnor Theorem 5.4) for **all five index pairs** `k ∈ {0, 1, 2, 3, 4}` in dimension 5:

1. **Part 1 — Exact 1D Flow-Time Height Interpolation (`cancelHeightInterp`)**:
   Using the exact antiderivative `smoothTransInt u = ∫_0^u Real.smoothTransition v dv`, builds a
   closed-form jointly `C^∞` interpolation `cancelHeightInterp a b η L t` on `{3η < L}` satisfying:
   - `cancelHeightInterp a b η (b - a) t = a + t` identically,
   - `cancelHeightInterp a b η L t = a + t` for `t ≤ η`,
   - `cancelHeightInterp a b η L t = b - (L - t)` for `L - η ≤ t`,
   - strictly positive `t`-derivative `∂_t cancelHeightInterp > 0` for **every** `L > 3η`!

2. **Part 2 — Zero-Free Cobordism Height Reconstruction (`exists_zeroFree_height_of_transiting_vf_5d`)**:
   Given a compactly modified normalized vector field `X_1` with global `C^∞` flow `Φ` whose
   trajectories through `K_mod ⊆ {a + 2η < F < b - 2η}` transit cleanly from `{F = a}` to `{F = b}`
   inside an open region `W_reg` (where `X_1.lieDeriv F = 1` outside `K_mod`), constructs a globally
   `C^∞` function `F_new : M → ℝ` agreeing identically with `F` outside the compact saturation
   `K_sat ∩ {a + η/2 ≤ F ≤ b - η/2}` and satisfying `0 < X_1.lieDeriv F_new x` at every transiting point!

3. **Part 3 — 5D Box-Cancellation Model (`modelMorseVF`, `modelCancelVF`) for All `k : Fin 5`**:
   Defines the standard decoupled Morse flow `modelMorseVF k y = (-2u, 1 - x², +2v)` and its
   box-localized zero-free cancellation `modelCancelVF k δ_x ρ` supported in the product box
   `B_ρ = {uSq k ≤ ρ² ∧ vSq k ≤ ρ² ∧ |y k| ≤ 1 + 2δ_x/3}`, proving `modelCancelVF ≠ 0` everywhere,
   exact exponential laws for `uSq` and `vSq`, uniform-time forward/backward exit from `B_ρ`, and
   exact characterization of the exit faces!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5

/-! ## Part 1 — Exact 1D Flow-Time Height Interpolation (`cancelHeightInterp`) -/

section Part1HeightInterp

/-- Exact antiderivative of `Real.smoothTransition` normalized at `0`. -/
def smoothTransInt (u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, Real.smoothTransition v

lemma hasDerivAt_smoothTransInt (u : ℝ) :
    HasDerivAt smoothTransInt (Real.smoothTransition u) u := by
  have hcont : Continuous Real.smoothTransition := (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter _ _)
    hcont.continuousAt

lemma deriv_smoothTransInt : deriv smoothTransInt = Real.smoothTransition :=
  funext fun u => (hasDerivAt_smoothTransInt u).deriv

lemma contDiff_smoothTransInt : ContDiff ℝ ∞ smoothTransInt := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u =>
      (hasDerivAt_smoothTransInt u).continuousAt)
  | succ m =>
    have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiff_succ_iff_deriv]
    refine ⟨fun u => (hasDerivAt_smoothTransInt u).differentiableAt, by simp, ?_⟩
    rw [deriv_smoothTransInt]
    exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le
      (by
        rw [show ((m : ℕ) : WithTop ℕ∞) = (((m : ℕ) : ℕ∞) : WithTop ℕ∞) from by push_cast; rfl]
        exact WithTop.coe_le_coe.mpr le_top)

lemma smoothTransInt_eq_zero_of_le_zero {u : ℝ} (hu : u ≤ 0) : smoothTransInt u = 0 := by
  unfold smoothTransInt
  have hcongr : Set.EqOn Real.smoothTransition (fun _ => (0 : ℝ)) (Set.uIcc 0 u) := by
    intro v hv
    rw [Set.uIcc_of_ge hu] at hv
    exact Real.smoothTransition.zero_of_nonpos hv.2
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

lemma smoothTransInt_eq_sub_const_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    smoothTransInt u = u - (1 - smoothTransInt 1) := by
  unfold smoothTransInt
  have hcont : Continuous Real.smoothTransition := (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 1)
    (hcont.intervalIntegrable 1 u)]
  have hcongr : Set.EqOn Real.smoothTransition (fun _ => (1 : ℝ)) (Set.uIcc 1 u) := by
    intro v hv
    rw [Set.uIcc_of_le hu] at hv
    exact Real.smoothTransition.one_of_one_le hv.1
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- Closed-form antiderivative of the flat-top bump supported in `[η, L - η]` with transition width `η`. -/
def cancelBumpInt (η L t : ℝ) : ℝ :=
  η * smoothTransInt ((t - η) / η) - η * smoothTransInt ((t - (L - 2 * η)) / η)

lemma contDiff_cancelBumpInt (η : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => cancelBumpInt η p.1 p.2) := by
  unfold cancelBumpInt
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 - η) / η) :=
    (contDiff_snd.sub contDiff_const).div_const η
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 - (p.1 - 2 * η)) / η) :=
    (contDiff_snd.sub (contDiff_fst.sub contDiff_const)).div_const η
  exact (contDiff_const.mul (contDiff_smoothTransInt.comp h1)).sub
    (contDiff_const.mul (contDiff_smoothTransInt.comp h2))

lemma cancelBumpInt_eq_zero_of_le {η L t : ℝ} (hη : 0 < η) (hL : 3 * η < L) (ht : t ≤ η) :
    cancelBumpInt η L t = 0 := by
  unfold cancelBumpInt
  have h1 : (t - η) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  have h2 : (t - (L - 2 * η)) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  rw [smoothTransInt_eq_zero_of_le_zero h1, smoothTransInt_eq_zero_of_le_zero h2]
  ring

lemma cancelBumpInt_eq_len_of_ge {η L t : ℝ} (hη : 0 < η) (hL : 3 * η < L) (ht : L - η ≤ t) :
    cancelBumpInt η L t = L - 3 * η := by
  unfold cancelBumpInt
  have h1 : 1 ≤ (t - η) / η := (one_le_div hη).mpr (by linarith)
  have h2 : 1 ≤ (t - (L - 2 * η)) / η := (one_le_div hη).mpr (by linarith)
  rw [smoothTransInt_eq_sub_const_of_one_le h1, smoothTransInt_eq_sub_const_of_one_le h2]
  field_simp [hη.ne']
  ring

lemma hasDerivAt_cancelBumpInt {η : ℝ} (hη : 0 < η) (L t : ℝ) :
    HasDerivAt (cancelBumpInt η L)
      (Real.smoothTransition ((t - η) / η) - Real.smoothTransition ((t - (L - 2 * η)) / η)) t := by
  unfold cancelBumpInt
  have ha1 : HasDerivAt (fun s : ℝ => (s - η) / η) (1 / η) t :=
    ((hasDerivAt_id' t).sub_const η).div_const η
  have ha2 : HasDerivAt (fun s : ℝ => (s - (L - 2 * η)) / η) (1 / η) t :=
    ((hasDerivAt_id' t).sub_const (L - 2 * η)).div_const η
  have hd1 := ((hasDerivAt_smoothTransInt ((t - η) / η)).comp t ha1).const_mul η
  have hd2 := ((hasDerivAt_smoothTransInt ((t - (L - 2 * η)) / η)).comp t ha2).const_mul η
  have hsub := hd1.sub hd2
  have hval : η * (Real.smoothTransition ((t - η) / η) * (1 / η)) -
      η * (Real.smoothTransition ((t - (L - 2 * η)) / η) * (1 / η)) =
      Real.smoothTransition ((t - η) / η) - Real.smoothTransition ((t - (L - 2 * η)) / η) := by
    field_simp [hη.ne']
  rw [hval] at hsub
  exact hsub

/-- Closed-form flow-time height interpolation from `a` to `b` over transit duration `L > 3η`. -/
def cancelHeightInterp (a b η L t : ℝ) : ℝ :=
  a + t + ((b - a) - L) * (cancelBumpInt η L t / (L - 3 * η))

lemma contDiffOn_cancelHeightInterp (a b η : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => cancelHeightInterp a b η p.1 p.2)
      {p : ℝ × ℝ | 3 * η < p.1} := by
  unfold cancelHeightInterp
  have hden : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.1 - 3 * η) {p : ℝ × ℝ | 3 * η < p.1} :=
    (contDiff_fst.sub contDiff_const).contDiffOn
  have hne : ∀ p ∈ {p : ℝ × ℝ | 3 * η < p.1}, p.1 - 3 * η ≠ 0 := fun p hp => by
    change 3 * η < p.1 at hp; linarith
  exact (contDiff_const.add contDiff_snd).contDiffOn.add
    (((contDiff_const.sub contDiff_fst).contDiffOn).mul
      ((contDiff_cancelBumpInt η).contDiffOn.div hden hne))

lemma cancelHeightInterp_eq_of_eq_len (a b η t : ℝ) :
    cancelHeightInterp a b η (b - a) t = a + t := by
  simp [cancelHeightInterp]

lemma cancelHeightInterp_eq_bot {a b η L t : ℝ} (hη : 0 < η) (hL : 3 * η < L) (ht : t ≤ η) :
    cancelHeightInterp a b η L t = a + t := by
  unfold cancelHeightInterp
  rw [cancelBumpInt_eq_zero_of_le hη hL ht]
  ring

lemma cancelHeightInterp_eq_top {a b η L t : ℝ} (hη : 0 < η) (hL : 3 * η < L) (ht : L - η ≤ t) :
    cancelHeightInterp a b η L t = b - (L - t) := by
  unfold cancelHeightInterp
  rw [cancelBumpInt_eq_len_of_ge hη hL ht, div_self (by linarith)]
  ring

lemma hasDerivAt_cancelHeightInterp_pos {a b η L : ℝ} (hη : 0 < η)
    (hba : 3 * η < b - a) (hL : 3 * η < L) (t : ℝ) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (cancelHeightInterp a b η L) d t := by
  let β : ℝ := Real.smoothTransition ((t - η) / η) - Real.smoothTransition ((t - (L - 2 * η)) / η)
  have hβ_nn : 0 ≤ β := by
    dsimp only [β]
    have hle : (t - (L - 2 * η)) / η ≤ (t - η) / η := div_le_div_of_nonneg_right (by linarith) hη.le
    linarith [Real.smoothTransition.monotone hle]
  have hβ_le1 : β ≤ 1 := by
    dsimp only [β]
    linarith [Real.smoothTransition.le_one ((t - η) / η),
      Real.smoothTransition.nonneg ((t - (L - 2 * η)) / η)]
  let d : ℝ := 1 + ((b - a) - L) * (β / (L - 3 * η))
  have hd_pos : 0 < d := by
    dsimp only [d]
    have hden_pos : 0 < L - 3 * η := by linarith
    by_cases hcmp : L ≤ b - a
    · have hterm : 0 ≤ ((b - a) - L) * (β / (L - 3 * η)) :=
        mul_nonneg (by linarith) (div_nonneg hβ_nn hden_pos.le)
      linarith
    · push Not at hcmp
      have hdiv_le : β / (L - 3 * η) ≤ 1 / (L - 3 * η) :=
        div_le_div_of_nonneg_right hβ_le1 hden_pos.le
      have hprod : ((b - a) - L) * (1 / (L - 3 * η)) ≤ ((b - a) - L) * (β / (L - 3 * η)) :=
        mul_le_mul_of_nonpos_left hdiv_le (by linarith)
      have hlb : 0 < 1 + ((b - a) - L) * (1 / (L - 3 * η)) := by
        rw [show 1 + ((b - a) - L) * (1 / (L - 3 * η)) = ((b - a) - 3 * η) / (L - 3 * η) by
          field_simp [hden_pos.ne']; ring]
        exact div_pos (by linarith) hden_pos
      linarith
  refine ⟨d, hd_pos, ?_⟩
  unfold cancelHeightInterp
  have h1 : HasDerivAt (fun s : ℝ => a + s) 1 t := (hasDerivAt_id' t).const_add a
  have h2 := ((hasDerivAt_cancelBumpInt hη L t).div_const (L - 3 * η)).const_mul ((b - a) - L)
  exact h1.add h2

end Part1HeightInterp

/-! ## Part 2 — Local Zero-Free Cobordism Height Reconstruction (`exists_zeroFree_height_of_transiting_vf_5d`) -/

section Part2CobordismHeightReconstruction

/-- Local Implicit Function Theorem for transverse crossing time along a smooth 5D flow:
if `F (Φ t₀ x₀) = c` and `X.lieDeriv F (Φ t₀ x₀) > 0`, then near `x₀` there is a unique `C^∞`
crossing time `τ(x)` near `t₀` solving `F (Φ (τ x) x) = c`. -/
theorem exists_smooth_crossing_time_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    {Φ : ℝ → M → M}
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦ_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun s => g (Φ s x)) (X.lieDeriv g (Φ t x)) t)
    {x₀ : M} {t₀ c : ℝ}
    (hval : F (Φ t₀ x₀) = c)
    (hpos : 0 < X.lieDeriv F (Φ t₀ x₀)) :
    ∃ (V : Set M) (δ_t : ℝ) (τ : M → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ 0 < δ_t ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ τ V ∧
      τ x₀ = t₀ ∧
      (∀ x ∈ V, |τ x - t₀| < δ_t ∧ F (Φ (τ x) x) = c) ∧
      (∀ x ∈ V, ∀ t : ℝ, |t - t₀| < δ_t → F (Φ t x) = c → t = τ x) := by
  classical
  let e := chartAt Euc5 x₀
  have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀_src : x₀ ∈ e.source := mem_chart_source Euc5 x₀
  let y₀ : Euc5 := e x₀
  have hy₀_tgt : y₀ ∈ e.target := e.map_source hx₀_src
  -- Work in `Euc5 × ℝ`: define `G(y, t) := (y, F (Φ t (e.symm y)))` near `(y₀, t₀)`!
  let G : Euc5 × ℝ → Euc5 × ℝ := fun p => (p.1, F (Φ p.2 (e.symm p.1)))
  let h_euc : Euc5 × ℝ → ℝ := fun p => F (Φ p.2 (e.symm p.1))
  let W_G : Set (Euc5 × ℝ) := (e.target ×ˢ Set.univ) ∩ {p | 0 < X.lieDeriv F (Φ p.2 (e.symm p.1))}
  have hWG_cont : ContinuousOn (fun p : Euc5 × ℝ => X.lieDeriv F (Φ p.2 (e.symm p.1))) (e.target ×ˢ Set.univ) :=
    (X.contMDiff_lieDeriv hF).continuous.comp_continuousOn
      (hΦ_sm.continuous.comp_continuousOn
        (continuousOn_snd.prodMk (e.continuousOn_symm.comp continuousOn_fst fun _ hp => (by exact hp.1))))
  have hWG_open : IsOpen W_G := hWG_cont.isOpen_inter_preimage (e.open_target.prod isOpen_univ) isOpen_Ioi
  have hp₀_WG : (y₀, t₀) ∈ W_G := ⟨⟨hy₀_tgt, Set.mem_univ t₀⟩, by simpa [y₀, e.left_inv hx₀_src] using hpos⟩
  have hG_at : ∀ p ∈ W_G, ContDiffAt ℝ ∞ G p ∧
      ∃ L : (Euc5 × ℝ) ≃L[ℝ] (Euc5 × ℝ), HasFDerivAt G L.toContinuousLinearMap p := by
    rintro ⟨y, t⟩ hp
    have hy_tgt : y ∈ e.target := hp.1.1
    have hpos_p : 0 < X.lieDeriv F (Φ t (e.symm y)) := hp.2
    have hheuc_p : ContDiffAt ℝ ∞ h_euc (y, t) := by
      have hes : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e.symm y :=
        (contMDiffOn_symm_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_target.mem_nhds hy_tgt)
      have hfst : ContMDiffAt (𝓘(ℝ, Euc5 × ℝ)) (𝓘(ℝ, Euc5)) ∞ Prod.fst (y, t) := contDiffAt_fst.contMDiffAt
      have hsnd : ContMDiffAt (𝓘(ℝ, Euc5 × ℝ)) 𝓘(ℝ, ℝ) ∞ Prod.snd (y, t) := contDiffAt_snd.contMDiffAt
      have h1 : ContMDiffAt (𝓘(ℝ, Euc5 × ℝ)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) ∞
          (fun q : Euc5 × ℝ => (q.2, e.symm q.1)) (y, t) := hsnd.prodMk (hes.comp (y, t) hfst)
      exact contMDiffAt_iff_contDiffAt.mp
        ((hF (Φ t (e.symm y))).comp (y, t) ((hΦ_sm (t, e.symm y)).comp (y, t) h1))
    have hG_p : ContDiffAt ℝ ∞ G (y, t) := contDiffAt_fst.prodMk hheuc_p
    let dh := fderiv ℝ h_euc (y, t)
    have hdh_01 : dh (0, 1) = X.lieDeriv F (Φ t (e.symm y)) := by
      have hhd : HasDerivAt (fun s : ℝ => h_euc (y, s)) (X.lieDeriv F (Φ t (e.symm y))) t :=
        hΦ_deriv F hF t (e.symm y)
      have hcomp := (hheuc_p.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t))
      exact hcomp.unique hhd
    let dG_lin : Euc5 × ℝ →L[ℝ] Euc5 × ℝ := (ContinuousLinearMap.fst ℝ Euc5 ℝ).prod dh
    have hG_fd : HasFDerivAt G dG_lin (y, t) :=
      hasFDerivAt_fst.prodMk (hheuc_p.differentiableAt (by simp)).hasFDerivAt
    let a_p : ℝ := X.lieDeriv F (Φ t (e.symm y))
    have hap_ne : a_p ≠ 0 := hpos_p.ne'
    let dG_inv : Euc5 × ℝ →L[ℝ] Euc5 × ℝ :=
      (ContinuousLinearMap.fst ℝ Euc5 ℝ).prod
        (a_p⁻¹ • (ContinuousLinearMap.snd ℝ Euc5 ℝ -
          dh.comp ((ContinuousLinearMap.fst ℝ Euc5 ℝ).prod 0)))
    let dG_eq : (Euc5 × ℝ) ≃L[ℝ] (Euc5 × ℝ) :=
      { toLinearMap := dG_lin.toLinearMap
        invFun := dG_inv
        left_inv := fun ⟨u, r⟩ => by
          apply Prod.ext
          · rfl
          · change a_p⁻¹ * (dh (u, r) - dh (u, 0)) = r
            have hsplit : (u, r) = (u, 0) + r • (0, 1) := by ext <;> simp
            rw [hsplit, map_add, map_smul, smul_eq_mul, hdh_01]
            change a_p⁻¹ * (dh (u, 0) + r * a_p - dh (u, 0)) = r
            field_simp [hap_ne]; ring
        right_inv := fun ⟨u, r⟩ => by
          apply Prod.ext
          · rfl
          · change dh (u, a_p⁻¹ * (r - dh (u, 0))) = r
            have hsplit : (u, a_p⁻¹ * (r - dh (u, 0))) = (u, 0) + (a_p⁻¹ * (r - dh (u, 0))) • (0, 1) := by
              ext <;> simp
            rw [hsplit, map_add, map_smul, smul_eq_mul, hdh_01]
            change dh (u, 0) + a_p⁻¹ * (r - dh (u, 0)) * a_p = r
            field_simp [hap_ne]; ring
        continuous_toFun := dG_lin.continuous
        continuous_invFun := dG_inv.continuous }
    exact ⟨hG_p, dG_eq, hG_fd⟩
  obtain ⟨hG_sm, dG_equiv, hG_fderiv⟩ := hG_at (y₀, t₀) hp₀_WG
  have hG_strict : HasStrictFDerivAt G dG_equiv.toContinuousLinearMap (y₀, t₀) :=
    hG_sm.hasStrictFDerivAt' hG_fderiv (by simp)
  let φ := hG_strict.toOpenPartialHomeomorph G
  have hφ_src : (y₀, t₀) ∈ φ.source := hG_strict.mem_toOpenPartialHomeomorph_source
  have hφ_val : φ (y₀, t₀) = (y₀, c) := by
    change G (y₀, t₀) = (y₀, c)
    simp [G, y₀, e.left_inv hx₀_src, hval]
  have hφ_tgt : (y₀, c) ∈ φ.target := hφ_val ▸ φ.map_source hφ_src
  let W_tgt : Set (Euc5 × ℝ) := φ.target ∩ φ.symm ⁻¹' W_G
  have hWtgt_open : IsOpen W_tgt := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hWG_open
  have hφs_at0 : φ.symm (y₀, c) = (y₀, t₀) := by rw [← hφ_val]; exact φ.left_inv hφ_src
  have hpt_Wtgt : (y₀, c) ∈ W_tgt := ⟨hφ_tgt, by change φ.symm (y₀, c) ∈ W_G; rwa [hφs_at0]⟩
  have hφs_sm_on : ∀ z ∈ W_tgt, ContDiffAt ℝ ∞ φ.symm z := by
    intro z hz
    obtain ⟨hGp_sm, L_p, hL_p⟩ := hG_at (φ.symm z) hz.2
    have hstrict_p : HasStrictFDerivAt G L_p.toContinuousLinearMap (φ.symm z) :=
      hGp_sm.hasStrictFDerivAt' hL_p (by simp)
    have hloc_sm : ContDiffAt ℝ ∞ (hGp_sm.localInverse hL_p (by simp)) (G (φ.symm z)) :=
      hGp_sm.to_localInverse hL_p (by simp)
    have hGz : G (φ.symm z) = z := φ.right_inv hz.1
    rw [hGz] at hloc_sm
    have hev_left : ∀ᶠ w in 𝓝 (φ.symm z), hGp_sm.localInverse hL_p (by simp) (G w) = w :=
      hstrict_p.eventually_left_inverse
    have hcont_symm : ContinuousAt φ.symm z := φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hz.1)
    have hev_eq : φ.symm =ᶠ[𝓝 z] hGp_sm.localInverse hL_p (by simp) := by
      filter_upwards [hcont_symm.eventually hev_left, φ.open_target.mem_nhds hz.1] with z' hz'1 hz'2
      have hGz' : G (φ.symm z') = z' := φ.right_inv hz'2
      rw [hGz'] at hz'1
      exact hz'1.symm
    exact hloc_sm.congr_of_eventuallyEq hev_eq
  -- Extract open rectangle `ball y₀ r_y × Ioo (t₀ - δ_t) (t₀ + δ_t) ⊆ φ.source` and `ball y₀ r_y ⊆ e.target`!
  obtain ⟨ε₁, hε₁_pos, hball_src⟩ := Metric.isOpen_iff.mp φ.open_source (y₀, t₀) hφ_src
  obtain ⟨ε₂, hε₂_pos, hball_etgt⟩ := Metric.isOpen_iff.mp e.open_target y₀ hy₀_tgt
  have hφs_cont : ContinuousAt (fun y : Euc5 => φ.symm (y, c)) y₀ :=
    ContinuousAt.comp (g := φ.symm) (f := fun y : Euc5 => (y, c))
      (hφs_sm_on (y₀, c) hpt_Wtgt).continuousAt (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨ε₃, hε₃_pos, hball_tgt⟩ := Metric.isOpen_iff.mp hWtgt_open (y₀, c) hpt_Wtgt
  let δ_t : ℝ := ε₁
  have hδt_pos : 0 < δ_t := hε₁_pos
  obtain ⟨r_b, hr_b_pos, hrb_back⟩ := Metric.continuousAt_iff.mp hφs_cont δ_t hδt_pos
  let r_y : ℝ := min (min ε₁ ε₂) (min ε₃ r_b)
  have hry_pos : 0 < r_y := lt_min (lt_min hε₁_pos hε₂_pos) (lt_min hε₃_pos hr_b_pos)
  let V : Set M := e.symm '' Metric.ball y₀ r_y
  have hball_ry_etgt : Metric.ball y₀ r_y ⊆ e.target :=
    (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _))).trans hball_etgt
  have hV_eq : V = e.source ∩ e ⁻¹' Metric.ball y₀ r_y := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      have hyt := hball_ry_etgt hy
      exact ⟨e.map_target hyt, by simpa [e.right_inv hyt] using hy⟩
    · rintro ⟨hxs, hy⟩
      exact ⟨e x, hy, e.left_inv hxs⟩
  have hV_open : IsOpen V := by
    rw [hV_eq]; exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hx₀_V : x₀ ∈ V := ⟨y₀, Metric.mem_ball_self hry_pos, e.left_inv hx₀_src⟩
  let τ : M → ℝ := fun x => (φ.symm (e x, c)).2
  have hτ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ τ V := by
    intro x hx
    rw [hV_eq] at hx
    have hex_ball : e x ∈ Metric.ball y₀ r_y := hx.2
    have hpt_ball : (e x, c) ∈ Metric.ball (y₀, c) ε₃ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hex_ball) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hsm_at : ContDiffAt ℝ ∞ (fun y : Euc5 => (φ.symm (y, c)).2) (e x) :=
      contDiffAt_snd.comp (e x) ((hφs_sm_on (e x, c) (hball_tgt hpt_ball)).comp (e x) (contDiffAt_id.prodMk contDiffAt_const))
    have he_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e x :=
      (contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds hx.1)
    exact (hsm_at.contMDiffAt.comp x he_at).contMDiffWithinAt
  refine ⟨V, δ_t, τ, hV_open, hx₀_V, hδt_pos, hτ_sm, by simp [τ, y₀, hφs_at0], ?_, ?_⟩
  · intro x hx
    rw [hV_eq] at hx
    have hdist_y : dist (e x) y₀ < r_y := Metric.mem_ball.mp hx.2
    have hpt_ball : (e x, c) ∈ Metric.ball (y₀, c) ε₃ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le hdist_y (le_trans (min_le_right _ _) (min_le_left _ _))
    have htgt_x : (e x, c) ∈ φ.target := (hball_tgt hpt_ball).1
    have hback := hrb_back (lt_of_lt_of_le hdist_y (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [hφs_at0, Prod.dist_eq, max_lt_iff] at hback
    have hrinv := φ.right_inv htgt_x
    have hfst : (φ.symm (e x, c)).1 = e x := congrArg Prod.fst hrinv
    have hsnd : F (Φ (φ.symm (e x, c)).2 (e.symm (φ.symm (e x, c)).1)) = c := congrArg Prod.snd hrinv
    rw [hfst, e.left_inv hx.1] at hsnd
    exact ⟨by simpa [Real.dist_eq, τ] using hback.2, hsnd⟩
  · intro x hx t ht hFt
    rw [hV_eq] at hx
    have hdist_y : dist (e x) y₀ < r_y := Metric.mem_ball.mp hx.2
    have hmem_src : (e x, t) ∈ φ.source := hball_src (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le hdist_y (le_trans (min_le_left _ _) (min_le_left _ _)),
        by simpa [Real.dist_eq, δ_t] using ht⟩)
    have hG_eq : φ (e x, t) = (e x, c) := by
      change (e x, F (Φ t (e.symm (e x)))) = (e x, c)
      rw [e.left_inv hx.1, hFt]
    have hleft := φ.left_inv hmem_src
    rw [hG_eq] at hleft
    exact (congrArg Prod.snd hleft).symm

/-- **Zero-Free Cobordism Height Reconstruction (`exists_zeroFree_height_of_transiting_vf_5d`)**:
Given a compact modification region `K_mod ⊆ {a + 2η < F < b - 2η}`, an open slab region `W_reg`,
and a smooth vector field `X_1` with global `C^∞` flow `Φ` such that `X_1.lieDeriv F = 1` on
`W_reg \ K_mod` and every point of `K_mod` transits inside `W_reg ∩ {a ≤ F ≤ b}` from `{F = a}`
to `{F = b}` in finite time, constructs a globally `C^∞` function `F_new : M → ℝ` and a compact
subset `K_sat ⊆ W_reg ∩ {a + η/2 ≤ F ≤ b - η/2}` such that:
1. `F_new x = F x` for every `x ∉ K_sat`,
2. `F_new` agrees with `F` on a neighborhood of every point outside `K_sat`,
3. At every point `x` in the flow saturation of `K_mod` (and every point of `W_reg ∩ {a ≤ F ≤ b}`
   whose `Φ`-orbit transits inside `W_reg ∩ {a ≤ F ≤ b}`), `0 < X_1.lieDeriv F_new x`! -/
theorem exists_zeroFree_height_of_transiting_vf_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {a b η : ℝ} (hη : 0 < η) (hba : 4 * η < b - a)
    {W_reg K_mod : Set M} (hW_open : IsOpen W_reg) (hKmod_cpt : IsCompact K_mod)
    (_hKmod_W : K_mod ⊆ W_reg)
    (hKmod_ht : ∀ x ∈ K_mod, a + 2 * η < F x ∧ F x < b - 2 * η)
    {X_1 : SmoothVectorField 5 M}
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦ_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun s => g (Φ s x)) (X_1.lieDeriv g (Φ t x)) t)
    (hX1_norm : ∀ x ∈ W_reg, x ∉ K_mod → X_1.lieDeriv F x = 1)
    (hKmod_transit : ∀ x ∈ K_mod, ∃ t_a t_b : ℝ, t_a < 0 ∧ 0 < t_b ∧
      F (Φ t_a x) = a ∧ F (Φ t_b x) = b ∧
      ∀ s ∈ Set.Icc t_a t_b, Φ s x ∈ W_reg ∧ a ≤ F (Φ s x) ∧ F (Φ s x) ≤ b) :
    ∃ (F_new : M → ℝ) (K_sat : Set M),
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      IsCompact K_sat ∧
      K_sat ⊆ W_reg ∧
      K_sat ⊆ {x : M | a + η / 2 ≤ F x ∧ F x ≤ b - η / 2} ∧
      (∀ x ∉ K_sat, F_new x = F x) ∧
      (∀ x, (∃ t_a t_b : ℝ, t_a ≤ 0 ∧ 0 ≤ t_b ∧ F (Φ t_a x) = a ∧ F (Φ t_b x) = b ∧
        ∀ s ∈ Set.Icc t_a t_b, Φ s x ∈ W_reg ∧ a ≤ F (Φ s x) ∧ F (Φ s x) ≤ b) →
        0 < X_1.lieDeriv F_new x ∧ a ≤ F_new x ∧ F_new x ≤ b) := by
  classical
  have hΦ_cont : Continuous (Function.uncurry Φ) := hΦ_sm.continuous
  -- Helper: if a trajectory stays in `W_reg ∩ {a ≤ F ≤ b}` from `t_a` to `t_b` with `F(Φ t_a x) = a`, `F(Φ t_b x) = b`,
  -- then its initial `2η` segment is linear `a + (s - t_a)` and its final `2η` segment is linear `b - (t_b - s)`,
  -- and it stays strictly inside `(a + 2η, b - 2η)` in between!
  have hseg_lin : ∀ (x : M) (t_a t_b : ℝ), t_a ≤ t_b →
      F (Φ t_a x) = a → F (Φ t_b x) = b →
      (∀ s ∈ Set.Icc t_a t_b, Φ s x ∈ W_reg ∧ a ≤ F (Φ s x) ∧ F (Φ s x) ≤ b) →
      (t_a + 4 * η < t_b) ∧
      (∀ s ∈ Set.Icc t_a (t_a + 2 * η), F (Φ s x) = a + (s - t_a)) ∧
      (∀ s ∈ Set.Icc (t_b - 2 * η) t_b, F (Φ s x) = b - (t_b - s)) ∧
      (∀ s ∈ Set.Ioo (t_a + 2 * η) (t_b - 2 * η), a + 2 * η < F (Φ s x) ∧ F (Φ s x) < b - 2 * η) := by
    intro x t_a t_b htab hFa hFb hstay
    have hF_deriv : ∀ s, HasDerivAt (fun u => F (Φ u x)) (X_1.lieDeriv F (Φ s x)) s :=
      fun s => hΦ_deriv F hF s x
    have hF_cont : Continuous (fun u => F (Φ u x)) :=
      hF.continuous.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const))
    -- Backward-from-bottom rigidity: if `s₀ ∈ [t_a, t_b]` has `F (Φ s₀ x) ≤ a + 2η`, then
    -- on `[max t_a (s₀ - (F(Φ s₀ x) - a)), s₀]`, `F(Φ u x)` decreases linearly at rate 1!
    -- Even simpler: prove `∀ s ∈ [t_a, t_b], s - t_a ≤ 2η → F(Φ s x) = a + (s - t_a)` first!
    have hinit : ∀ s ∈ Set.Icc t_a t_b, s ≤ t_a + 2 * η → F (Φ s x) = a + (s - t_a) := by
      intro s hs hle
      by_contra hne
      let S_bad : Set ℝ := {u ∈ Set.Icc t_a s | F (Φ u x) ≠ a + (u - t_a)}
      have hS_ne : S_bad.Nonempty := ⟨s, ⟨hs.1, le_rfl⟩, hne⟩
      have hS_bdd : BddBelow S_bad := ⟨t_a, fun u hu => hu.1.1⟩
      let u₀ : ℝ := sInf S_bad
      have hu₀_ge : t_a ≤ u₀ := le_csInf hS_ne fun u hu => hu.1.1
      have hu₀_le : u₀ ≤ s := csInf_le hS_bdd ⟨⟨hs.1, le_rfl⟩, hne⟩
      have hagree_lt : ∀ u ∈ Set.Ico t_a u₀, F (Φ u x) = a + (u - t_a) := fun u hu => by
        by_contra hneq
        have : u₀ ≤ u := csInf_le hS_bdd ⟨⟨hu.1, le_trans hu.2.le hu₀_le⟩, hneq⟩
        linarith [hu.2]
      have hu₀_eq : F (Φ u₀ x) = a + (u₀ - t_a) := by
        by_cases heq : u₀ = t_a
        · rw [heq, hFa]; ring
        · have hlt : t_a < u₀ := lt_of_le_of_ne hu₀_ge (Ne.symm heq)
          have hseq : ∀ n : ℕ, F (Φ (u₀ - (u₀ - t_a) / ((n : ℝ) + 2)) x) =
              a + ((u₀ - (u₀ - t_a) / ((n : ℝ) + 2)) - t_a) := fun n => by
            apply hagree_lt
            have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hlt1 : (u₀ - t_a) / ((n : ℝ) + 2) < u₀ - t_a := by
              rw [div_lt_iff₀ hpos]; nlinarith
            exact ⟨by linarith, by linarith [div_pos (sub_pos.mpr hlt) hpos]⟩
          have htend : Tendsto (fun n : ℕ => u₀ - (u₀ - t_a) / ((n : ℝ) + 2)) atTop (𝓝 u₀) := by
            have h0 : Tendsto (fun n : ℕ => (u₀ - t_a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.sub h0
          have hl1 := hF_cont.continuousAt.tendsto.comp htend
          have hl2 : Tendsto (fun n : ℕ => a + ((u₀ - (u₀ - t_a) / ((n : ℝ) + 2)) - t_a)) atTop
              (𝓝 (a + (u₀ - t_a))) := by
            exact (continuous_const.add (continuous_id.sub continuous_const)).continuousAt.tendsto.comp htend
          exact tendsto_nhds_unique (hl1.congr fun n => hseq n) hl2
      -- Now `u₀ < s` (since `F (Φ s x) ≠ a + (s - t_a)`), so `F (Φ u₀ x) < a + 2η`, hence `Φ u₀ x ∉ K_mod`!
      have hu₀_lt_s : u₀ < s := lt_of_le_of_ne hu₀_le fun h => hne (h ▸ hu₀_eq)
      have hFu₀_lt : F (Φ u₀ x) < a + 2 * η := by rw [hu₀_eq]; linarith
      have hu₀_notK : Φ u₀ x ∉ K_mod := fun hK => by linarith [(hKmod_ht _ hK).1]
      -- On an open neighborhood `(u₀ - δ, u₀ + δ)` of `u₀`, `Φ u x ∈ W_reg \ K_mod`, so `(F ∘ Φ)' = 1`!
      have hopen_u : IsOpen {u : ℝ | Φ u x ∈ W_reg ∩ K_modᶜ} :=
        (hW_open.inter hKmod_cpt.isClosed.isOpen_compl).preimage
          (hΦ_cont.comp (continuous_id.prodMk continuous_const))
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_u u₀
        ⟨(hstay u₀ ⟨hu₀_ge, le_trans hu₀_le hs.2⟩).1, hu₀_notK⟩
      have hlin_nhds : ∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), F (Φ u x) = a + (u - t_a) := fun u hu => by
        have hdiff : ∀ v ∈ Set.Ioo (u₀ - δ) (u₀ + δ),
            HasDerivAt (fun w => F (Φ w x) - (a + (w - t_a))) 0 v := fun v hv => by
          have hv_ball : v ∈ Metric.ball u₀ δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
          have hv_mem := hδ_sub hv_ball
          have h1 := hF_deriv v
          rw [hX1_norm _ hv_mem.1 hv_mem.2] at h1
          have h2 : HasDerivAt (fun w : ℝ => a + (w - t_a)) 1 v :=
            ((hasDerivAt_id' v).sub_const t_a).const_add a
          have h3 : HasDerivAt (fun w => F (Φ w x) - (a + (w - t_a))) (1 - 1) v := h1.sub h2
          rwa [sub_self] at h3
        have hu₀_in : u₀ ∈ Set.Ioo (u₀ - δ) (u₀ + δ) := ⟨by linarith, by linarith⟩
        have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (u₀ - δ) (u₀ + δ))
          (fun v hv => (hdiff v hv).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            rw [(hdiff v hv).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
              (isOpen_Ioo.uniqueDiffOn v hv)]
            ext; simp)
          hu hu₀_in
        linarith [hu₀_eq]
      have hle_inf : u₀ + min δ (s - u₀) / 2 ≤ u₀ := by
        refine le_csInf hS_ne fun u hu => ?_
        by_contra hlt; push Not at hlt
        have hu_ge : u₀ ≤ u := csInf_le hS_bdd hu
        have hu_in : u ∈ Set.Ioo (u₀ - δ) (u₀ + δ) :=
          ⟨by linarith, by linarith [min_le_left δ (s - u₀)]⟩
        exact hu.2 (hlin_nhds u hu_in)
      have hpos_m : 0 < min δ (s - u₀) / 2 := by positivity
      linarith
    have htb_gt_2η : t_a + 2 * η < t_b := by
      by_contra hle; push Not at hle
      have h1 := hinit t_b ⟨htab, le_rfl⟩ hle
      rw [hFb] at h1; linarith
    -- Symmetric proof for final `2η` segment `[t_b - 2η, t_b]`!
    have hfin : ∀ s ∈ Set.Icc t_a t_b, t_b - 2 * η ≤ s → F (Φ s x) = b - (t_b - s) := by
      intro s hs hge
      by_contra hne
      let S_bad : Set ℝ := {u ∈ Set.Icc s t_b | F (Φ u x) ≠ b - (t_b - u)}
      have hS_ne : S_bad.Nonempty := ⟨s, ⟨le_rfl, hs.2⟩, hne⟩
      have hS_bdd : BddAbove S_bad := ⟨t_b, fun u hu => hu.1.2⟩
      let u₀ : ℝ := sSup S_bad
      have hu₀_le : u₀ ≤ t_b := csSup_le hS_ne fun u hu => hu.1.2
      have hu₀_ge : s ≤ u₀ := le_csSup hS_bdd ⟨⟨le_rfl, hs.2⟩, hne⟩
      have hagree_gt : ∀ u ∈ Set.Ioc u₀ t_b, F (Φ u x) = b - (t_b - u) := fun u hu => by
        by_contra hneq
        have : u ≤ u₀ := le_csSup hS_bdd ⟨⟨le_trans hu₀_ge hu.1.le, hu.2⟩, hneq⟩
        linarith [hu.1]
      have hu₀_eq : F (Φ u₀ x) = b - (t_b - u₀) := by
        by_cases heq : u₀ = t_b
        · rw [heq, hFb]; ring
        · have hlt : u₀ < t_b := lt_of_le_of_ne hu₀_le heq
          have hseq : ∀ n : ℕ, F (Φ (u₀ + (t_b - u₀) / ((n : ℝ) + 2)) x) =
              b - (t_b - (u₀ + (t_b - u₀) / ((n : ℝ) + 2))) := fun n => by
            apply hagree_gt
            have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hlt1 : (t_b - u₀) / ((n : ℝ) + 2) < t_b - u₀ := by
              rw [div_lt_iff₀ hpos]; nlinarith
            exact ⟨by linarith [div_pos (sub_pos.mpr hlt) hpos], by linarith⟩
          have htend : Tendsto (fun n : ℕ => u₀ + (t_b - u₀) / ((n : ℝ) + 2)) atTop (𝓝 u₀) := by
            have h0 : Tendsto (fun n : ℕ => (t_b - u₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.add h0
          have hl1 := hF_cont.continuousAt.tendsto.comp htend
          have hl2 : Tendsto (fun n : ℕ => b - (t_b - (u₀ + (t_b - u₀) / ((n : ℝ) + 2)))) atTop
              (𝓝 (b - (t_b - u₀))) :=
            (continuous_const.sub (continuous_const.sub continuous_id)).continuousAt.tendsto.comp htend
          exact tendsto_nhds_unique (hl1.congr fun n => hseq n) hl2
      have hu₀_gt_s : s < u₀ := lt_of_le_of_ne hu₀_ge fun h => hne (h ▸ hu₀_eq)
      have hFu₀_gt : b - 2 * η < F (Φ u₀ x) := by rw [hu₀_eq]; linarith
      have hu₀_notK : Φ u₀ x ∉ K_mod := fun hK => by linarith [(hKmod_ht _ hK).2]
      have hopen_u : IsOpen {u : ℝ | Φ u x ∈ W_reg ∩ K_modᶜ} :=
        (hW_open.inter hKmod_cpt.isClosed.isOpen_compl).preimage
          (hΦ_cont.comp (continuous_id.prodMk continuous_const))
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_u u₀
        ⟨(hstay u₀ ⟨le_trans hs.1 hu₀_ge, hu₀_le⟩).1, hu₀_notK⟩
      have hlin_nhds : ∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), F (Φ u x) = b - (t_b - u) := fun u hu => by
        have hdiff : ∀ v ∈ Set.Ioo (u₀ - δ) (u₀ + δ),
            HasDerivAt (fun w => F (Φ w x) - (b - (t_b - w))) 0 v := fun v hv => by
          have hv_ball : v ∈ Metric.ball u₀ δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
          have hv_mem := hδ_sub hv_ball
          have h1 := hF_deriv v
          rw [hX1_norm _ hv_mem.1 hv_mem.2] at h1
          have h2 : HasDerivAt (fun w : ℝ => b - (t_b - w)) 1 v := by
            have := ((hasDerivAt_id' v).const_sub t_b).const_sub b
            simpa using this
          have h3 : HasDerivAt (fun w => F (Φ w x) - (b - (t_b - w))) (1 - 1) v := h1.sub h2
          rwa [sub_self] at h3
        have hu₀_in : u₀ ∈ Set.Ioo (u₀ - δ) (u₀ + δ) := ⟨by linarith, by linarith⟩
        have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (u₀ - δ) (u₀ + δ))
          (fun v hv => (hdiff v hv).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            rw [(hdiff v hv).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
              (isOpen_Ioo.uniqueDiffOn v hv)]
            ext; simp)
          hu hu₀_in
        linarith [hu₀_eq]
      have hge_sup : u₀ ≤ u₀ - min δ (u₀ - s) / 2 := by
        refine csSup_le hS_ne fun u hu => ?_
        by_contra hgt; push Not at hgt
        have hu_in : u ∈ Set.Ioo (u₀ - δ) (u₀ + δ) :=
          ⟨by linarith [min_le_left δ (u₀ - s)],
           by linarith [le_csSup hS_bdd hu]⟩
        exact hu.2 (hlin_nhds u hu_in)
      have hpos_m : 0 < min δ (u₀ - s) / 2 := by positivity
      linarith
    have h4η : t_a + 4 * η < t_b := by
      by_contra hle; push Not at hle
      have h1 := hinit (t_a + 2 * η) ⟨by linarith, htb_gt_2η.le⟩ le_rfl
      have h2 := hfin (t_a + 2 * η) ⟨by linarith, htb_gt_2η.le⟩ (by linarith)
      linarith
    -- Middle region `(t_a + 2η, t_b - 2η)` strictly stays in `(a + 2η, b - 2η)`:
    have hmid : ∀ s ∈ Set.Ioo (t_a + 2 * η) (t_b - 2 * η),
        a + 2 * η < F (Φ s x) ∧ F (Φ s x) < b - 2 * η := by
      intro s hs
      constructor
      · by_contra hle; push Not at hle
        -- Let `u₀ := sInf {u ∈ [t_a + 2η, s] | F(Φ u x) ≤ a + 2η}`!
        -- Actually even simpler: on `{u ∈ (t_a + 2η, s] | F(Φ u x) ≤ a + 2η}`, if `F(Φ s x) ≤ a + 2η`,
        -- check `u₁ := sSup {u ∈ [t_a + 2η, s] | F(Φ u x) ≥ a + 2η}`?
        -- No: look at the minimum of `F ∘ Φ` on `[t_a + 2η, s]`: since `F(Φ(t_a + 2η) x) = a + 2η`
        -- and `F(Φ s x) ≤ a + 2η`:
        --   If `F(Φ s x) < a + 2η`: take `u_min ∈ (t_a + 2η, s]` minimizing `F(Φ u x)`? At `s` it could decrease!
        --   Instead, take `u_max := sSup {u ∈ [t_a + 2η, s] | F(Φ u x) ≥ a + 2η}`: WAIT!
        --   On `[u_max, s]`, `F(Φ u x) ≤ a + 2η`, so `Φ u x ∉ K_mod`, hence `(F ∘ Φ)' = +1 > 0` on `(u_max, s]`!!
        --   Wait: if `u_max = s`, then `F(Φ s x) = a + 2η` AND near `s` `(F ∘ Φ)' = 1 > 0`, so just left of `s`,
        --   `F < a + 2η`! So look at `u_hi := sInf {u ∈ [t_a + 2η, s] | ∀ v ∈ [u, s], F(Φ v x) ≤ a + 2η}`!
        --   EVEN SIMPLER: at `s`, `F(Φ s x) ≤ a + 2η`, so `Φ s x ∉ K_mod`, hence `(F ∘ Φ)'(s) = 1 > 0`!
        --   Thus for some `s' ∈ (t_a + 2η, s)`, `F(Φ s' x) < a + 2η`!
        --   Now let `A := {u ∈ [t_a + 2η, s'] | F(Φ u x) ≥ a + 2η}` (`t_a + 2η ∈ A`, closed, bounded above by `s'`)!
        --   Let `u₁ := sSup A < s'`. Then `F(Φ u₁ x) = a + 2η`, and for ALL `u ∈ (u₁, s']`, `F(Φ u x) < a + 2η`,
        --   so `Φ u x ∉ K_mod`, so `(F ∘ Φ)' = 1 > 0` on `(u₁, s']`, hence `F(Φ s' x) > F(Φ u₁ x) = a + 2η`, CONTRADICTION!!
        have hs_notK : Φ s x ∉ K_mod := fun hK => by linarith [(hKmod_ht _ hK).1]
        have hs_deriv : HasDerivAt (fun u => F (Φ u x)) 1 s := by
          have := hF_deriv s
          rwa [hX1_norm _ (hstay s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1 hs_notK] at this
        -- Find `s' ∈ (t_a + 2η, s)` with `F(Φ s' x) < a + 2η`!
        have hs'_ex : ∃ s' ∈ Set.Ioo (t_a + 2 * η) s, F (Φ s' x) < a + 2 * η := by
          have hslope : Tendsto (fun u => (F (Φ u x) - F (Φ s x)) / (u - s)) (𝓝[≠] s) (𝓝 1) :=
            (hasDerivAt_iff_tendsto_slope.mp hs_deriv).congr fun u => slope_def_field (fun v => F (Φ v x)) s u
          have hev := hslope.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          obtain ⟨δ, hδ_pos, hδ⟩ := hev
          let s' : ℝ := s - min (δ / 2) ((s - (t_a + 2 * η)) / 2)
          have hm_pos : 0 < min (δ / 2) ((s - (t_a + 2 * η)) / 2) :=
            lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hs.1))
          have hs'_lt : s' < s := by dsimp [s']; linarith
          have hs'_gt : t_a + 2 * η < s' := by dsimp [s']; linarith [min_le_right (δ / 2) ((s - (t_a + 2 * η)) / 2)]
          have hpos_sl : 0 < (F (Φ s' x) - F (Φ s x)) / (s' - s) := hδ
            (by rw [Real.dist_eq, show s' - s = -min (δ / 2) ((s - (t_a + 2 * η)) / 2) by dsimp [s']; ring,
              abs_neg, abs_of_pos hm_pos]; linarith [min_le_left (δ / 2) ((s - (t_a + 2 * η)) / 2)])
            hs'_lt.ne
          have hneg_num : F (Φ s' x) - F (Φ s x) < 0 := by
            have := (div_pos_iff.mp hpos_sl).resolve_left fun h => by linarith [h.2]
            exact this.1
          exact ⟨s', ⟨hs'_gt, hs'_lt⟩, by linarith⟩
        obtain ⟨s', hs'_Ioo, hFs'_lt⟩ := hs'_ex
        let A : Set ℝ := {u ∈ Set.Icc (t_a + 2 * η) s' | a + 2 * η ≤ F (Φ u x)}
        have hA_closed : IsClosed A := isClosed_Icc.inter (isClosed_le continuous_const hF_cont)
        have hA_ne : A.Nonempty := ⟨t_a + 2 * η, ⟨le_rfl, hs'_Ioo.1.le⟩, by
          rw [hinit (t_a + 2 * η) ⟨by linarith, by linarith⟩ le_rfl]; linarith⟩
        have hA_bdd : BddAbove A := ⟨s', fun u hu => hu.1.2⟩
        let u₁ : ℝ := sSup A
        have hu₁_A : u₁ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
        have hu₁_lt : u₁ < s' := lt_of_le_of_ne hu₁_A.1.2 fun h => by
          have := hu₁_A.2; rw [h] at this; linarith
        have hF_lt_on : ∀ u ∈ Set.Ioc u₁ s', F (Φ u x) < a + 2 * η := fun u hu => by
          by_contra hge; push Not at hge
          have : u ≤ u₁ := le_csSup hA_bdd ⟨⟨le_trans hu₁_A.1.1 hu.1.le, hu.2⟩, hge⟩
          linarith [hu.1]
        have hmono : MonotoneOn (fun u => F (Φ u x)) (Set.Icc u₁ s') :=
          monotoneOn_of_deriv_nonneg (convex_Icc u₁ s') hF_cont.continuousOn
            (fun u _ => (hF_deriv u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu
              rw [(hF_deriv u).deriv, hX1_norm _ (hstay u ⟨by linarith [hu₁_A.1.1, hu.1], by linarith [hs'_Ioo.2, hs.2, hu.2]⟩).1
                (fun hK => by linarith [hF_lt_on u ⟨hu.1, hu.2.le⟩, (hKmod_ht _ hK).1])]
              norm_num)
        have := hmono ⟨le_rfl, hu₁_lt.le⟩ ⟨hu₁_lt.le, le_rfl⟩ hu₁_lt.le
        linarith [hu₁_A.2, hFs'_lt]
      · by_contra hge; push Not at hge
        have hs_notK : Φ s x ∉ K_mod := fun hK => by linarith [(hKmod_ht _ hK).2]
        have hs_deriv : HasDerivAt (fun u => F (Φ u x)) 1 s := by
          have := hF_deriv s
          rwa [hX1_norm _ (hstay s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1 hs_notK] at this
        have hs'_ex : ∃ s' ∈ Set.Ioo s (t_b - 2 * η), b - 2 * η < F (Φ s' x) := by
          have hslope : Tendsto (fun u => (F (Φ u x) - F (Φ s x)) / (u - s)) (𝓝[≠] s) (𝓝 1) :=
            (hasDerivAt_iff_tendsto_slope.mp hs_deriv).congr fun u => slope_def_field (fun v => F (Φ v x)) s u
          have hev := hslope.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          obtain ⟨δ, hδ_pos, hδ⟩ := hev
          let s' : ℝ := s + min (δ / 2) ((t_b - 2 * η - s) / 2)
          have hm_pos : 0 < min (δ / 2) ((t_b - 2 * η - s) / 2) :=
            lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hs.2))
          have hs'_gt : s < s' := by dsimp [s']; linarith
          have hs'_lt : s' < t_b - 2 * η := by dsimp [s']; linarith [min_le_right (δ / 2) ((t_b - 2 * η - s) / 2)]
          have hpos_sl : 0 < (F (Φ s' x) - F (Φ s x)) / (s' - s) := hδ
            (by rw [Real.dist_eq, show s' - s = min (δ / 2) ((t_b - 2 * η - s) / 2) by dsimp [s']; ring,
              abs_of_pos hm_pos]; linarith [min_le_left (δ / 2) ((t_b - 2 * η - s) / 2)])
            hs'_gt.ne'
          have hpos_num : 0 < F (Φ s' x) - F (Φ s x) := (div_pos_iff_of_pos_right (sub_pos.mpr hs'_gt)).mp hpos_sl
          exact ⟨s', ⟨hs'_gt, hs'_lt⟩, by linarith⟩
        obtain ⟨s', hs'_Ioo, hFs'_gt⟩ := hs'_ex
        let B : Set ℝ := {u ∈ Set.Icc s' (t_b - 2 * η) | F (Φ u x) ≤ b - 2 * η}
        have hB_closed : IsClosed B := isClosed_Icc.inter (isClosed_le hF_cont continuous_const)
        have hB_ne : B.Nonempty := ⟨t_b - 2 * η, ⟨hs'_Ioo.2.le, le_rfl⟩, by
          rw [hfin (t_b - 2 * η) ⟨by linarith, by linarith⟩ le_rfl]; linarith⟩
        have hB_bdd : BddBelow B := ⟨s', fun u hu => hu.1.1⟩
        let u₁ : ℝ := sInf B
        have hu₁_B : u₁ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
        have hu₁_gt : s' < u₁ := lt_of_le_of_ne hu₁_B.1.1 fun h => by
          have := hu₁_B.2; rw [← h] at this; linarith
        have hF_gt_on : ∀ u ∈ Set.Ico s' u₁, b - 2 * η < F (Φ u x) := fun u hu => by
          by_contra hle'; push Not at hle'
          have : u₁ ≤ u := csInf_le hB_bdd ⟨⟨hu.1, le_trans hu.2.le hu₁_B.1.2⟩, hle'⟩
          linarith [hu.2]
        have hmono : MonotoneOn (fun u => F (Φ u x)) (Set.Icc s' u₁) :=
          monotoneOn_of_deriv_nonneg (convex_Icc s' u₁) hF_cont.continuousOn
            (fun u _ => (hF_deriv u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu
              rw [(hF_deriv u).deriv, hX1_norm _ (hstay u ⟨by linarith [hs.1, hs'_Ioo.1, hu.1], by linarith [hu₁_B.1.2, hu.2]⟩).1
                (fun hK => by linarith [hF_gt_on u ⟨hu.1.le, hu.2⟩, (hKmod_ht _ hK).2])]
              norm_num)
        have := hmono ⟨le_rfl, hu₁_gt.le⟩ ⟨hu₁_gt.le, le_rfl⟩ hu₁_gt.le
        linarith [hu₁_B.2, hFs'_gt]
    exact ⟨h4η, fun s hs => hinit s ⟨hs.1, by linarith [hs.2]⟩ hs.2,
      fun s hs => hfin s ⟨by linarith [hs.1], hs.2⟩ hs.1, hmid⟩
  -- Define the transiting set `U_tr` (points in `{a ≤ F ≤ b}` that transit inside `W_reg ∩ {a ≤ F ≤ b}`):
  let IsTr (x : M) (t_a t_b : ℝ) : Prop :=
    t_a ≤ 0 ∧ 0 ≤ t_b ∧ F (Φ t_a x) = a ∧ F (Φ t_b x) = b ∧
    ∀ s ∈ Set.Icc t_a t_b, Φ s x ∈ W_reg ∧ a ≤ F (Φ s x) ∧ F (Φ s x) ≤ b
  let U_tr : Set M := {x : M | ∃ t_a t_b : ℝ, IsTr x t_a t_b}
  -- Uniqueness of `(t_a, t_b)` for every `x ∈ U_tr`!
  have htr_uniq : ∀ {x : M} {t_a t_b t_a' t_b' : ℝ}, IsTr x t_a t_b → IsTr x t_a' t_b' →
      t_a = t_a' ∧ t_b = t_b' := by
    intro x t_a t_b t_a' t_b' h1 h2
    obtain ⟨h4, hi1, hf1, hm1⟩ := hseg_lin x t_a t_b (le_trans h1.1 h1.2.1) h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2
    obtain ⟨h4', hi2, hf2, hm2⟩ := hseg_lin x t_a' t_b' (le_trans h2.1 h2.2.1) h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2
    have hgt_a : ∀ s ∈ Set.Ioc t_a t_b, a < F (Φ s x) := fun s hs => by
      by_cases h1s : s ≤ t_a + 2 * η
      · rw [hi1 s ⟨hs.1.le, h1s⟩]; linarith [hs.1]
      · by_cases h2s : t_b - 2 * η ≤ s
        · rw [hf1 s ⟨h2s, hs.2⟩]; linarith
        · linarith [(hm1 s ⟨not_le.mp h1s, not_le.mp h2s⟩).1]
    have hlt_b : ∀ s ∈ Set.Ico t_a t_b, F (Φ s x) < b := fun s hs => by
      by_cases h1s : s ≤ t_a + 2 * η
      · rw [hi1 s ⟨hs.1, h1s⟩]; linarith
      · by_cases h2s : t_b - 2 * η ≤ s
        · rw [hf1 s ⟨h2s, hs.2.le⟩]; linarith [hs.2]
        · linarith [(hm1 s ⟨not_le.mp h1s, not_le.mp h2s⟩).2]
    have hgt_a' : ∀ s ∈ Set.Ioc t_a' t_b', a < F (Φ s x) := fun s hs => by
      by_cases h1s : s ≤ t_a' + 2 * η
      · rw [hi2 s ⟨hs.1.le, h1s⟩]; linarith [hs.1]
      · by_cases h2s : t_b' - 2 * η ≤ s
        · rw [hf2 s ⟨h2s, hs.2⟩]; linarith
        · linarith [(hm2 s ⟨not_le.mp h1s, not_le.mp h2s⟩).1]
    have hlt_b' : ∀ s ∈ Set.Ico t_a' t_b', F (Φ s x) < b := fun s hs => by
      by_cases h1s : s ≤ t_a' + 2 * η
      · rw [hi2 s ⟨hs.1, h1s⟩]; linarith
      · by_cases h2s : t_b' - 2 * η ≤ s
        · rw [hf2 s ⟨h2s, hs.2.le⟩]; linarith [hs.2]
        · linarith [(hm2 s ⟨not_le.mp h1s, not_le.mp h2s⟩).2]
    constructor
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hgt_a t_a' ⟨hlt, le_trans h2.1 h1.2.1⟩; linarith [h2.2.2.1]
      · have := hgt_a' t_a ⟨hgt, le_trans h1.1 h2.2.1⟩; linarith [h1.2.2.1]
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hlt_b' t_b ⟨le_trans h2.1 h1.2.1, hlt⟩; linarith [h1.2.2.2.1]
      · have := hlt_b t_b' ⟨le_trans h1.1 h2.2.1, hgt⟩; linarith [h2.2.2.2.1]
  -- Define `τ_a, τ_b : M → ℝ` on `U_tr` via `Classical.choose`!
  let τ_a : M → ℝ := fun x => if hx : x ∈ U_tr then hx.choose else 0
  let τ_b : M → ℝ := fun x => if hx : x ∈ U_tr then hx.choose_spec.choose else 0
  have hτ_spec : ∀ {x : M}, x ∈ U_tr → IsTr x (τ_a x) (τ_b x) := fun {x} hx => by
    dsimp only [τ_a, τ_b]; simp only [hx, ↓reduceDIte]; exact hx.choose_spec.choose_spec
  have hτ_eq : ∀ {x : M} {t_a t_b : ℝ}, IsTr x t_a t_b → τ_a x = t_a ∧ τ_b x = t_b :=
    fun h => htr_uniq (hτ_spec ⟨_, _, h⟩) h
  -- Flow invariance of `U_tr` and shift equivariance of `τ_a, τ_b`:
  have hτ_flow : ∀ {x : M} {s : ℝ}, x ∈ U_tr → s ∈ Set.Icc (τ_a x) (τ_b x) →
      Φ s x ∈ U_tr ∧ τ_a (Φ s x) = τ_a x - s ∧ τ_b (Φ s x) = τ_b x - s := by
    intro x s hx hs
    have hsp := hτ_spec hx
    have htr_s : IsTr (Φ s x) (τ_a x - s) (τ_b x - s) := by
      refine ⟨by linarith [hs.1], by linarith [hs.2], ?_, ?_, fun u hu => ?_⟩
      · rw [hΦ_add, sub_add_cancel]; exact hsp.2.2.1
      · rw [hΦ_add, sub_add_cancel]; exact hsp.2.2.2.1
      · rw [hΦ_add]; exact hsp.2.2.2.2 (u + s) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have heq := hτ_eq htr_s
    exact ⟨⟨_, _, htr_s⟩, heq.1, heq.2⟩
  -- Openness & `C^∞` smoothness of `(τ_a, τ_b)` on `U_open := {x ∈ U_tr | a < F x ∧ F x < b}`!
  have hU_open_sm : ∀ x₀ ∈ U_tr, a < F x₀ → F x₀ < b →
      ∃ V : Set M, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U_tr ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ τ_a V ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ τ_b V := by
    intro x₀ hx₀ hFa0 hFb0
    have hsp0 := hτ_spec hx₀
    have hta_neg : τ_a x₀ < 0 := lt_of_le_of_ne hsp0.1 fun h => by
      have := hsp0.2.2.1; rw [h, hΦ0] at this; linarith
    have htb_pos : 0 < τ_b x₀ := lt_of_le_of_ne hsp0.2.1 fun h => by
      have := hsp0.2.2.2.1; rw [← h, hΦ0] at this; linarith
    have hpos_a : 0 < X_1.lieDeriv F (Φ (τ_a x₀) x₀) := by
      rw [hX1_norm _ (hsp0.2.2.2.2 (τ_a x₀) ⟨le_rfl, le_trans hsp0.1 hsp0.2.1⟩).1
        (fun hK => by linarith [(hKmod_ht _ hK).1, hsp0.2.2.1])]
      norm_num
    have hpos_b : 0 < X_1.lieDeriv F (Φ (τ_b x₀) x₀) := by
      rw [hX1_norm _ (hsp0.2.2.2.2 (τ_b x₀) ⟨le_trans hsp0.1 hsp0.2.1, le_rfl⟩).1
        (fun hK => by linarith [(hKmod_ht _ hK).2, hsp0.2.2.2.1])]
      norm_num
    obtain ⟨Va, δ_a, fa, hVa_open, hx₀_Va, hδa_pos, hfa_sm, hfa0, hfa_eq, _⟩ :=
      exists_smooth_crossing_time_5d hF hΦ_sm hΦ_deriv hsp0.2.2.1 hpos_a
    obtain ⟨Vb, δ_b, fb, hVb_open, hx₀_Vb, hδb_pos, hfb_sm, hfb0, hfb_eq, _⟩ :=
      exists_smooth_crossing_time_5d hF hΦ_sm hΦ_deriv hsp0.2.2.2.1 hpos_b
    obtain ⟨h4, hi0, hf0, hm0⟩ := hseg_lin x₀ (τ_a x₀) (τ_b x₀) (le_trans hsp0.1 hsp0.2.1)
      hsp0.2.2.1 hsp0.2.2.2.1 hsp0.2.2.2.2
    -- Extend slightly past `τ_a x₀` and `τ_b x₀` staying in `W_reg \ K_mod`!
    have hW_tube : ∃ (ε_t : ℝ) (Vw : Set M), 0 < ε_t ∧ ε_t < min (min (η / 4) (-τ_a x₀)) (τ_b x₀) ∧
        IsOpen Vw ∧ x₀ ∈ Vw ∧
        (∀ x ∈ Vw, ∀ s ∈ Set.Icc (τ_a x₀ - ε_t) (τ_b x₀ + ε_t), Φ s x ∈ W_reg) ∧
        (∀ x ∈ Vw, ∀ s ∈ Set.Icc (τ_a x₀ - ε_t) (τ_a x₀ + η), Φ s x ∉ K_mod) ∧
        (∀ x ∈ Vw, ∀ s ∈ Set.Icc (τ_b x₀ - η) (τ_b x₀ + ε_t), Φ s x ∉ K_mod) := by
      have hopen_WK : IsOpen {s : ℝ | Φ s x₀ ∈ W_reg ∩ K_modᶜ} :=
        (hW_open.inter hKmod_cpt.isClosed.isOpen_compl).preimage
          (hΦ_cont.comp (continuous_id.prodMk continuous_const))
      have ha_WK : Φ (τ_a x₀) x₀ ∈ W_reg ∩ K_modᶜ :=
        ⟨(hsp0.2.2.2.2 _ ⟨le_rfl, le_trans hsp0.1 hsp0.2.1⟩).1,
         fun hK => by linarith [(hKmod_ht _ hK).1, hsp0.2.2.1]⟩
      have hb_WK : Φ (τ_b x₀) x₀ ∈ W_reg ∩ K_modᶜ :=
        ⟨(hsp0.2.2.2.2 _ ⟨le_trans hsp0.1 hsp0.2.1, le_rfl⟩).1,
         fun hK => by linarith [(hKmod_ht _ hK).2, hsp0.2.2.2.1]⟩
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.mp hopen_WK (τ_a x₀) ha_WK
      obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.mp hopen_WK (τ_b x₀) hb_WK
      let ε_t : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min (min (η / 8) ((-τ_a x₀) / 2)) (τ_b x₀ / 2))
      have hεt_pos : 0 < ε_t :=
        lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂))
          (lt_min (lt_min (by positivity) (by linarith)) (by linarith))
      have hεt_δ1 : ε_t ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hεt_δ2 : ε_t ≤ δ₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hεt_lt : ε_t < min (min (η / 4) (-τ_a x₀)) (τ_b x₀) := by
        have h1 : ε_t ≤ η / 8 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
        have h2 : ε_t ≤ (-τ_a x₀) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
        have h3 : ε_t ≤ τ_b x₀ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      have hIcc_W : Set.Icc (τ_a x₀ - ε_t) (τ_b x₀ + ε_t) ×ˢ {x₀} ⊆ (Function.uncurry Φ) ⁻¹' W_reg := by
        rintro ⟨s, y⟩ ⟨hs, hy⟩
        have hy' : y = x₀ := Set.mem_singleton_iff.mp hy
        change Φ s y ∈ W_reg; rw [hy']
        by_cases h1 : s < τ_a x₀
        · exact (hδ₁_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith [hs.1])).1
        · by_cases h2 : τ_b x₀ < s
          · exact (hδ₂_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [hs.2])).1
          · exact (hsp0.2.2.2.2 s ⟨not_lt.mp h1, not_lt.mp h2⟩).1
      have hIcc_bot : Set.Icc (τ_a x₀ - ε_t) (τ_a x₀ + η) ×ˢ {x₀} ⊆ (Function.uncurry Φ) ⁻¹' K_modᶜ := by
        rintro ⟨s, y⟩ ⟨hs, hy⟩
        have hs1 : τ_a x₀ - ε_t ≤ s := hs.1
        have hs2 : s ≤ τ_a x₀ + η := hs.2
        have hy' : y = x₀ := Set.mem_singleton_iff.mp hy
        change Φ s y ∈ K_modᶜ; rw [hy']
        by_cases h1 : s < τ_a x₀
        · exact (hδ₁_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)).2
        · intro hK
          have hval := hi0 s ⟨not_lt.mp h1, by linarith⟩
          linarith [(hKmod_ht _ hK).1]
      have hIcc_top : Set.Icc (τ_b x₀ - η) (τ_b x₀ + ε_t) ×ˢ {x₀} ⊆ (Function.uncurry Φ) ⁻¹' K_modᶜ := by
        rintro ⟨s, y⟩ ⟨hs, hy⟩
        have hs1 : τ_b x₀ - η ≤ s := hs.1
        have hs2 : s ≤ τ_b x₀ + ε_t := hs.2
        have hy' : y = x₀ := Set.mem_singleton_iff.mp hy
        change Φ s y ∈ K_modᶜ; rw [hy']
        by_cases h2 : τ_b x₀ < s
        · exact (hδ₂_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)).2
        · intro hK
          have hval := hf0 s ⟨by linarith, not_lt.mp h2⟩
          linarith [(hKmod_ht _ hK).2]
      obtain ⟨U1, V1, _, hV1_open, hsub_t1, hsub_w1, hprod1⟩ :=
        generalized_tube_lemma isCompact_Icc isCompact_singleton (hW_open.preimage hΦ_cont) hIcc_W
      obtain ⟨U2, V2, _, hV2_open, hsub_t2, hsub_w2, hprod2⟩ :=
        generalized_tube_lemma isCompact_Icc isCompact_singleton
          (hKmod_cpt.isClosed.isOpen_compl.preimage hΦ_cont) hIcc_bot
      obtain ⟨U3, V3, _, hV3_open, hsub_t3, hsub_w3, hprod3⟩ :=
        generalized_tube_lemma isCompact_Icc isCompact_singleton
          (hKmod_cpt.isClosed.isOpen_compl.preimage hΦ_cont) hIcc_top
      exact ⟨ε_t, V1 ∩ (V2 ∩ V3), hεt_pos, hεt_lt, hV1_open.inter (hV2_open.inter hV3_open),
        ⟨hsub_w1 rfl, hsub_w2 rfl, hsub_w3 rfl⟩,
        fun x hx s hs => hprod1 (show (s, x) ∈ U1 ×ˢ V1 from ⟨hsub_t1 hs, hx.1⟩),
        fun x hx s hs => hprod2 (show (s, x) ∈ U2 ×ˢ V2 from ⟨hsub_t2 hs, hx.2.1⟩),
        fun x hx s hs => hprod3 (show (s, x) ∈ U3 ×ˢ V3 from ⟨hsub_t3 hs, hx.2.2⟩)⟩
    obtain ⟨ε_t, Vw, hεt_pos, hεt_lt, hVw_open, hx₀_Vw, hVw_W, hVw_bot, hVw_top⟩ := hW_tube
    -- Tube lemma on `[τ_a x₀ + η/2, τ_b x₀ - η/2]` keeping `F (Φ s x) ∈ (a, b)`:
    have hmid_tube : ∃ Vm : Set M, IsOpen Vm ∧ x₀ ∈ Vm ∧
        ∀ x ∈ Vm, ∀ s ∈ Set.Icc (τ_a x₀ + η / 2) (τ_b x₀ - η / 2), a < F (Φ s x) ∧ F (Φ s x) < b := by
      have hopen_m : IsOpen ((Function.uncurry Φ) ⁻¹' {z | a < F z ∧ F z < b}) :=
        ((isOpen_lt continuous_const hF.continuous).inter (isOpen_lt hF.continuous continuous_const)).preimage hΦ_cont
      have hIcc_m : Set.Icc (τ_a x₀ + η / 2) (τ_b x₀ - η / 2) ×ˢ {x₀} ⊆
          (Function.uncurry Φ) ⁻¹' {z | a < F z ∧ F z < b} := by
        rintro ⟨s, y⟩ ⟨hs, hy⟩
        have hy' : y = x₀ := Set.mem_singleton_iff.mp hy
        change a < F (Φ s y) ∧ F (Φ s y) < b; rw [hy']
        by_cases h1 : s ≤ τ_a x₀ + 2 * η
        · rw [hi0 s ⟨by linarith [hs.1], h1⟩]; exact ⟨by linarith [hs.1], by linarith⟩
        · by_cases h2 : τ_b x₀ - 2 * η ≤ s
          · rw [hf0 s ⟨h2, by linarith [hs.2]⟩]; exact ⟨by linarith, by linarith [hs.2]⟩
          · have hm := hm0 s ⟨not_le.mp h1, not_le.mp h2⟩; exact ⟨by linarith, by linarith⟩
      obtain ⟨U_t, Vm, _, hVm_open, hsub_t, hsub_w, hprod_sub⟩ :=
        generalized_tube_lemma isCompact_Icc isCompact_singleton hopen_m hIcc_m
      exact ⟨Vm, hVm_open, hsub_w rfl, fun x hx s hs => hprod_sub (show (s, x) ∈ U_t ×ˢ Vm from ⟨hsub_t hs, hx⟩)⟩
    obtain ⟨Vm, hVm_open, hx₀_Vm, hVm_mid⟩ := hmid_tube
    let V : Set M := (Va ∩ fa ⁻¹' Metric.ball (τ_a x₀) ε_t) ∩
      (Vb ∩ fb ⁻¹' Metric.ball (τ_b x₀) ε_t) ∩ (Vw ∩ Vm)
    have hV_open : IsOpen V :=
      ((hfa_sm.continuousOn.isOpen_inter_preimage hVa_open Metric.isOpen_ball).inter
        (hfb_sm.continuousOn.isOpen_inter_preimage hVb_open Metric.isOpen_ball)).inter
        (hVw_open.inter hVm_open)
    have hx₀_V : x₀ ∈ V :=
      ⟨⟨⟨hx₀_Va, by simp [hfa0, hεt_pos]⟩, ⟨hx₀_Vb, by simp [hfb0, hεt_pos]⟩⟩, hx₀_Vw, hx₀_Vm⟩
    have hV_tr : ∀ x ∈ V, IsTr x (fa x) (fb x) := by
      intro x hx
      have hfa_dist : |fa x - τ_a x₀| < ε_t := by simpa [Metric.mem_ball, Real.dist_eq] using hx.1.1.2
      have hfb_dist : |fb x - τ_b x₀| < ε_t := by simpa [Metric.mem_ball, Real.dist_eq] using hx.1.2.2
      have hfa_lt : fa x < 0 := by have := (abs_lt.mp hfa_dist).2; linarith [lt_of_lt_of_le (lt_of_lt_of_le hεt_lt (min_le_left _ _)) (min_le_right _ _)]
      have hfb_gt : 0 < fb x := by have := (abs_lt.mp hfb_dist).1; linarith [lt_of_lt_of_le hεt_lt (min_le_right _ _)]
      have hεt_η : ε_t < η / 4 := lt_of_lt_of_le (lt_of_lt_of_le hεt_lt (min_le_left _ _)) (min_le_left _ _)
      have hfa_F : F (Φ (fa x) x) = a := (hfa_eq x hx.1.1.1).2
      have hfb_F : F (Φ (fb x) x) = b := (hfb_eq x hx.1.2.1).2
      have hlin_bot : ∀ s ∈ Set.Icc (fa x) (τ_a x₀ + η / 2), F (Φ s x) = a + (s - fa x) := fun s hs => by
        have hdiff : ∀ u ∈ Set.Icc (fa x) (τ_a x₀ + η / 2),
            HasDerivAt (fun w => F (Φ w x) - (a + (w - fa x))) 0 u := fun u hu => by
          have hu_in : u ∈ Set.Icc (τ_a x₀ - ε_t) (τ_a x₀ + η) :=
            ⟨by linarith [(abs_lt.mp hfa_dist).1, hu.1], by linarith [hu.2]⟩
          have hu_W : Φ u x ∈ W_reg := hVw_W x hx.2.1 u ⟨hu_in.1, by linarith [hu_in.2]⟩
          have hu_nK : Φ u x ∉ K_mod := hVw_bot x hx.2.1 u hu_in
          have h1 := hΦ_deriv F hF u x
          rw [hX1_norm _ hu_W hu_nK] at h1
          have h2 : HasDerivAt (fun w : ℝ => a + (w - fa x)) 1 u :=
            ((hasDerivAt_id' u).sub_const (fa x)).const_add a
          have h3 : HasDerivAt (fun w => F (Φ w x) - (a + (w - fa x))) (1 - 1) u := h1.sub h2
          rwa [sub_self] at h3
        have hfa_le : fa x ≤ τ_a x₀ + η / 2 := by linarith [(abs_lt.mp hfa_dist).2]
        have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (fa x) (τ_a x₀ + η / 2))
          (fun u hu => (hdiff u hu).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hdiff u hu).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
              (uniqueDiffOn_Icc (by linarith [(abs_lt.mp hfa_dist).2]) u hu)]
            ext; simp)
          hs ⟨le_rfl, hfa_le⟩
        linarith [hfa_F]
      have hlin_top : ∀ s ∈ Set.Icc (τ_b x₀ - η / 2) (fb x), F (Φ s x) = b - (fb x - s) := fun s hs => by
        have hdiff : ∀ u ∈ Set.Icc (τ_b x₀ - η / 2) (fb x),
            HasDerivAt (fun w => F (Φ w x) - (b - (fb x - w))) 0 u := fun u hu => by
          have hu_in : u ∈ Set.Icc (τ_b x₀ - η) (τ_b x₀ + ε_t) :=
            ⟨by linarith [hu.1], by linarith [(abs_lt.mp hfb_dist).2, hu.2]⟩
          have hu_W : Φ u x ∈ W_reg := hVw_W x hx.2.1 u ⟨by linarith [hu_in.1], hu_in.2⟩
          have hu_nK : Φ u x ∉ K_mod := hVw_top x hx.2.1 u hu_in
          have h1 := hΦ_deriv F hF u x
          rw [hX1_norm _ hu_W hu_nK] at h1
          have h2 : HasDerivAt (fun w : ℝ => b - (fb x - w)) 1 u := by
            have := ((hasDerivAt_id' u).const_sub (fb x)).const_sub b
            simpa using this
          have h3 : HasDerivAt (fun w => F (Φ w x) - (b - (fb x - w))) (1 - 1) u := h1.sub h2
          rwa [sub_self] at h3
        have hfb_ge : τ_b x₀ - η / 2 ≤ fb x := by linarith [(abs_lt.mp hfb_dist).1]
        have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (τ_b x₀ - η / 2) (fb x))
          (fun u hu => (hdiff u hu).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hdiff u hu).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
              (uniqueDiffOn_Icc (by linarith [(abs_lt.mp hfb_dist).1]) u hu)]
            ext; simp)
          hs ⟨hfb_ge, le_rfl⟩
        linarith [hfb_F]
      refine ⟨hfa_lt.le, hfb_gt.le, hfa_F, hfb_F, fun s hs => ?_⟩
      refine ⟨hVw_W x hx.2.1 s ⟨by linarith [(abs_lt.mp hfa_dist).1, hs.1], by linarith [(abs_lt.mp hfb_dist).2, hs.2]⟩, ?_⟩
      by_cases h1 : s ≤ τ_a x₀ + η / 2
      · rw [hlin_bot s ⟨hs.1, h1⟩]; exact ⟨by linarith [hs.1], by linarith [(abs_lt.mp hfa_dist).1]⟩
      · by_cases h2 : τ_b x₀ - η / 2 ≤ s
        · rw [hlin_top s ⟨h2, hs.2⟩]; exact ⟨by linarith [(abs_lt.mp hfb_dist).2], by linarith [hs.2]⟩
        · have hm := hVm_mid x hx.2.2 s ⟨le_of_not_ge h1, le_of_not_ge h2⟩
          exact ⟨hm.1.le, hm.2.le⟩
    have hV_sub : V ⊆ U_tr := fun x hx => ⟨fa x, fb x, hV_tr x hx⟩
    have hτa_eq : Set.EqOn τ_a fa V := fun x hx => (hτ_eq (hV_tr x hx)).1
    have hτb_eq : Set.EqOn τ_b fb V := fun x hx => (hτ_eq (hV_tr x hx)).2
    refine ⟨V, hV_open, hx₀_V, hV_sub,
      (hfa_sm.mono (by exact fun x hx => (by exact hx.1.1.1))).congr hτa_eq,
      (hfb_sm.mono (by exact fun x hx => (by exact hx.1.2.1))).congr hτb_eq⟩
  -- Build the compact saturation `K_sat_full` of `K_mod` and its interior slice `K_sat`!
  have hKmod_sub_tr : K_mod ⊆ U_tr := fun x hx => by
    obtain ⟨t_a, t_b, hta, htb, hFa, hFb, hst⟩ := hKmod_transit x hx
    exact ⟨t_a, t_b, hta.le, htb.le, hFa, hFb, hst⟩
  have hτ_cont_Kmod : ContinuousOn τ_a K_mod ∧ ContinuousOn τ_b K_mod := by
    constructor <;> intro x hx
    · obtain ⟨V, hVo, hxV, _, hsm, _⟩ := hU_open_sm x (hKmod_sub_tr hx)
        (by linarith [(hKmod_ht x hx).1]) (by linarith [(hKmod_ht x hx).2])
      exact (hsm.continuousOn.continuousAt (hVo.mem_nhds hxV)).continuousWithinAt
    · obtain ⟨V, hVo, hxV, _, _, hsm⟩ := hU_open_sm x (hKmod_sub_tr hx)
        (by linarith [(hKmod_ht x hx).1]) (by linarith [(hKmod_ht x hx).2])
      exact (hsm.continuousOn.continuousAt (hVo.mem_nhds hxV)).continuousWithinAt
  obtain ⟨M_bd, hM_a, hM_b⟩ : ∃ M_bd : ℝ, (∀ x ∈ K_mod, -M_bd ≤ τ_a x) ∧ (∀ x ∈ K_mod, τ_b x ≤ M_bd) := by
    by_cases hne : K_mod.Nonempty
    · obtain ⟨x_min, _, hmin⟩ := hKmod_cpt.exists_isMinOn hne hτ_cont_Kmod.1
      obtain ⟨x_max, _, hmax⟩ := hKmod_cpt.exists_isMaxOn hne hτ_cont_Kmod.2
      exact ⟨max (-τ_a x_min) (τ_b x_max) + 1,
        fun x hx => by have h1 : τ_a x_min ≤ τ_a x := hmin hx; linarith [le_max_left (-τ_a x_min) (τ_b x_max)],
        fun x hx => by have h2 : τ_b x ≤ τ_b x_max := hmax hx; linarith [le_max_right (-τ_a x_min) (τ_b x_max)]⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, fun x hx => by simp [hne] at hx, fun x hx => by simp [hne] at hx⟩
  let K_sat_full : Set M := {z : M | ∃ x ∈ K_mod, ∃ s ∈ Set.Icc (τ_a x) (τ_b x), z = Φ s x}
  have hKsat_full_cpt : IsCompact K_sat_full := by
    let P_set : Set (ℝ × M) := {p ∈ Set.Icc (-M_bd) M_bd ×ˢ K_mod | τ_a p.2 ≤ p.1 ∧ p.1 ≤ τ_b p.2}
    have hP_cpt : IsCompact P_set := by
      have hbox_cpt : IsCompact (Set.Icc (-M_bd) M_bd ×ˢ K_mod) := isCompact_Icc.prod hKmod_cpt
      let f1 : (Set.Icc (-M_bd) M_bd ×ˢ K_mod) → ℝ := fun p => τ_a p.1.2 - p.1.1
      let f2 : (Set.Icc (-M_bd) M_bd ×ˢ K_mod) → ℝ := fun p => p.1.1 - τ_b p.1.2
      have hf1_c : Continuous f1 :=
        (hτ_cont_Kmod.1.comp_continuous (continuous_snd.comp continuous_subtype_val) fun p => p.2.2).sub
          (continuous_fst.comp continuous_subtype_val)
      have hf2_c : Continuous f2 :=
        (continuous_fst.comp continuous_subtype_val).sub
          (hτ_cont_Kmod.2.comp_continuous (continuous_snd.comp continuous_subtype_val) fun p => p.2.2)
      let S_sub : Set (Set.Icc (-M_bd) M_bd ×ˢ K_mod) := {p | f1 p ≤ 0 ∧ f2 p ≤ 0}
      have hS_closed : IsClosed S_sub :=
        (isClosed_le hf1_c continuous_const).inter (isClosed_le hf2_c continuous_const)
      have : CompactSpace (Set.Icc (-M_bd) M_bd ×ˢ K_mod) := isCompact_iff_compactSpace.mp hbox_cpt
      have hS_cpt : IsCompact S_sub := hS_closed.isCompact
      have himg : (Subtype.val : (Set.Icc (-M_bd) M_bd ×ˢ K_mod) → ℝ × M) '' S_sub = P_set := by
        ext p; constructor
        · rintro ⟨⟨p, hp⟩, ⟨h1, h2⟩, rfl⟩
          exact ⟨hp, by dsimp [f1] at h1; linarith, by dsimp [f2] at h2; linarith⟩
        · rintro ⟨hp, h1, h2⟩
          exact ⟨⟨p, hp⟩, ⟨by dsimp [f1]; linarith, by dsimp [f2]; linarith⟩, rfl⟩
      rw [← himg]
      exact hS_cpt.image continuous_subtype_val
    have himg2 : Function.uncurry Φ '' P_set = K_sat_full := by
      ext z; constructor
      · rintro ⟨⟨s, x⟩, ⟨⟨_, hxK⟩, h1, h2⟩, rfl⟩
        exact ⟨x, hxK, s, ⟨h1, h2⟩, rfl⟩
      · rintro ⟨x, hxK, s, hs, rfl⟩
        exact ⟨(s, x), ⟨⟨⟨le_trans (hM_a x hxK) hs.1, le_trans hs.2 (hM_b x hxK)⟩, hxK⟩, hs.1, hs.2⟩, rfl⟩
    rw [← himg2]
    exact hP_cpt.image hΦ_cont
  let K_sat : Set M := K_sat_full ∩ {x : M | a + η / 2 ≤ F x ∧ F x ≤ b - η / 2}
  have hKsat_cpt : IsCompact K_sat :=
    hKsat_full_cpt.inter_right ((isClosed_le continuous_const hF.continuous).inter (isClosed_le hF.continuous continuous_const))
  have hKsat_W : K_sat ⊆ W_reg := by
    rintro z ⟨⟨x, hxK, s, hs, rfl⟩, _⟩
    exact ((hτ_spec (hKmod_sub_tr hxK)).2.2.2.2 s hs).1
  have hKsat_tr : K_sat ⊆ U_tr := by
    rintro z ⟨⟨x, hxK, s, hs, rfl⟩, _⟩
    exact (hτ_flow (hKmod_sub_tr hxK) hs).1
  let F_new : M → ℝ := fun x =>
    if x ∈ U_tr then cancelHeightInterp a b η (τ_b x - τ_a x) (-τ_a x) else F x
  have hFnew_out : ∀ x ∉ K_sat, F_new x = F x := by
    intro x hxK
    by_cases hxU : x ∈ U_tr
    · dsimp only [F_new]; simp only [hxU, ↓reduceIte]
      have hsp := hτ_spec hxU
      obtain ⟨h4, hinit, hfin, hmid⟩ := hseg_lin x (τ_a x) (τ_b x) (le_trans hsp.1 hsp.2.1)
        hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2
      have hL_gt : 3 * η < τ_b x - τ_a x := by linarith
      by_cases hlow : F x < a + η / 2
      · have hta_le : -τ_a x ≤ 2 * η := by
          by_contra hgt; push Not at hgt
          by_cases h : 0 < τ_b x - 2 * η
          · have := (hmid 0 ⟨by linarith, h⟩).1; rw [hΦ0] at this; linarith
          · have := hfin 0 ⟨not_lt.mp h, hsp.2.1⟩; rw [hΦ0] at this; linarith
        have hF0 := hinit 0 ⟨hsp.1, by linarith⟩
        rw [hΦ0] at hF0
        rw [cancelHeightInterp_eq_bot hη hL_gt (by linarith)]; linarith
      · by_cases hhigh : b - η / 2 < F x
        · have htb_le : τ_b x ≤ 2 * η := by
            by_contra hgt; push Not at hgt
            by_cases h : τ_a x + 2 * η < 0
            · have := (hmid 0 ⟨h, by linarith⟩).2; rw [hΦ0] at this; linarith
            · have := hinit 0 ⟨hsp.1, not_lt.mp h⟩; rw [hΦ0] at this; linarith
          have hF0 := hfin 0 ⟨by linarith, hsp.2.1⟩
          rw [hΦ0] at hF0
          rw [cancelHeightInterp_eq_top hη hL_gt (by linarith)]; linarith
        · have hx_nfull : x ∉ K_sat_full := fun hfull => hxK ⟨hfull, not_lt.mp hlow, not_lt.mp hhigh⟩
          have hmiss : ∀ s ∈ Set.Icc (τ_a x) (τ_b x), Φ s x ∉ K_mod := fun s hs hK => by
            have hfl := hτ_flow hxU hs
            have hneg_in : -s ∈ Set.Icc (τ_a (Φ s x)) (τ_b (Φ s x)) := by
              rw [hfl.2.1, hfl.2.2]; exact ⟨by linarith [hsp.1], by linarith [hsp.2.1]⟩
            exact hx_nfull ⟨Φ s x, hK, -s, hneg_in, by rw [hΦ_add, neg_add_cancel, hΦ0]⟩
          have hlin_all : ∀ s ∈ Set.Icc (τ_a x) (τ_b x), F (Φ s x) = a + (s - τ_a x) := fun s hs => by
            have hdiff : ∀ u ∈ Set.Icc (τ_a x) (τ_b x),
                HasDerivAt (fun w => F (Φ w x) - (a + (w - τ_a x))) 0 u := fun u hu => by
              have h1 := hΦ_deriv F hF u x
              rw [hX1_norm _ (hsp.2.2.2.2 u hu).1 (hmiss u hu)] at h1
              have h2 : HasDerivAt (fun w : ℝ => a + (w - τ_a x)) 1 u :=
                ((hasDerivAt_id' u).sub_const (τ_a x)).const_add a
              have h3 : HasDerivAt (fun w => F (Φ w x) - (a + (w - τ_a x))) (1 - 1) u := h1.sub h2
              rwa [sub_self] at h3
            have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (τ_a x) (τ_b x))
              (fun u hu => (hdiff u hu).differentiableAt.differentiableWithinAt)
              (fun u hu => by
                rw [(hdiff u hu).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
                  (uniqueDiffOn_Icc (by linarith) u hu)]
                ext; simp)
              hs ⟨le_rfl, le_trans hsp.1 hsp.2.1⟩
            linarith [hsp.2.2.1]
          have hFb_lin := hlin_all (τ_b x) ⟨le_trans hsp.1 hsp.2.1, le_rfl⟩
          have hF0_lin := hlin_all 0 ⟨hsp.1, hsp.2.1⟩
          rw [hsp.2.2.2.1] at hFb_lin; rw [hΦ0] at hF0_lin
          have hL_eq : τ_b x - τ_a x = b - a := by linarith
          rw [hL_eq, cancelHeightInterp_eq_of_eq_len]; linarith
    · dsimp only [F_new]; simp only [hxU, ↓reduceIte]
  have hFnew_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new := by
    intro x
    by_cases hxK : x ∈ K_sat
    · obtain ⟨V, hVo, hxV, hVsub, hτa_sm, hτb_sm⟩ :=
        hU_open_sm x (hKsat_tr hxK) (by linarith [hxK.2.1]) (by linarith [hxK.2.2])
      have hev : F_new =ᶠ[𝓝 x] fun z => cancelHeightInterp a b η (τ_b z - τ_a z) (-τ_a z) :=
        Filter.eventually_of_mem (hVo.mem_nhds hxV) fun z hz => by dsimp only [F_new]; simp only [hVsub hz, ↓reduceIte]
      have hsp := hτ_spec (hKsat_tr hxK)
      obtain ⟨h4, _, _, _⟩ := hseg_lin x (τ_a x) (τ_b x) (le_trans hsp.1 hsp.2.1)
        hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2
      have hpair_sm : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, ℝ × ℝ)) ∞ (fun z => (τ_b z - τ_a z, -τ_a z)) x :=
        ((hτb_sm.contMDiffAt (hVo.mem_nhds hxV)).sub (hτa_sm.contMDiffAt (hVo.mem_nhds hxV))).prodMk_space
          (hτa_sm.contMDiffAt (hVo.mem_nhds hxV)).neg
      have hopen_dom : IsOpen {p : ℝ × ℝ | 3 * η < p.1} := isOpen_lt continuous_const continuous_fst
      have hinterp_at : ContMDiffAt (𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × ℝ => cancelHeightInterp a b η p.1 p.2) (τ_b x - τ_a x, -τ_a x) :=
        ((contDiffOn_cancelHeightInterp a b η).contDiffAt
          (hopen_dom.mem_nhds (by change 3 * η < τ_b x - τ_a x; linarith))).contMDiffAt
      have hcomp_sm : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞
          (fun z => cancelHeightInterp a b η (τ_b z - τ_a z) (-τ_a z)) x :=
        hinterp_at.comp x hpair_sm
      exact hcomp_sm.congr_of_eventuallyEq hev
    · have hev : F_new =ᶠ[𝓝 x] F :=
        Filter.eventually_of_mem (hKsat_cpt.isClosed.isOpen_compl.mem_nhds hxK) hFnew_out
      exact (hF x).congr_of_eventuallyEq hev
  refine ⟨F_new, K_sat, hFnew_sm, hKsat_cpt, hKsat_W, fun _ hx => hx.2, hFnew_out, ?_⟩
  intro x hxU
  have hxU' : x ∈ U_tr := hxU
  have hsp := hτ_spec hxU'
  obtain ⟨h4, _, _, _⟩ := hseg_lin x (τ_a x) (τ_b x) (le_trans hsp.1 hsp.2.1)
    hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2
  have hL_gt : 3 * η < τ_b x - τ_a x := by linarith
  have hbounds : a ≤ F_new x ∧ F_new x ≤ b := by
    dsimp only [F_new]; simp only [hxU', ↓reduceIte]
    have hmono : Monotone (cancelHeightInterp a b η (τ_b x - τ_a x)) :=
      monotone_of_deriv_nonneg
        (fun s => (hasDerivAt_cancelHeightInterp_pos (a := a) (b := b) hη (by linarith) hL_gt s).choose_spec.2.differentiableAt)
        (fun s => by
          obtain ⟨d, hd, hhd⟩ := hasDerivAt_cancelHeightInterp_pos (a := a) (b := b) hη (by linarith) hL_gt s
          rw [hhd.deriv]; exact hd.le)
    have hlo : a = cancelHeightInterp a b η (τ_b x - τ_a x) 0 := by
      rw [cancelHeightInterp_eq_bot hη hL_gt hη.le, add_zero]
    have hhi : b = cancelHeightInterp a b η (τ_b x - τ_a x) (τ_b x - τ_a x) := by
      rw [cancelHeightInterp_eq_top hη hL_gt (by linarith)]; ring
    constructor
    · calc a = cancelHeightInterp a b η (τ_b x - τ_a x) 0 := hlo
        _ ≤ cancelHeightInterp a b η (τ_b x - τ_a x) (-τ_a x) := hmono (by linarith [hsp.1])
    · calc cancelHeightInterp a b η (τ_b x - τ_a x) (-τ_a x)
          ≤ cancelHeightInterp a b η (τ_b x - τ_a x) (τ_b x - τ_a x) := hmono (by linarith [hsp.2.1])
        _ = b := hhi.symm
  refine ⟨?_, hbounds.1, hbounds.2⟩
  by_cases hxK : x ∈ K_sat
  · have hta_neg : τ_a x < 0 := lt_of_le_of_ne hsp.1 fun h => by
      have := hsp.2.2.1; rw [h, hΦ0] at this; linarith [hxK.2.1]
    have htb_pos : 0 < τ_b x := lt_of_le_of_ne hsp.2.1 fun h => by
      have := hsp.2.2.2.1; rw [← h, hΦ0] at this; linarith [hxK.2.2]
    have hev : (fun s : ℝ => F_new (Φ s x)) =ᶠ[𝓝 (0 : ℝ)]
        fun s => cancelHeightInterp a b η (τ_b x - τ_a x) (-τ_a x + s) := by
      filter_upwards [Ioo_mem_nhds hta_neg htb_pos] with s hs
      have hfl := hτ_flow hxU' ⟨hs.1.le, hs.2.le⟩
      dsimp only [F_new]; simp only [hfl.1, ↓reduceIte, hfl.2.1, hfl.2.2]
      ring_nf
    obtain ⟨d, hd_pos, hhd⟩ := hasDerivAt_cancelHeightInterp_pos (a := a) (b := b) hη (by linarith) hL_gt (-τ_a x)
    have hhd' : HasDerivAt (cancelHeightInterp a b η (τ_b x - τ_a x)) d (-τ_a x + 0) := by
      simpa using hhd
    have hd_comp : HasDerivAt (fun s : ℝ => cancelHeightInterp a b η (τ_b x - τ_a x) (-τ_a x + s)) d 0 := by
      have h1 : HasDerivAt (fun s : ℝ => cancelHeightInterp a b η (τ_b x - τ_a x) (-τ_a x + s)) (d * 1) 0 :=
        hhd'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add (-τ_a x))
      rwa [mul_one] at h1
    have hd_flow := hΦ_deriv F_new hFnew_sm 0 x
    rw [hΦ0] at hd_flow
    have hEq : X_1.lieDeriv F_new x = d := (hd_flow.congr_of_eventuallyEq hev.symm).unique hd_comp
    rw [hEq]; exact hd_pos
  · have hev_t : (fun s : ℝ => F_new (Φ s x)) =ᶠ[𝓝 (0 : ℝ)] fun s => F (Φ s x) := by
      have hcont0 : ContinuousAt (fun s : ℝ => Φ s x) 0 :=
        (hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
      have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), Φ s x ∈ K_satᶜ := by
        have hopen : IsOpen K_satᶜ := hKsat_cpt.isClosed.isOpen_compl
        exact hcont0.preimage_mem_nhds (by rw [hΦ0]; exact hopen.mem_nhds hxK)
      filter_upwards [hmem] with s hs using hFnew_out (Φ s x) hs
    have hd_new := hΦ_deriv F_new hFnew_sm 0 x
    have hd_old := hΦ_deriv F hF 0 x
    rw [hΦ0] at hd_new hd_old
    have hlie : X_1.lieDeriv F_new x = X_1.lieDeriv F x :=
      (hd_new.congr_of_eventuallyEq hev_t.symm).unique hd_old
    rw [hlie]
    have hxW : x ∈ W_reg := by simpa [hΦ0] using (hsp.2.2.2.2 0 ⟨hsp.1, hsp.2.1⟩).1
    have hx_nKmod : x ∉ K_mod := fun hK => hxK
      ⟨⟨x, hK, 0, ⟨hsp.1, hsp.2.1⟩, (hΦ0 x).symm⟩, by linarith [(hKmod_ht x hK).1], by linarith [(hKmod_ht x hK).2]⟩
    rw [hX1_norm x hxW hx_nKmod]; norm_num

end Part2CobordismHeightReconstruction

/-! ## Part 3 — 5D Box-Cancellation Model (`modelMorseVF`, `modelCancelVF`) for All `k : Fin 5` -/

section Part3BoxCancelModel

/-- Sum of squares of the `k` negative coordinates `i < k`. -/
def cancelUSq (k : Fin 5) (y : Euc5) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < k.1), (y i) ^ 2

/-- Sum of squares of the `4 - k` positive coordinates `k < i`. -/
def cancelVSq (k : Fin 5) (y : Euc5) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => k.1 < i.1), (y i) ^ 2

lemma cancelUSq_nonneg (k : Fin 5) (y : Euc5) : 0 ≤ cancelUSq k y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma cancelVSq_nonneg (k : Fin 5) (y : Euc5) : 0 ≤ cancelVSq k y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma contDiff_cancelUSq (k : Fin 5) : ContDiff ℝ ∞ (cancelUSq k) := by
  unfold cancelUSq
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff).pow 2

lemma contDiff_cancelVSq (k : Fin 5) : ContDiff ℝ ∞ (cancelVSq k) := by
  unfold cancelVSq
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff).pow 2

lemma cancelUSq_eq_zero_iff (k : Fin 5) (y : Euc5) :
    cancelUSq k y = 0 ↔ ∀ i : Fin 5, i.1 < k.1 → y i = 0 := by
  unfold cancelUSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

lemma cancelVSq_eq_zero_iff (k : Fin 5) (y : Euc5) :
    cancelVSq k y = 0 ↔ ∀ i : Fin 5, k.1 < i.1 → y i = 0 := by
  unfold cancelVSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

/-- Smooth decreasing cutoff equal to `1` on `(-∞, a]` and `0` on `[b, ∞)` (`a < b`). -/
def cancelBoxCut (a b r : ℝ) : ℝ :=
  1 - Real.smoothTransition ((r - a) / (b - a))

lemma contDiff_cancelBoxCut (a b : ℝ) : ContDiff ℝ ∞ (cancelBoxCut a b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a)))

lemma cancelBoxCut_Icc (a b r : ℝ) : cancelBoxCut a b r ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cancelBoxCut
  exact ⟨by linarith [Real.smoothTransition.le_one ((r - a) / (b - a))],
         by linarith [Real.smoothTransition.nonneg ((r - a) / (b - a))]⟩

lemma cancelBoxCut_one_of_le {a b r : ℝ} (hab : a < b) (hr : r ≤ a) : cancelBoxCut a b r = 1 := by
  unfold cancelBoxCut
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]

lemma cancelBoxCut_zero_of_ge {a b r : ℝ} (hab : a < b) (hr : b ≤ r) : cancelBoxCut a b r = 0 := by
  unfold cancelBoxCut
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)), sub_self]

/-- Standard decoupled Morse model vector field `(-2u, 1 - x², +2v)` with zeroes at
`p = -e_k` (index `k`) and `q = +e_k` (index `k + 1`). -/
def modelMorseVF (k : Fin 5) (y : Euc5) : Euc5 :=
  WithLp.toLp 2 fun i : Fin 5 =>
    if i.1 < k.1 then -2 * y i
    else if i = k then 1 - (y k) ^ 2
    else 2 * y i

/-- Box-localized zero-free cancellation vector field agreeing with `modelMorseVF k` outside
`B_ρ = {cancelUSq k ≤ ρ², cancelVSq k ≤ ρ², |y k| ≤ 1 + 2δ_x/3}`. -/
def modelCancelVF (k : Fin 5) (δ_x ρ : ℝ) (y : Euc5) : Euc5 :=
  WithLp.toLp 2 fun i : Fin 5 =>
    if i.1 < k.1 then -2 * y i
    else if i = k then
      (1 - (y k) ^ 2) -
        2 * cancelBoxCut ((1 + δ_x / 3) ^ 2) ((1 + 2 * δ_x / 3) ^ 2) ((y k) ^ 2) *
          cancelBoxCut ((ρ / 2) ^ 2) (ρ ^ 2) (cancelUSq k y) *
          cancelBoxCut ((ρ / 2) ^ 2) (ρ ^ 2) (cancelVSq k y)
    else 2 * y i

lemma contDiff_modelMorseVF (k : Fin 5) : ContDiff ℝ ∞ (modelMorseVF k) := by
  rw [show modelMorseVF k = fun y => (EuclideanSpace.equiv (Fin 5) ℝ).symm (fun i =>
      if i.1 < k.1 then -2 * y i else if i = k then 1 - (y k) ^ 2 else 2 * y i) from rfl]
  refine (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  by_cases h1 : i.1 < k.1
  · simp only [h1, ↓reduceIte]; exact contDiff_const.mul (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  · by_cases h2 : i = k
    · subst h2; have hlt : ¬ (i.1 < i.1) := lt_irrefl _; simp only [hlt, ↓reduceIte]
      exact contDiff_const.sub ((EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff.pow 2)
    · simp only [h1, h2, ↓reduceIte]; exact contDiff_const.mul (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff

lemma contDiff_modelCancelVF (k : Fin 5) (δ_x ρ : ℝ) : ContDiff ℝ ∞ (modelCancelVF k δ_x ρ) := by
  rw [show modelCancelVF k δ_x ρ = fun y => (EuclideanSpace.equiv (Fin 5) ℝ).symm (fun i =>
      if i.1 < k.1 then -2 * y i
      else if i = k then
        (1 - (y k) ^ 2) -
          2 * cancelBoxCut ((1 + δ_x / 3) ^ 2) ((1 + 2 * δ_x / 3) ^ 2) ((y k) ^ 2) *
            cancelBoxCut ((ρ / 2) ^ 2) (ρ ^ 2) (cancelUSq k y) *
            cancelBoxCut ((ρ / 2) ^ 2) (ρ ^ 2) (cancelVSq k y)
      else 2 * y i) from rfl]
  refine (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  by_cases h1 : i.1 < k.1
  · simp only [h1, ↓reduceIte]; exact contDiff_const.mul (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  · by_cases h2 : i = k
    · subst h2; have hlt : ¬ (i.1 < i.1) := lt_irrefl _; simp only [hlt, ↓reduceIte]
      have hx2 : ContDiff ℝ ∞ (fun y : Euc5 => (y i) ^ 2) := (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff.pow 2
      exact (contDiff_const.sub hx2).sub
        (((contDiff_const.mul ((contDiff_cancelBoxCut _ _).comp hx2)).mul
          ((contDiff_cancelBoxCut _ _).comp (contDiff_cancelUSq i))).mul
            ((contDiff_cancelBoxCut _ _).comp (contDiff_cancelVSq i)))
    · simp only [h1, h2, ↓reduceIte]; exact contDiff_const.mul (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff

lemma modelCancelVF_eq_modelMorseVF_outside {k : Fin 5} {δ_x ρ : ℝ}
    (hδ : 0 < δ_x) (hρ : 0 < ρ) {y : Euc5}
    (hout : ρ ^ 2 ≤ cancelUSq k y ∨ ρ ^ 2 ≤ cancelVSq k y ∨ 1 + 2 * δ_x / 3 ≤ |y k|) :
    modelCancelVF k δ_x ρ y = modelMorseVF k y := by
  ext i
  change (if i.1 < k.1 then -2 * y i else if i = k then _ else 2 * y i) =
    (if i.1 < k.1 then -2 * y i else if i = k then _ else 2 * y i)
  by_cases h1 : i.1 < k.1
  · simp [h1]
  · by_cases h2 : i = k
    · subst h2; have hlt : ¬ (i.1 < i.1) := lt_irrefl _; simp only [hlt, ↓reduceIte]
      have hab_r : (ρ / 2) ^ 2 < ρ ^ 2 := by nlinarith
      have hab_x : (1 + δ_x / 3) ^ 2 < (1 + 2 * δ_x / 3) ^ 2 := by nlinarith
      rcases hout with hu | hv | hx
      · rw [cancelBoxCut_zero_of_ge hab_r hu]; simp
      · rw [cancelBoxCut_zero_of_ge hab_r hv]; simp
      · have hxsq : (1 + 2 * δ_x / 3) ^ 2 ≤ (y i) ^ 2 := by
          rw [← sq_abs (y i)]; nlinarith [abs_nonneg (y i)]
        rw [cancelBoxCut_zero_of_ge hab_x hxsq]; simp
    · simp [h1, h2]

/-- `modelCancelVF k δ_x ρ` has **ZERO** zeroes anywhere in `Euc5`! -/
lemma modelCancelVF_ne_zero {k : Fin 5} {δ_x ρ : ℝ} (hδ : 0 < δ_x) (hρ : 0 < ρ) (y : Euc5) :
    modelCancelVF k δ_x ρ y ≠ 0 := by
  intro h0
  by_cases hu : cancelUSq k y = 0
  · by_cases hv : cancelVSq k y = 0
    · have hk0 : modelCancelVF k δ_x ρ y k = 0 := by rw [h0]; rfl
      have hlt : ¬ (k.1 < k.1) := lt_irrefl _
      change (if k.1 < k.1 then -2 * y k else if k = k then _ else 2 * y k) = 0 at hk0
      simp only [hlt, ↓reduceIte] at hk0
      have hab_r : (ρ / 2) ^ 2 < ρ ^ 2 := by nlinarith
      have hab_x : (1 + δ_x / 3) ^ 2 < (1 + 2 * δ_x / 3) ^ 2 := by nlinarith
      rw [hu, hv, cancelBoxCut_one_of_le hab_r (by positivity), mul_one, mul_one] at hk0
      by_cases hx : (y k) ^ 2 ≤ (1 + δ_x / 3) ^ 2
      · rw [cancelBoxCut_one_of_le hab_x hx] at hk0; nlinarith [sq_nonneg (y k)]
      · push Not at hx
        have hbn := (cancelBoxCut_Icc ((1 + δ_x / 3) ^ 2) ((1 + 2 * δ_x / 3) ^ 2) ((y k) ^ 2)).1
        nlinarith
    · have hne : ∃ i : Fin 5, k.1 < i.1 ∧ y i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv ((cancelVSq_eq_zero_iff k y).mpr hall)
      rcases hne with ⟨i, hi, hyi⟩
      have hi0 : modelCancelVF k δ_x ρ y i = 0 := by rw [h0]; rfl
      have h1 : ¬ (i.1 < k.1) := by omega
      have h2 : i ≠ k := fun h => by subst h; omega
      change (if i.1 < k.1 then -2 * y i else if i = k then _ else 2 * y i) = 0 at hi0
      simp only [h1, h2, ↓reduceIte] at hi0
      exact hyi (by linarith)
  · have hne : ∃ i : Fin 5, i.1 < k.1 ∧ y i ≠ 0 := by
      by_contra hall; push Not at hall; exact hu ((cancelUSq_eq_zero_iff k y).mpr hall)
    rcases hne with ⟨i, hi, hyi⟩
    have hi0 : modelCancelVF k δ_x ρ y i = 0 := by rw [h0]; rfl
    change (if i.1 < k.1 then -2 * y i else if i = k then _ else 2 * y i) = 0 at hi0
    simp only [hi, ↓reduceIte] at hi0
    exact hyi (by linarith)

/-- Exact exponential law for `cancelUSq` and `cancelVSq` along any integral curve of `modelCancelVF`
(and identically along `modelMorseVF`, since the `u` and `v` components are unmodified!). -/
lemma modelCancelVF_uv_exp_laws {k : Fin 5} {δ_x ρ : ℝ} {γ : ℝ → Euc5} {a b : ℝ}
    (hab : a ≤ b)
    (hγ : ∀ t ∈ Set.Icc a b, HasDerivAt γ (modelCancelVF k δ_x ρ (γ t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    cancelUSq k (γ t) = Real.exp (-4 * (t - t₀)) * cancelUSq k (γ t₀) ∧
    cancelVSq k (γ t) = Real.exp (4 * (t - t₀)) * cancelVSq k (γ t₀) := by
  have hcoord : ∀ (i : Fin 5), ∀ s ∈ Set.Icc a b,
      HasDerivAt (fun τ => γ τ i) (modelCancelVF k δ_x ρ (γ s) i) s := fun i s hs =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hγ s hs)
  have hU : cancelUSq k (γ t) = Real.exp (-4 * (t - t₀)) * cancelUSq k (γ t₀) := by
    by_cases heq : a = b
    · subst heq
      have h1 : t = a := le_antisymm ht.2 ht.1
      have h2 : t₀ = a := le_antisymm ht₀.2 ht₀.1
      rw [h1, h2]; simp
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hd_zero : ∀ s ∈ Set.Icc a b, HasDerivAt (fun τ => Real.exp (4 * τ) * cancelUSq k (γ τ)) 0 s := by
        intro s hs
        have hsum_d : HasDerivAt (fun τ => cancelUSq k (γ τ)) (-4 * cancelUSq k (γ s)) s := by
          unfold cancelUSq
          have hd1 := HasDerivAt.sum fun i (hi : i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < k.1)) =>
            (hcoord i s hs).pow 2
          have hval : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < k.1),
              ((2 : ℕ) : ℝ) * (γ s i) ^ (2 - 1) * modelCancelVF k δ_x ρ (γ s) i =
              -4 * ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < k.1), (γ s i) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hik : i.1 < k.1 := (Finset.mem_filter.mp hi).2
            change ((2 : ℕ) : ℝ) * (γ s i) ^ (2 - 1) *
              (if i.1 < k.1 then -2 * γ s i else if i = k then _ else 2 * γ s i) = _
            simp only [hik, ↓reduceIte, Nat.cast_ofNat]; ring
          rw [hval] at hd1
          convert hd1 using 1
          ext τ; simp [Finset.sum_apply]
        have hexp_d : HasDerivAt (fun τ : ℝ => Real.exp (4 * τ)) (4 * Real.exp (4 * s)) s := by
          have h1 : HasDerivAt (fun τ : ℝ => 4 * τ) 4 s := by simpa using (hasDerivAt_id' s).const_mul (4 : ℝ)
          have h2 := (Real.hasDerivAt_exp (4 * s)).comp s h1
          have hval : Real.exp (4 * s) * 4 = 4 * Real.exp (4 * s) := by ring
          rwa [hval] at h2
        have hm := hexp_d.mul hsum_d
        have h0 : 4 * Real.exp (4 * s) * cancelUSq k (γ s) + Real.exp (4 * s) * (-4 * cancelUSq k (γ s)) = 0 := by ring
        rwa [h0] at hm
      have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc a b)
        (fun s hs => (hd_zero s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hd_zero s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt s hs)]
          ext; simp)
        ht ht₀
      have := congrArg (fun z => Real.exp (-4 * t) * z) hconst
      simp only [← mul_assoc, ← Real.exp_add] at this
      rw [show -4 * t + 4 * t = 0 by ring, Real.exp_zero, one_mul,
        show -4 * t + 4 * t₀ = -4 * (t - t₀) by ring] at this
      exact this
  have hV : cancelVSq k (γ t) = Real.exp (4 * (t - t₀)) * cancelVSq k (γ t₀) := by
    by_cases heq : a = b
    · subst heq
      have h1 : t = a := le_antisymm ht.2 ht.1
      have h2 : t₀ = a := le_antisymm ht₀.2 ht₀.1
      rw [h1, h2]; simp
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hd_zero : ∀ s ∈ Set.Icc a b, HasDerivAt (fun τ => Real.exp (-4 * τ) * cancelVSq k (γ τ)) 0 s := by
        intro s hs
        have hsum_d : HasDerivAt (fun τ => cancelVSq k (γ τ)) (4 * cancelVSq k (γ s)) s := by
          unfold cancelVSq
          have hd1 := HasDerivAt.sum fun i (hi : i ∈ Finset.univ.filter (fun i : Fin 5 => k.1 < i.1)) =>
            (hcoord i s hs).pow 2
          have hval : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => k.1 < i.1),
              ((2 : ℕ) : ℝ) * (γ s i) ^ (2 - 1) * modelCancelVF k δ_x ρ (γ s) i =
              4 * ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => k.1 < i.1), (γ s i) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hki : k.1 < i.1 := (Finset.mem_filter.mp hi).2
            have h1 : ¬ (i.1 < k.1) := by omega
            have h2 : i ≠ k := fun h => by subst h; omega
            change ((2 : ℕ) : ℝ) * (γ s i) ^ (2 - 1) *
              (if i.1 < k.1 then -2 * γ s i else if i = k then _ else 2 * γ s i) = _
            simp only [h1, h2, ↓reduceIte, Nat.cast_ofNat]; ring
          rw [hval] at hd1
          convert hd1 using 1
          ext τ; simp [Finset.sum_apply]
        have hexp_d : HasDerivAt (fun τ : ℝ => Real.exp (-4 * τ)) (-4 * Real.exp (-4 * s)) s := by
          have h1 : HasDerivAt (fun τ : ℝ => -4 * τ) (-4) s := by simpa using (hasDerivAt_id' s).const_mul (-4 : ℝ)
          have h2 := (Real.hasDerivAt_exp (-4 * s)).comp s h1
          have hval : Real.exp (-4 * s) * -4 = -4 * Real.exp (-4 * s) := by ring
          rwa [hval] at h2
        have hm := hexp_d.mul hsum_d
        have h0 : -4 * Real.exp (-4 * s) * cancelVSq k (γ s) + Real.exp (-4 * s) * (4 * cancelVSq k (γ s)) = 0 := by ring
        rwa [h0] at hm
      have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc a b)
        (fun s hs => (hd_zero s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hd_zero s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt s hs)]
          ext; simp)
        ht ht₀
      have := congrArg (fun z => Real.exp (4 * t) * z) hconst
      simp only [← mul_assoc, ← Real.exp_add] at this
      rw [show 4 * t + -4 * t = 0 by ring, Real.exp_zero, one_mul,
        show 4 * t + -4 * t₀ = 4 * (t - t₀) by ring] at this
      exact this
  exact ⟨hU, hV⟩

/-- Uniform upper bound on the residence time of ANY trajectory of `modelCancelVF k δ_x ρ` inside
the cancellation box `B_ρ = {cancelUSq k ≤ ρ², cancelVSq k ≤ ρ², |y k| ≤ 1 + 2δ_x/3}`! -/
theorem modelCancelVF_box_residence_bound {k : Fin 5} {δ_x ρ : ℝ}
    (hδ : 0 < δ_x) (hρ : 0 < ρ) {γ : ℝ → Euc5} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Set.Icc a b, HasDerivAt γ (modelCancelVF k δ_x ρ (γ t)) t)
    (hin : ∀ t ∈ Set.Icc a b,
      cancelUSq k (γ t) ≤ ρ ^ 2 ∧ cancelVSq k (γ t) ≤ ρ ^ 2 ∧ |γ t k| ≤ 1 + 2 * δ_x / 3) :
    b - a ≤ Real.log 4 / 2 + (2 + 4 * δ_x / 3) / min 1 (2 * δ_x / 3) := by
  let T_uv : ℝ := Real.log 4 / 4
  have hTuv_pos : 0 < T_uv := by dsimp [T_uv]; exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let c_spd : ℝ := min 1 (2 * δ_x / 3)
  have hcspd_pos : 0 < c_spd := lt_min zero_lt_one (by positivity)
  by_contra hgt; push Not at hgt
  let t₁ : ℝ := a + T_uv
  let t₂ : ℝ := b - T_uv
  have ht1_lt_t2 : t₁ < t₂ := by
    dsimp [t₁, t₂, T_uv]; linarith [div_pos (by positivity : 0 < 2 + 4 * δ_x / 3) hcspd_pos]
  have huv_core : ∀ t ∈ Set.Icc t₁ t₂,
      cancelUSq k (γ t) ≤ (ρ / 2) ^ 2 ∧ cancelVSq k (γ t) ≤ (ρ / 2) ^ 2 := by
    intro t ht
    have ht_ab : t ∈ Set.Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlaw_a := (modelCancelVF_uv_exp_laws hab hγ ⟨le_rfl, hab⟩ ht_ab).1
    have hlaw_b := (modelCancelVF_uv_exp_laws hab hγ ⟨hab, le_rfl⟩ ht_ab).2
    have hexp_u : Real.exp (-4 * (t - a)) ≤ 1 / 4 := by
      have h1 : -4 * (t - a) ≤ -Real.log 4 := by dsimp [t₁, T_uv] at ht; linarith [ht.1]
      calc Real.exp (-4 * (t - a)) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr h1
        _ = (Real.exp (Real.log 4))⁻¹ := Real.exp_neg _
        _ = 1 / 4 := by rw [Real.exp_log (by norm_num)]; norm_num
    have hexp_v : Real.exp (4 * (t - b)) ≤ 1 / 4 := by
      have h1 : 4 * (t - b) ≤ -Real.log 4 := by dsimp [t₂, T_uv] at ht; linarith [ht.2]
      calc Real.exp (4 * (t - b)) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr h1
        _ = (Real.exp (Real.log 4))⁻¹ := Real.exp_neg _
        _ = 1 / 4 := by rw [Real.exp_log (by norm_num)]; norm_num
    constructor
    · rw [hlaw_a]
      calc Real.exp (-4 * (t - a)) * cancelUSq k (γ a) ≤ (1 / 4) * ρ ^ 2 :=
            mul_le_mul hexp_u (hin a ⟨le_rfl, hab⟩).1 (cancelUSq_nonneg _ _) (by norm_num)
        _ = (ρ / 2) ^ 2 := by ring
    · rw [hlaw_b]
      calc Real.exp (4 * (t - b)) * cancelVSq k (γ b) ≤ (1 / 4) * ρ ^ 2 :=
            mul_le_mul hexp_v (hin b ⟨hab, le_rfl⟩).2.1 (cancelVSq_nonneg _ _) (by norm_num)
        _ = (ρ / 2) ^ 2 := by ring
  have hxk_d : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt (fun s => γ s k) (modelCancelVF k δ_x ρ (γ t) k) t := fun t ht =>
    (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hxk_le : ∀ t ∈ Set.Icc t₁ t₂, modelCancelVF k δ_x ρ (γ t) k ≤ -c_spd := by
    intro t ht
    have hcore := huv_core t ht
    have hlt : ¬ (k.1 < k.1) := lt_irrefl _
    change (if k.1 < k.1 then -2 * γ t k else if k = k then _ else 2 * γ t k) ≤ -c_spd
    simp only [hlt, ↓reduceIte]
    have hab_r : (ρ / 2) ^ 2 < ρ ^ 2 := by nlinarith
    have hab_x : (1 + δ_x / 3) ^ 2 < (1 + 2 * δ_x / 3) ^ 2 := by nlinarith
    rw [cancelBoxCut_one_of_le hab_r hcore.1, cancelBoxCut_one_of_le hab_r hcore.2, mul_one, mul_one]
    by_cases hx : (γ t k) ^ 2 ≤ (1 + δ_x / 3) ^ 2
    · rw [cancelBoxCut_one_of_le hab_x hx]
      have : c_spd ≤ 1 := min_le_left _ _
      nlinarith [sq_nonneg (γ t k)]
    · push Not at hx
      have hbn := (cancelBoxCut_Icc ((1 + δ_x / 3) ^ 2) ((1 + 2 * δ_x / 3) ^ 2) ((γ t k) ^ 2)).1
      have : c_spd ≤ 2 * δ_x / 3 := min_le_right _ _
      nlinarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => γ s k)
    (fun s => modelCancelVF k δ_x ρ (γ s) k) ht1_lt_t2
    (fun s hs => (hxk_d s hs).continuousAt.continuousWithinAt)
    (fun s hs => hxk_d s ⟨hs.1.le, hs.2.le⟩)
  have hle_c := hxk_le c ⟨hc.1.le, hc.2.le⟩
  rw [hslope, div_le_iff₀ (sub_pos.mpr ht1_lt_t2)] at hle_c
  have hb1 := abs_le.mp (hin t₁ ⟨by linarith, by linarith⟩).2.2
  have hb2 := abs_le.mp (hin t₂ ⟨by linarith, by linarith⟩).2.2
  have hdiff : t₂ - t₁ > (2 + 4 * δ_x / 3) / c_spd := by
    dsimp [t₁, t₂, T_uv]; linarith
  have hmul : 2 + 4 * δ_x / 3 < c_spd * (t₂ - t₁) := by
    have := (div_lt_iff₀ hcspd_pos).mp hdiff; linarith
  linarith

end Part3BoxCancelModel

end Poincare4DModern.Outer
