import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancelMain5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Handle Trading — Parts 3B & 4 of Milnor's First Cancellation Theorem (`CancelProof5D`)

Builds on `BKKPR20_Step1_HandleTradingCancelMain5D` (Part 3A) to deliver:
1. **Part 3B — Exact Closed-Form 3-Piece Möbius Cancellation Chart (`exists_mobius_cancel_chart_5d`)**:
   - `openPartialHomeomorph_of_inj_localDiffeo_5d`: promotes any `C^∞` injective local diffeomorphism
     `ψ : U ⊆ Euc5 → M` into a maximal-atlas chart `φ ∈ maximalAtlas`.
   - `exists_mobius_cancel_chart_5d`: glues `ψ_p` (near `p = -e_k`), `ψ_mid` (flow-propagated along
     `γ_0`), and `ψ_q` (near `q = +e_k`) via the exact Möbius map `s(x) = s_p e^{T_big}(1+x)/(1-x)`,
     `s'(x) = s_q e^{T_big}(1-x)/(1+x)`, pushing `modelMorseVF k` identically onto `X`!
2. **Part 4 — Local & Simultaneous Milnor First Cancellation Theorem**:
   - `exists_local_milnor_cancellation_5d`: cancels any single transverse `(k, k + 1)` pair `(p, q)`
     inside an open neighborhood `W` for ALL `k : Fin 5`, preserving `(F, X)` outside a compact
     subset `K_cancel ⊆ W`!
   - `exists_simultaneous_milnor_cancellation_5d`: simultaneously cancels any locally finite
     pairwise-disjoint family of cancelling pairs `(p i, q i)` inside open neighborhoods `W i`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 3B — Open Chart Promotion & Exact 3-Piece Möbius Cancellation Chart -/

section Part3BMobiusChart

/-- Promote any `C^∞` injective map `ψ : U ⊆ Euc5 → M` whose chart representation has invertible
Fréchet derivative at every `y ∈ U` into a maximal-atlas chart `φ : OpenPartialHomeomorph M Euc5`
with `φ.source = ψ '' U`, `φ.target = U`, and `φ.symm = ψ` on `U`! -/
theorem openPartialHomeomorph_of_inj_localDiffeo_5d
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {U : Set Euc5} (hU_open : IsOpen U)
    {ψ : Euc5 → M}
    (hψ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ψ U)
    (hψ_inj : Set.InjOn ψ U)
    (hψ_imm : ∀ y ∈ U, ∃ (e : OpenPartialHomeomorph M Euc5) (L : Euc5 ≃L[ℝ] Euc5),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      ψ y ∈ e.source ∧
      HasFDerivAt (e ∘ ψ) L.toContinuousLinearMap y) :
    ∃ φ : OpenPartialHomeomorph M Euc5,
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      φ.source = ψ '' U ∧
      φ.target = U ∧
      (∀ y ∈ U, φ.symm y = ψ y) ∧
      (∀ y ∈ U, φ (ψ y) = y) := by
  classical
  let toF : M → Euc5 := fun x => if hx : x ∈ ψ '' U then hx.choose else 0
  have htoF_ψ : ∀ y ∈ U, toF (ψ y) = y := fun y hy => by
    have hmem : ψ y ∈ ψ '' U := ⟨y, hy, rfl⟩
    dsimp only [toF]; simp only [hmem, ↓reduceDIte]
    exact hψ_inj hmem.choose_spec.1 hy hmem.choose_spec.2
  -- At each `y ∈ U`, build an open neighborhood `W_y ⊆ ψ '' U` of `ψ y` on which `toF` is `C^∞`!
  have hloc : ∀ y ∈ U, ∃ W : Set M, IsOpen W ∧ ψ y ∈ W ∧ W ⊆ ψ '' U ∧
      ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ toF (ψ y) := by
    intro y hy
    obtain ⟨e, L, he_ma, hψy_src, hfd⟩ := hψ_imm y hy
    have he_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas he_ma
    have hf_cd : ContDiffAt ℝ ∞ (e ∘ ψ) y :=
      contMDiffAt_iff_contDiffAt.mp
        ((he_sm.contMDiffAt (e.open_source.mem_nhds hψy_src)).comp y (hψ_sm.contMDiffAt (hU_open.mem_nhds hy)))
    have hstrict := hf_cd.hasStrictFDerivAt' hfd (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ ψ)
    have hy_ph : y ∈ ph.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hinv_cd : ContDiffAt ℝ ∞ ph.symm (e (ψ y)) := by
      have h1 : ContDiffAt ℝ ∞ (hf_cd.localInverse hfd (by simp)) (e (ψ y)) :=
        hf_cd.to_localInverse hfd (by simp)
      refine h1.congr_of_eventuallyEq ?_
      have hev_r : ∀ᶠ z in 𝓝 (e (ψ y)), (e ∘ ψ) (hf_cd.localInverse hfd (by simp) z) = z :=
        hstrict.eventually_right_inverse
      have hcont_li : ContinuousAt (hf_cd.localInverse hfd (by simp)) (e (ψ y)) :=
        h1.continuousAt
      have hli0 : hf_cd.localInverse hfd (by simp) (e (ψ y)) = y :=
        hf_cd.localInverse_apply_image hfd (by simp)
      filter_upwards [hev_r, hcont_li.preimage_mem_nhds (by rw [hli0]; exact ph.open_source.mem_nhds hy_ph)] with z hzr hzsrc
      have h2 := ph.left_inv hzsrc
      have hph_val : ph (hf_cd.localInverse hfd (by simp) z) = z := hzr
      rw [hph_val] at h2
      exact h2
    -- Shrink to open `V := ph.source ∩ (U ∩ ψ ⁻¹' e.source)`!
    let V : Set Euc5 := ph.source ∩ (U ∩ ψ ⁻¹' e.source)
    have hV_open : IsOpen V :=
      ph.open_source.inter (hψ_sm.continuousOn.isOpen_inter_preimage hU_open e.open_source)
    have hy_V : y ∈ V := ⟨hy_ph, hy, hψy_src⟩
    let O_tgt : Set Euc5 := ph.target ∩ ph.symm ⁻¹' V
    have hOtgt_open : IsOpen O_tgt := ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hV_open
    have hW_open : IsOpen (e.source ∩ e ⁻¹' O_tgt) :=
      e.continuousOn.isOpen_inter_preimage e.open_source hOtgt_open
    let W : Set M := e.source ∩ e ⁻¹' O_tgt
    have hψy_W : ψ y ∈ W := by
      refine ⟨hψy_src, ?_, ?_⟩
      · exact hstrict.image_mem_toOpenPartialHomeomorph_target
      · change ph.symm (ph y) ∈ V; rw [ph.left_inv hy_ph]; exact hy_V
    have hW_sub : W ⊆ ψ '' U := fun x hx => by
      have hz_ph : e x ∈ ph.target := hx.2.1
      have hy'_V : ph.symm (e x) ∈ V := hx.2.2
      have hEq_e : e (ψ (ph.symm (e x))) = e x := ph.right_inv hz_ph
      have hEq : ψ (ph.symm (e x)) = x := e.injOn hy'_V.2.2 hx.1 hEq_e
      exact ⟨ph.symm (e x), hy'_V.2.1, hEq⟩
    have htoF_W : ∀ x ∈ W, toF x = ph.symm (e x) := fun x hx => by
      have hz_ph : e x ∈ ph.target := hx.2.1
      have hy'_V : ph.symm (e x) ∈ V := hx.2.2
      have hEq : ψ (ph.symm (e x)) = x := e.injOn hy'_V.2.2 hx.1 (ph.right_inv hz_ph)
      calc toF x = toF (ψ (ph.symm (e x))) := by rw [hEq]
        _ = ph.symm (e x) := htoF_ψ _ hy'_V.2.1
    have htoF_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ toF (ψ y) := by
      have hcomp : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (ph.symm ∘ e) (ψ y) :=
        hinv_cd.contMDiffAt.comp (ψ y) (he_sm.contMDiffAt (e.open_source.mem_nhds hψy_src))
      exact hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (hW_open.mem_nhds hψy_W) htoF_W)
    exact ⟨W, hW_open, hψy_W, hW_sub, htoF_at⟩
  have hsrc_open : IsOpen (ψ '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨W, hW_open, hψy_W, hW_sub, _⟩ := hloc y hy
    exact Filter.mem_of_superset (hW_open.mem_nhds hψy_W) hW_sub
  have htoF_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ toF (ψ '' U) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, _, _, _, hcd⟩ := hloc y hy
    exact hcd.contMDiffWithinAt
  let φ : OpenPartialHomeomorph M Euc5 :=
    { toFun := toF
      invFun := ψ
      source := ψ '' U
      target := U
      map_source' := by rintro _ ⟨y, hy, rfl⟩; rw [htoF_ψ y hy]; exact hy
      map_target' := fun y hy => ⟨y, hy, rfl⟩
      left_inv' := by rintro _ ⟨y, hy, rfl⟩; rw [htoF_ψ y hy]
      right_inv' := fun y hy => htoF_ψ y hy
      open_source := hsrc_open
      open_target := hU_open
      continuousOn_toFun := htoF_sm.continuousOn
      continuousOn_invFun := hψ_sm.continuousOn }
  exact ⟨φ, mem_maximalAtlas_of_contMDiffOn φ htoF_sm hψ_sm, rfl, rfl, fun _ _ => rfl, htoF_ψ⟩

/-- Closed-form Möbius time map `t(x) = (1/2) ln((1 + x)/(1 - x)) + T_big / 2` on `(-1, 1)`. -/
def mobiusTime (T_big x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) + T_big / 2

/-- Closed-form Möbius coordinate `s_p(x) = s_p * e^{T_big} * (1 + x) / (1 - x)` near `p = -e_k`. -/
def mobiusSP (s_p T_big x : ℝ) : ℝ :=
  s_p * Real.exp T_big * ((1 + x) / (1 - x))

/-- Closed-form Möbius coordinate `s_q(x) = s_q * e^{T_big} * (1 - x) / (1 + x)` near `q = +e_k`. -/
def mobiusSQ (s_q T_big x : ℝ) : ℝ :=
  s_q * Real.exp T_big * ((1 - x) / (1 + x))

lemma tanh_ratio_identities (T : ℝ) :
    let x_q := Real.tanh (T / 2)
    let x_p := -Real.tanh (T / 2)
    (-1 < x_p ∧ x_p < 1) ∧ (-1 < x_q ∧ x_q < 1) ∧
    (1 + x_p) / (1 - x_p) = Real.exp (-T) ∧
    (1 + x_q) / (1 - x_q) = Real.exp T ∧
    (1 - x_q) / (1 + x_q) = Real.exp (-T) := by
  intro x_q x_p
  have hexp_pos : 0 < Real.exp (T / 2) := Real.exp_pos _
  have hexpn_pos : 0 < Real.exp (-(T / 2)) := Real.exp_pos _
  have hden_pos : 0 < Real.exp (T / 2) + Real.exp (-(T / 2)) := by positivity
  have htanh : x_q = (Real.exp (T / 2) - Real.exp (-(T / 2))) / (Real.exp (T / 2) + Real.exp (-(T / 2))) := by
    dsimp only [x_q]; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]; field_simp [hden_pos.ne']
  have h1pxq : 1 + x_q = 2 * Real.exp (T / 2) / (Real.exp (T / 2) + Real.exp (-(T / 2))) := by
    rw [htanh]; field_simp [hden_pos.ne']; ring
  have h1mxq : 1 - x_q = 2 * Real.exp (-(T / 2)) / (Real.exp (T / 2) + Real.exp (-(T / 2))) := by
    rw [htanh]; field_simp [hden_pos.ne']; ring
  have hxq_lo : -1 < x_q := by
    have : 0 < 1 + x_q := by rw [h1pxq]; positivity
    linarith
  have hxq_hi : x_q < 1 := by
    have : 0 < 1 - x_q := by rw [h1mxq]; positivity
    linarith
  have hratio_q : (1 + x_q) / (1 - x_q) = Real.exp T := by
    rw [h1pxq, h1mxq]
    have hdiv : (2 * Real.exp (T / 2) / (Real.exp (T / 2) + Real.exp (-(T / 2)))) /
        (2 * Real.exp (-(T / 2)) / (Real.exp (T / 2) + Real.exp (-(T / 2)))) =
        Real.exp (T / 2) / Real.exp (-(T / 2)) := by field_simp [hden_pos.ne', hexpn_pos.ne']
    rw [hdiv, ← Real.exp_sub]; congr 1; ring
  have hratio_q_inv : (1 - x_q) / (1 + x_q) = Real.exp (-T) := by
    rw [← inv_div, hratio_q, Real.exp_neg]
  have hratio_p : (1 + x_p) / (1 - x_p) = Real.exp (-T) := by
    dsimp only [x_p]; rw [show 1 + -x_q = 1 - x_q by ring, show 1 - -x_q = 1 + x_q by ring]
    exact hratio_q_inv
  exact ⟨⟨by dsimp [x_p]; linarith, by dsimp [x_p]; linarith⟩, ⟨hxq_lo, hxq_hi⟩,
    hratio_p, hratio_q, hratio_q_inv⟩

lemma mobiusTime_deriv {T_big x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (mobiusTime T_big) (1 / (1 - x ^ 2)) x := by
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have h1mx : 0 < 1 - x := by linarith [hx.2]
  have hd_frac : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u)) (2 / (1 - x) ^ 2) x := by
    have hnum : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x) |>.congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) |>.congr_deriv (by ring)
    exact (hnum.div hden h1mx.ne').congr_deriv (by field_simp [h1mx.ne']; ring)
  have hd_log := hd_frac.log (div_pos h1px h1mx).ne'
  have hd_all := (hd_log.const_mul (1 / 2 : ℝ)).add_const (T_big / 2)
  exact hd_all.congr_deriv (by
    have h1mx2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [h1mx2]; field_simp [h1px.ne', h1mx.ne'])

lemma mobiusSP_deriv {s_p T_big x : ℝ} (hx : x < 1) :
    HasDerivAt (mobiusSP s_p T_big) (2 * s_p * Real.exp T_big / (1 - x) ^ 2) x := by
  have h1mx : 1 - x ≠ 0 := by linarith
  have hnum : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x) |>.congr_deriv (by ring)
  have hden : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) |>.congr_deriv (by ring)
  have hfrac : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u)) (2 / (1 - x) ^ 2) x :=
    (hnum.div hden h1mx).congr_deriv (by field_simp [h1mx]; ring)
  exact (hfrac.const_mul (s_p * Real.exp T_big)).congr_deriv (by ring)

lemma mobiusSQ_deriv {s_q T_big x : ℝ} (hx : -1 < x) :
    HasDerivAt (mobiusSQ s_q T_big) (-(2 * s_q * Real.exp T_big) / (1 + x) ^ 2) x := by
  have h1px : 1 + x ≠ 0 := by linarith
  have hnum : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) |>.congr_deriv (by ring)
  have hden : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x) |>.congr_deriv (by ring)
  have hfrac : HasDerivAt (fun u : ℝ => (1 - u) / (1 + u)) (-2 / (1 + x) ^ 2) x :=
    (hnum.div hden h1px).congr_deriv (by field_simp [h1px]; ring)
  exact (hfrac.const_mul (s_q * Real.exp T_big)).congr_deriv (by ring)

lemma mobiusSP_eq_exp_mobiusTime {s_p T_big x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    mobiusSP s_p T_big x = s_p * Real.exp (2 * mobiusTime T_big x) := by
  dsimp only [mobiusSP, mobiusTime]
  have hpos : 0 < (1 + x) / (1 - x) := div_pos (by linarith [hx.1]) (by linarith [hx.2])
  rw [show 2 * ((1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) + T_big / 2) =
      Real.log ((1 + x) / (1 - x)) + T_big by ring,
    Real.exp_add, Real.exp_log hpos]
  ring

lemma mobiusSQ_eq_exp_mobiusTime {s_q T_big x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    mobiusSQ s_q T_big x = s_q * Real.exp (-2 * (mobiusTime T_big x - T_big)) := by
  dsimp only [mobiusSQ, mobiusTime]
  have hpos : 0 < (1 + x) / (1 - x) := div_pos (by linarith [hx.1]) (by linarith [hx.2])
  rw [show -2 * (((1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) + T_big / 2) - T_big) =
      T_big - Real.log ((1 + x) / (1 - x)) by ring,
    Real.exp_sub, Real.exp_log hpos]
  field_simp [(show 1 + x ≠ 0 by linarith [hx.1]), (show 1 - x ≠ 0 by linarith [hx.2])]

/-- Exact norm bound for `expScale4 k t w`: `‖expScale4 k t w‖ ≤ Real.exp (2 * |t|) * ‖w‖`! -/
lemma norm_expScale4_le (k : Fin 5) (t : ℝ) (w : Euc4) :
    ‖expScale4 k t w‖ ≤ Real.exp (2 * |t|) * ‖w‖ := by
  have hsq : ‖expScale4 k t w‖ ^ 2 ≤ (Real.exp (2 * |t|) * ‖w‖) ^ 2 := by
    have h1 : ‖expScale4 k t w‖ ^ 2 = Real.exp (-4 * t) * ‖projU4 k w‖ ^ 2 + Real.exp (4 * t) * ‖projV4 k w‖ ^ 2 := by
      dsimp only [expScale4]
      have horth : inner ℝ (Real.exp (-2 * t) • projU4 k w) (Real.exp (2 * t) • projV4 k w) = 0 := by
        rw [inner_smul_left, inner_smul_right]
        have huv : inner ℝ (projU4 k w) (projV4 k w) = 0 := by
          rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ => ?_
          simp only [projU4_apply, projV4_apply]; split_ifs <;> simp
        rw [huv, mul_zero, mul_zero]
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
        mul_pow, mul_pow]
      have ha : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hb : Real.exp (2 * t) ^ 2 = Real.exp (4 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [ha, hb]
    have hwsq : ‖projU4 k w‖ ^ 2 + ‖projV4 k w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [projU4_apply, projV4_apply, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
    have he1 : Real.exp (-4 * t) ≤ Real.exp (4 * |t|) :=
      Real.exp_le_exp.mpr (by linarith [neg_abs_le t])
    have he2 : Real.exp (4 * t) ≤ Real.exp (4 * |t|) :=
      Real.exp_le_exp.mpr (by linarith [le_abs_self t])
    have hesq : Real.exp (2 * |t|) ^ 2 = Real.exp (4 * |t|) := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h1, mul_pow, hesq, ← hwsq]
    nlinarith [sq_nonneg ‖projU4 k w‖, sq_nonneg ‖projV4 k w‖]
  nlinarith [norm_nonneg (expScale4 k t w), mul_nonneg (Real.exp_pos (2 * |t|)).le (norm_nonneg w)]

/-- Helper: exact short-time flow of `morseGrad2 k` inside `φ_p` agrees with `Φ` on `(-1/4, 1/4)`. -/
private lemma flow_morseGrad2_p_eq_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X X_cut : SmoothVectorField 5 M} {W₀ : Set M}
    (hXcut_eq : ∀ x ∈ W₀, X_cut.toFun x = X.toFun x)
    {Φ : ℝ → M → M} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {k : Fin 5} {r_p s_p : ℝ} (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    {φ_p : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    {w_p : Euc4} (hwp_lt : ‖w_p‖ < r_p / 12) {τ_eval : ℝ} (hτ_eval : |τ_eval| < 1 / 4) :
    Φ τ_eval (φ_p.symm (insertCoord k (w_p, s_p))) =
      φ_p.symm (insertCoord k (expScale4 k τ_eval w_p, s_p * Real.exp (2 * τ_eval))) := by
  let y_p : ℝ → Euc5 := fun τ => insertCoord k (expScale4 k τ w_p, s_p * Real.exp (2 * τ))
  let c_p : ℝ → M := fun τ => φ_p.symm (y_p τ)
  have he_le2 : ∀ τ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4), Real.exp (2 * |τ|) ≤ 2 := fun τ hτ => by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by norm_num, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    exact (Real.exp_le_exp.mpr (by have habs := abs_lt.mpr hτ; linarith)).trans h2
  have hyp_cb : ∀ τ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4), y_p τ ∈ Metric.closedBall (0 : Euc5) r_p := fun τ hτ => by
    have h1 : ‖expScale4 k τ w_p‖ ≤ 2 * ‖w_p‖ :=
      (norm_expScale4_le k τ w_p).trans (mul_le_mul_of_nonneg_right (he_le2 τ hτ) (norm_nonneg _))
    have h2 : |s_p * Real.exp (2 * τ)| ≤ 2 * s_p := by
      rw [abs_of_pos (mul_pos hsp (Real.exp_pos _))]
      have he2 : Real.exp (2 * τ) ≤ 2 := (Real.exp_le_exp.mpr (by linarith [le_abs_self τ])).trans (he_le2 τ hτ)
      nlinarith
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖y_p τ‖ ≤ ‖expScale4 k τ w_p‖ + |s_p * Real.exp (2 * τ)| := norm_insertCoord_le k _ _
      _ ≤ 2 * ‖w_p‖ + 2 * s_p := by linarith
      _ ≤ r_p := by linarith
  have hyp_deriv : ∀ τ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4), HasDerivAt y_p (morseGrad2 k.1 (y_p τ)) τ := by
    intro τ _
    have hdu : HasDerivAt (fun s => Real.exp (-2 * s) • projU4 k w_p) ((-2 * Real.exp (-2 * τ)) • projU4 k w_p) τ :=
      ((((hasDerivAt_id' τ).const_mul (-2 : ℝ)).exp).congr_deriv (by ring)).smul_const _
    have hdv : HasDerivAt (fun s => Real.exp (2 * s) • projV4 k w_p) ((2 * Real.exp (2 * τ)) • projV4 k w_p) τ :=
      ((((hasDerivAt_id' τ).const_mul (2 : ℝ)).exp).congr_deriv (by ring)).smul_const _
    have hds : HasDerivAt (fun s => s_p * Real.exp (2 * s)) (2 * (s_p * Real.exp (2 * τ))) τ :=
      ((((hasDerivAt_id' τ).const_mul (2 : ℝ)).exp).const_mul s_p).congr_deriv (by ring)
    have hd := (insertCoord k).hasFDerivAt.comp_hasDerivAt τ ((hdu.add hdv).prodMk hds)
    refine hd.congr_deriv ?_
    ext i; refine Fin.succAboveCases k ?_ ?_ i
    · change (insertCoord k (_, _)) k = _
      rw [insertCoord_apply_same]; unfold morseGrad2 morseGradVec y_p
      have hnot : ¬ (k.1 < k.1) := lt_irrefl _
      change 2 * (s_p * Real.exp (2 * τ)) = 2 * if k.1 < k.1 then -(insertCoord k _ k) else (insertCoord k _ k)
      simp only [hnot, ↓reduceIte, insertCoord_apply_same]
    · intro j
      change (insertCoord k (_, _)) (k.succAbove j) = _
      rw [insertCoord_apply_succAbove]; unfold morseGrad2 morseGradVec y_p
      change ((-2 * Real.exp (-2 * τ)) • projU4 k w_p + (2 * Real.exp (2 * τ)) • projV4 k w_p) j =
        2 * if (k.succAbove j).1 < k.1 then -(insertCoord k _ (k.succAbove j)) else (insertCoord k _ (k.succAbove j))
      rw [insertCoord_apply_succAbove]
      have hiff : (k.succAbove j).1 < k.1 ↔ j.1 < k.1 := by
        by_cases hlt : j.castSucc < k
        · rw [Fin.succAbove_of_castSucc_lt k j hlt]; rfl
        · rw [Fin.succAbove_of_le_castSucc k j (not_lt.mp hlt)]
          have hj : ¬ (j.1 < k.1) := hlt; change j.1 + 1 < k.1 ↔ j.1 < k.1; omega
      by_cases hj : j.1 < k.1
      · simp only [hiff.mpr hj, ↓reduceIte]
        change (-2 * Real.exp (-2 * τ)) * projU4 k w_p j + (2 * Real.exp (2 * τ)) * projV4 k w_p j =
          2 * -(Real.exp (-2 * τ) * projU4 k w_p j + Real.exp (2 * τ) * projV4 k w_p j)
        simp only [projU4_apply, projV4_apply, hj, ↓reduceIte]; ring
      · simp only [mt hiff.mp hj, ↓reduceIte]
        change (-2 * Real.exp (-2 * τ)) * projU4 k w_p j + (2 * Real.exp (2 * τ)) * projV4 k w_p j =
          2 * (Real.exp (-2 * τ) * projU4 k w_p j + Real.exp (2 * τ) * projV4 k w_p j)
        simp only [projU4_apply, projV4_apply, hj, ↓reduceIte]; ring
  have hcp_cont : ContinuousOn c_p (Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) := fun τ hτ =>
    ((φ_p.continuousOn_symm.continuousAt (φ_p.open_target.mem_nhds (hcb_p (hyp_cb τ hτ)))).comp
      (hyp_deriv τ hτ).continuousAt).continuousWithinAt
  have hcp_ic : X_cut.IsIntegralCurve c_p (Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) := by
    refine ⟨hcp_cont, fun τ hτ e he hce => ?_⟩
    have hyt : y_p τ ∈ φ_p.target := hcb_p (hyp_cb τ hτ)
    have hsrc : c_p τ ∈ φ_p.source := φ_p.map_target hyt
    have hXcut_ch : chartVec φ_p X_cut.toFun (y_p τ) = morseGrad2 k.1 (y_p τ) := by
      have hmemW : c_p τ ∈ W₀ := hφp_W₀ ⟨y_p τ, hyp_cb τ hτ, rfl⟩
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ_p (c_p τ) (X_cut.toFun (c_p τ)) = _
      rw [hXcut_eq (c_p τ) hmemW]; exact hφp_X (y_p τ) (hyp_cb τ hτ)
    have hd_φp : HasDerivAt (fun s => φ_p (c_p s)) (chartVec φ_p X_cut.toFun (φ_p (c_p τ))) τ := by
      have hev : (fun s => φ_p (c_p s)) =ᶠ[𝓝 τ] y_p :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun s hs => φ_p.right_inv (hcb_p (hyp_cb s hs))
      rw [φ_p.right_inv hyt, hXcut_ch]; exact (hyp_deriv τ hτ).congr_of_eventuallyEq hev
    exact SmoothVectorField.hasDerivAt_chart_of_chart X_cut hφp_ma he
      (hcp_cont.continuousAt (isOpen_Ioo.mem_nhds hτ)) hsrc hce hd_φp
  have hΦ_ic : X_cut.IsIntegralCurve (fun τ => Φ τ (φ_p.symm (insertCoord k (w_p, s_p)))) (Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :=
    ⟨(hΦ_curve _).1.mono (Set.subset_univ _), fun τ _ e he hce => (hΦ_curve _).2 τ trivial e he hce⟩
  have h0_eq : Φ 0 (φ_p.symm (insertCoord k (w_p, s_p))) = c_p 0 := by
    rw [hΦ0]; dsimp only [c_p, y_p]; rw [expScale4_zero, mul_zero, Real.exp_zero, mul_one]
  exact X_cut.integralCurve_unique_of_Ioo (by norm_num : (0 : ℝ) ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4))
    hΦ_ic hcp_ic h0_eq τ_eval (abs_lt.mp hτ_eval)

/-- Helper: exact short-time flow of `morseGrad2 (k + 1)` inside `φ_q` agrees with `Φ` on `(-1/4, 1/4)`. -/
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
      nlinarith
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

/-- `expScale4 k t` packaged as a `ContinuousLinearEquiv` on `Euc4`. -/
private def expScale4CLE (k : Fin 5) (t : ℝ) : Euc4 ≃L[ℝ] Euc4 where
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

/-- Multiplication by a nonzero real scalar `c` packaged as a `ContinuousLinearEquiv` on `ℝ`. -/
private def scaleRealCLE (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun x := c * x
  invFun x := c⁻¹ * x
  map_add' x y := mul_add c x y
  map_smul' r x := by simp only [RingHom.id_apply, smul_eq_mul]; ring
  left_inv x := by simp [inv_mul_cancel_left₀ hc]
  right_inv x := by simp [mul_inv_cancel_left₀ hc]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- Helper for `exists_mobius_cancel_chart_5d`: verifies `chartVec ψ_ch X y = modelMorseVF k y` on Piece P. -/
private lemma mobius_chartVec_piece_P_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M}
    {k : Fin 5} {r_p s_p T_big : ℝ} (hsp : 0 < s_p)
    {φ_p ψ_ch : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hψch_ma : ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    {y : Euc5} (hy_tgt : y ∈ ψ_ch.target) (hyk_lt1 : y k < 1)
    (hAp_cb : insertCoord k (expScale4 k (T_big / 2) (dropCoord k y), mobiusSP s_p T_big (y k)) ∈
      Metric.closedBall (0 : Euc5) r_p)
    (hev_ψ : ∀ᶠ z in 𝓝 y, ψ_ch.symm z =
      φ_p.symm (insertCoord k (expScale4 k (T_big / 2) (dropCoord k z), mobiusSP s_p T_big (z k)))) :
    chartVec ψ_ch X.toFun y = modelMorseVF k y := by
  let A_p : Euc5 → Euc5 := fun z =>
    insertCoord k (expScale4 k (T_big / 2) (dropCoord k z), mobiusSP s_p T_big (z k))
  have hψy_eq : ψ_ch.symm y = φ_p.symm (A_p y) := hev_ψ.self_of_nhds
  have hψy_srcP : ψ_ch.symm y ∈ φ_p.source := by rw [hψy_eq]; exact φ_p.map_target (hcb_p hAp_cb)
  have hch_chg := SmoothVectorField.chartVec_change X.toFun hψch_ma hφp_ma hy_tgt hψy_srcP
  rw [hψy_eq, φ_p.right_inv (hcb_p hAp_cb), hφp_X _ hAp_cb] at hch_chg
  have hAp_cont : ContinuousAt A_p y := by
    have h1 : ContinuousAt (mobiusSP s_p T_big) (y k) := (mobiusSP_deriv hyk_lt1).continuousAt
    have hpk_cont : ContinuousAt (fun z : Euc5 => z k) y :=
      (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous.continuousAt
    have hs_cont : ContinuousAt (fun z : Euc5 => mobiusSP s_p T_big (z k)) y :=
      ContinuousAt.comp (g := mobiusSP s_p T_big) (f := fun z : Euc5 => z k) h1 hpk_cont
    exact (insertCoord k).continuous.continuousAt.comp
      (((contDiff_expScale4 k).continuous.continuousAt.comp (continuousAt_const.prodMk (dropCoord k).continuous.continuousAt)).prodMk
        hs_cont)
  have hev_Ap : (φ_p ∘ ψ_ch.symm) =ᶠ[𝓝 y] A_p := by
    filter_upwards [hev_ψ, hAp_cont.preimage_mem_nhds (φ_p.open_target.mem_nhds (hcb_p hAp_cb))] with z hz1 hz2
    change φ_p (ψ_ch.symm z) = A_p z; rw [hz1]; exact φ_p.right_inv hz2
  rw [hev_Ap.fderiv_eq] at hch_chg
  have hAp_fd_val : ∀ v : Euc5,
      fderiv ℝ A_p y v =
        insertCoord k (expScale4 k (T_big / 2) (dropCoord k v),
          (2 * s_p * Real.exp T_big / (1 - y k) ^ 2) * v k) := by
    let c_d : ℝ := 2 * s_p * Real.exp T_big / (1 - y k) ^ 2
    have hcd_ne : c_d ≠ 0 := div_ne_zero (by positivity) (pow_ne_zero 2 (by linarith))
    let E_w : Euc4 ≃L[ℝ] Euc4 := expScale4CLE k (T_big / 2)
    let L_s : ℝ ≃L[ℝ] ℝ := scaleRealCLE c_d hcd_ne
    let L_p : Euc5 ≃L[ℝ] Euc5 := ((insertCoord k).symm.trans (E_w.prodCongr L_s)).trans (insertCoord k)
    have h1 : HasFDerivAt (fun z : Euc5 => expScale4 k (T_big / 2) (dropCoord k z))
        (E_w.toContinuousLinearMap.comp (dropCoord k)) y :=
      E_w.hasFDerivAt.comp y (dropCoord k).hasFDerivAt
    have h2 : HasFDerivAt (fun z : Euc5 => mobiusSP s_p T_big (z k))
        (L_s.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ)) y := by
      have hd := (mobiusSP_deriv (s_p := s_p) (T_big := T_big) hyk_lt1).hasFDerivAt.comp y
        (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).hasFDerivAt
      have hclm : L_s.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ) =
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c_d).comp
            (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ) := by
        ext v; change c_d * v k = v k * c_d; ring
      rw [hclm]; exact hd
    have h3 := (insertCoord k).hasFDerivAt.comp y (h1.prodMk h2)
    have hclm : L_p.toContinuousLinearMap =
        (insertCoord k).toContinuousLinearMap.comp
          ((E_w.toContinuousLinearMap.comp (dropCoord k)).prod
            (L_s.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ))) := by
      ext v; rfl
    rw [← hclm] at h3
    intro v; change fderiv ℝ (⇑(insertCoord k) ∘ _) y v = _; rw [h3.fderiv]; rfl
  have hfd_mm : fderiv ℝ A_p y (modelMorseVF k y) = morseGrad2 k.1 (A_p y) := by
    rw [hAp_fd_val]
    ext i; refine Fin.succAboveCases k ?_ ?_ i
    · rw [insertCoord_apply_same]; unfold morseGrad2 morseGradVec A_p modelMorseVF mobiusSP
      have hnot : ¬ (k.1 < k.1) := lt_irrefl _
      have h1mx : 1 - y k ≠ 0 := by linarith
      change (2 * s_p * Real.exp T_big / (1 - y k) ^ 2) * (if k.1 < k.1 then -2 * y k else if k = k then 1 - (y k) ^ 2 else 2 * y k) =
        2 * if k.1 < k.1 then -(insertCoord k _ k) else (insertCoord k _ k)
      simp only [hnot, ↓reduceIte, insertCoord_apply_same]
      field_simp [h1mx]; ring
    · intro j
      rw [insertCoord_apply_succAbove]; unfold morseGrad2 morseGradVec A_p modelMorseVF
      change (expScale4 k (T_big / 2) (dropCoord k _)) j =
        2 * if (k.succAbove j).1 < k.1 then -(insertCoord k _ (k.succAbove j)) else (insertCoord k _ (k.succAbove j))
      rw [insertCoord_apply_succAbove]
      have hiff : (k.succAbove j).1 < k.1 ↔ j.1 < k.1 := by
        by_cases hlt : j.castSucc < k
        · rw [Fin.succAbove_of_castSucc_lt k j hlt]; rfl
        · rw [Fin.succAbove_of_le_castSucc k j (not_lt.mp hlt)]
          have hj : ¬ (j.1 < k.1) := hlt; change j.1 + 1 < k.1 ↔ j.1 < k.1; omega
      have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
      by_cases hj : j.1 < k.1
      · simp only [hiff.mpr hj, ↓reduceIte, expScale4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          projU4_apply, projV4_apply, hj]
        have hd1 : (dropCoord k (WithLp.toLp 2 fun i : Fin 5 =>
            if i.1 < k.1 then -2 * y i else if i = k then 1 - (y k) ^ 2 else 2 * y i)) j =
            -2 * y (k.succAbove j) := by
          change (if (k.succAbove j).1 < k.1 then -2 * y (k.succAbove j) else _) = _
          simp only [hiff.mpr hj, ↓reduceIte]
        rw [hd1]; change Real.exp (-2 * (T_big / 2)) * (-2 * y (k.succAbove j)) + Real.exp (2 * (T_big / 2)) * 0 =
          2 * -(Real.exp (-2 * (T_big / 2)) * y (k.succAbove j) + Real.exp (2 * (T_big / 2)) * 0); ring
      · simp only [mt hiff.mp hj, ↓reduceIte, expScale4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          projU4_apply, projV4_apply, hj]
        have hd1 : (dropCoord k (WithLp.toLp 2 fun i : Fin 5 =>
            if i.1 < k.1 then -2 * y i else if i = k then 1 - (y k) ^ 2 else 2 * y i)) j =
            2 * y (k.succAbove j) := by
          change (if (k.succAbove j).1 < k.1 then -2 * y (k.succAbove j) else if k.succAbove j = k then _ else 2 * y (k.succAbove j)) = _
          simp only [mt hiff.mp hj, hne, ↓reduceIte]
        rw [hd1]; change Real.exp (-2 * (T_big / 2)) * 0 + Real.exp (2 * (T_big / 2)) * (2 * y (k.succAbove j)) =
          2 * (Real.exp (-2 * (T_big / 2)) * 0 + Real.exp (2 * (T_big / 2)) * y (k.succAbove j)); ring
  have heq_fd : fderiv ℝ A_p y (chartVec ψ_ch X.toFun y) = fderiv ℝ A_p y (modelMorseVF k y) := by
    rw [← hch_chg, hfd_mm]
  rw [hAp_fd_val, hAp_fd_val] at heq_fd
  have hpair := (insertCoord k).injective heq_fd
  have hw_eq : dropCoord k (chartVec ψ_ch X.toFun y) = dropCoord k (modelMorseVF k y) := by
    have h1 := congrArg (expScale4 k (-T_big / 2)) (congrArg Prod.fst hpair)
    rw [expScale4_add, expScale4_add, show -T_big / 2 + T_big / 2 = 0 by ring, expScale4_zero, expScale4_zero] at h1
    exact h1
  have hs_eq : (chartVec ψ_ch X.toFun y) k = (modelMorseVF k y) k := by
    have h1 := congrArg Prod.snd hpair
    have hcd_ne : 2 * s_p * Real.exp T_big / (1 - y k) ^ 2 ≠ 0 :=
      div_ne_zero (by positivity) (pow_ne_zero 2 (by linarith))
    exact mul_left_cancel₀ hcd_ne h1
  rw [← insertCoord_dropCoord k (chartVec ψ_ch X.toFun y), ← insertCoord_dropCoord k (modelMorseVF k y), hw_eq, hs_eq]

/-- Helper for `exists_mobius_cancel_chart_5d`: verifies `chartVec ψ_ch X y = modelMorseVF k y` on Piece Q. -/
private lemma mobius_chartVec_piece_Q_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M}
    {k : Fin 5} {r_q s_q T_big : ℝ} (hsq : 0 < s_q)
    {φ_q ψ_ch : OpenPartialHomeomorph M Euc5}
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hψch_ma : ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    {y : Euc5} (hy_tgt : y ∈ ψ_ch.target) (hyk_gt : -1 < y k)
    (hAq_cb : insertCoord k (expScale4 k (-T_big / 2) (dropCoord k y), mobiusSQ s_q T_big (y k)) ∈
      Metric.closedBall (0 : Euc5) r_q)
    (hev_ψ : ∀ᶠ z in 𝓝 y, ψ_ch.symm z =
      φ_q.symm (insertCoord k (expScale4 k (-T_big / 2) (dropCoord k z), mobiusSQ s_q T_big (z k)))) :
    chartVec ψ_ch X.toFun y = modelMorseVF k y := by
  let A_q : Euc5 → Euc5 := fun z =>
    insertCoord k (expScale4 k (-T_big / 2) (dropCoord k z), mobiusSQ s_q T_big (z k))
  have hψy_eq : ψ_ch.symm y = φ_q.symm (A_q y) := hev_ψ.self_of_nhds
  have hψy_srcQ : ψ_ch.symm y ∈ φ_q.source := by rw [hψy_eq]; exact φ_q.map_target (hcb_q hAq_cb)
  have hch_chg := SmoothVectorField.chartVec_change X.toFun hψch_ma hφq_ma hy_tgt hψy_srcQ
  rw [hψy_eq, φ_q.right_inv (hcb_q hAq_cb), hφq_X _ hAq_cb] at hch_chg
  have hAq_cont : ContinuousAt A_q y := by
    have hpk_cont : ContinuousAt (fun z : Euc5 => z k) y :=
      (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous.continuousAt
    have hs_cont : ContinuousAt (fun z : Euc5 => mobiusSQ s_q T_big (z k)) y :=
      ContinuousAt.comp (g := mobiusSQ s_q T_big) (f := fun z : Euc5 => z k) (mobiusSQ_deriv hyk_gt).continuousAt hpk_cont
    exact (insertCoord k).continuous.continuousAt.comp
      (((contDiff_expScale4 k).continuous.continuousAt.comp (continuousAt_const.prodMk (dropCoord k).continuous.continuousAt)).prodMk
        hs_cont)
  have hev_Aq : (φ_q ∘ ψ_ch.symm) =ᶠ[𝓝 y] A_q := by
    filter_upwards [hev_ψ, hAq_cont.preimage_mem_nhds (φ_q.open_target.mem_nhds (hcb_q hAq_cb))] with z hz1 hz2
    change φ_q (ψ_ch.symm z) = A_q z; rw [hz1]; exact φ_q.right_inv hz2
  rw [hev_Aq.fderiv_eq] at hch_chg
  have hAq_fd_val : ∀ v : Euc5,
      fderiv ℝ A_q y v =
        insertCoord k (expScale4 k (-T_big / 2) (dropCoord k v),
          (-(2 * s_q * Real.exp T_big) / (1 + y k) ^ 2) * v k) := by
    let c_d : ℝ := -(2 * s_q * Real.exp T_big) / (1 + y k) ^ 2
    have hcd_ne : c_d ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by positivity)) (pow_ne_zero 2 (by linarith))
    let E_w : Euc4 ≃L[ℝ] Euc4 := expScale4CLE k (-T_big / 2)
    let L_s : ℝ ≃L[ℝ] ℝ := scaleRealCLE c_d hcd_ne
    let L_q : Euc5 ≃L[ℝ] Euc5 := ((insertCoord k).symm.trans (E_w.prodCongr L_s)).trans (insertCoord k)
    have h1 : HasFDerivAt (fun z : Euc5 => expScale4 k (-T_big / 2) (dropCoord k z))
        (E_w.toContinuousLinearMap.comp (dropCoord k)) y :=
      E_w.hasFDerivAt.comp y (dropCoord k).hasFDerivAt
    have h2 : HasFDerivAt (fun z : Euc5 => mobiusSQ s_q T_big (z k))
        (L_s.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ)) y := by
      have hd := (mobiusSQ_deriv (s_q := s_q) (T_big := T_big) hyk_gt).hasFDerivAt.comp y
        (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).hasFDerivAt
      have hclm : L_s.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ) =
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c_d).comp
            (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ) := by
        ext v; change c_d * v k = v k * c_d; ring
      rw [hclm]; exact hd
    have h3 := (insertCoord k).hasFDerivAt.comp y (h1.prodMk h2)
    have hclm : L_q.toContinuousLinearMap =
        (insertCoord k).toContinuousLinearMap.comp
          ((E_w.toContinuousLinearMap.comp (dropCoord k)).prod
            (L_s.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ))) := by
      ext v; rfl
    rw [← hclm] at h3
    intro v; change fderiv ℝ (⇑(insertCoord k) ∘ _) y v = _; rw [h3.fderiv]; rfl
  have hfd_mm : fderiv ℝ A_q y (modelMorseVF k y) = morseGrad2 (k.1 + 1) (A_q y) := by
    rw [hAq_fd_val]
    ext i; refine Fin.succAboveCases k ?_ ?_ i
    · rw [insertCoord_apply_same]; unfold morseGrad2 morseGradVec A_q modelMorseVF mobiusSQ
      have hnot : ¬ (k.1 < k.1) := lt_irrefl _
      have hlt : k.1 < k.1 + 1 := Nat.lt_succ_self _
      have h1px : 1 + y k ≠ 0 := by linarith
      change (-(2 * s_q * Real.exp T_big) / (1 + y k) ^ 2) * (if k.1 < k.1 then -2 * y k else if k = k then 1 - (y k) ^ 2 else 2 * y k) =
        2 * if k.1 < k.1 + 1 then -(insertCoord k _ k) else (insertCoord k _ k)
      simp only [hnot, hlt, ↓reduceIte, insertCoord_apply_same]
      field_simp [h1px]; ring
    · intro j
      rw [insertCoord_apply_succAbove]; unfold morseGrad2 morseGradVec A_q modelMorseVF
      change (expScale4 k (-T_big / 2) (dropCoord k _)) j =
        2 * if (k.succAbove j).1 < k.1 + 1 then -(insertCoord k _ (k.succAbove j)) else (insertCoord k _ (k.succAbove j))
      rw [insertCoord_apply_succAbove]
      have hiff1 : (k.succAbove j).1 < k.1 ↔ j.1 < k.1 := by
        by_cases hlt : j.castSucc < k
        · rw [Fin.succAbove_of_castSucc_lt k j hlt]; rfl
        · rw [Fin.succAbove_of_le_castSucc k j (not_lt.mp hlt)]
          have hj : ¬ (j.1 < k.1) := hlt; change j.1 + 1 < k.1 ↔ j.1 < k.1; omega
      have hiff2 : (k.succAbove j).1 < k.1 + 1 ↔ j.1 < k.1 := by
        by_cases hlt : j.castSucc < k
        · rw [Fin.succAbove_of_castSucc_lt k j hlt]; have hj : j.1 < k.1 := hlt; exact ⟨fun _ => hj, fun _ => by omega⟩
        · rw [Fin.succAbove_of_le_castSucc k j (not_lt.mp hlt)]
          have hj : ¬ (j.1 < k.1) := hlt; change j.1 + 1 < k.1 + 1 ↔ j.1 < k.1; omega
      have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
      by_cases hj : j.1 < k.1
      · simp only [hiff2.mpr hj, ↓reduceIte, expScale4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          projU4_apply, projV4_apply, hj]
        have hd1 : (dropCoord k (WithLp.toLp 2 fun i : Fin 5 =>
            if i.1 < k.1 then -2 * y i else if i = k then 1 - (y k) ^ 2 else 2 * y i)) j =
            -2 * y (k.succAbove j) := by
          change (if (k.succAbove j).1 < k.1 then -2 * y (k.succAbove j) else _) = _
          simp only [hiff1.mpr hj, ↓reduceIte]
        rw [hd1]; change Real.exp (-2 * (-T_big / 2)) * (-2 * y (k.succAbove j)) + Real.exp (2 * (-T_big / 2)) * 0 =
          2 * -(Real.exp (-2 * (-T_big / 2)) * y (k.succAbove j) + Real.exp (2 * (-T_big / 2)) * 0); ring
      · simp only [mt hiff2.mp hj, ↓reduceIte, expScale4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          projU4_apply, projV4_apply, hj]
        have hd1 : (dropCoord k (WithLp.toLp 2 fun i : Fin 5 =>
            if i.1 < k.1 then -2 * y i else if i = k then 1 - (y k) ^ 2 else 2 * y i)) j =
            2 * y (k.succAbove j) := by
          change (if (k.succAbove j).1 < k.1 then -2 * y (k.succAbove j) else if k.succAbove j = k then _ else 2 * y (k.succAbove j)) = _
          simp only [mt hiff1.mp hj, hne, ↓reduceIte]
        rw [hd1]; change Real.exp (-2 * (-T_big / 2)) * 0 + Real.exp (2 * (-T_big / 2)) * (2 * y (k.succAbove j)) =
          2 * (Real.exp (-2 * (-T_big / 2)) * 0 + Real.exp (2 * (-T_big / 2)) * y (k.succAbove j)); ring
  have heq_fd : fderiv ℝ A_q y (chartVec ψ_ch X.toFun y) = fderiv ℝ A_q y (modelMorseVF k y) := by
    rw [← hch_chg, hfd_mm]
  rw [hAq_fd_val, hAq_fd_val] at heq_fd
  have hpair := (insertCoord k).injective heq_fd
  have hw_eq : dropCoord k (chartVec ψ_ch X.toFun y) = dropCoord k (modelMorseVF k y) := by
    have h1 := congrArg (expScale4 k (T_big / 2)) (congrArg Prod.fst hpair)
    rw [expScale4_add, expScale4_add, show T_big / 2 + -T_big / 2 = 0 by ring, expScale4_zero, expScale4_zero] at h1
    exact h1
  have hs_eq : (chartVec ψ_ch X.toFun y) k = (modelMorseVF k y) k := by
    have h1 := congrArg Prod.snd hpair
    have hcd_ne : -(2 * s_q * Real.exp T_big) / (1 + y k) ^ 2 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (by positivity)) (pow_ne_zero 2 (by linarith))
    exact mul_left_cancel₀ hcd_ne h1
  rw [← insertCoord_dropCoord k (chartVec ψ_ch X.toFun y), ← insertCoord_dropCoord k (modelMorseVF k y), hw_eq, hs_eq]

/-- Helper for `exists_mobius_cancel_chart_5d`: verifies `chartVec ψ_ch X_cut y = modelMorseVF k y` on Piece Mid. -/
private lemma mobius_chartVec_piece_Mid_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X_cut : SmoothVectorField 5 M}
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {k : Fin 5} {s_p T_big : ℝ}
    {φ_p ψ_ch : OpenPartialHomeomorph M Euc5}
    (hψch_ma : ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {y : Euc5} (hy_tgt : y ∈ ψ_ch.target) (hyk_Ioo : y k ∈ Set.Ioo (-1 : ℝ) 1)
    (hev_ψ : ∀ᶠ z in 𝓝 y, z ∈ ψ_ch.target ∧ ψ_ch.symm z =
      Φ (mobiusTime T_big (z k))
        (φ_p.symm (insertCoord k (expScale4 k (T_big / 2 - mobiusTime T_big (z k)) (dropCoord k z), s_p)))) :
    chartVec ψ_ch X_cut.toFun y = modelMorseVF k y := by
  let u₀ : ℝ := mobiusTime T_big (y k) - T_big / 2
  let γ : ℝ → Euc5 := fun τ => insertCoord k (expScale4 k τ (dropCoord k y), Real.tanh (u₀ + τ))
  have htanh_u₀ : Real.tanh u₀ = y k := by
    have hpos : 0 < (1 + y k) / (1 - y k) := div_pos (by linarith [hyk_Ioo.1]) (by linarith [hyk_Ioo.2])
    have he2 : Real.exp (2 * u₀) = (1 + y k) / (1 - y k) := by
      have : 2 * u₀ = Real.log ((1 + y k) / (1 - y k)) := by dsimp [u₀, mobiusTime]; ring
      rw [this, Real.exp_log hpos]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have h1 : Real.exp u₀ * Real.exp u₀ = Real.exp (2 * u₀) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-u₀) * Real.exp u₀ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul : (Real.exp u₀ - Real.exp (-u₀)) / (Real.exp u₀ + Real.exp (-u₀)) =
        (Real.exp (2 * u₀) - 1) / (Real.exp (2 * u₀) + 1) := by
      rw [← mul_div_mul_right _ _ (Real.exp_pos u₀).ne', sub_mul, add_mul, h1, h2]
    rw [hmul, he2]
    field_simp [(show 1 - y k ≠ 0 by linarith [hyk_Ioo.2]), (show (1 + y k) / (1 - y k) + 1 ≠ 0 by positivity)]
    ring
  have hγ0 : γ 0 = y := by
    dsimp only [γ]; rw [expScale4_zero, add_zero, htanh_u₀, insertCoord_dropCoord]
  have hγ_deriv : HasDerivAt γ (modelMorseVF k y) 0 := by
    have hdu : HasDerivAt (fun τ => Real.exp (-2 * τ) • projU4 k (dropCoord k y)) ((-2 : ℝ) • projU4 k (dropCoord k y)) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_mul (-2 : ℝ)).exp).smul_const (projU4 k (dropCoord k y))).congr_deriv (by simp)
    have hdv : HasDerivAt (fun τ => Real.exp (2 * τ) • projV4 k (dropCoord k y)) ((2 : ℝ) • projV4 k (dropCoord k y)) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).exp).smul_const (projV4 k (dropCoord k y))).congr_deriv (by simp)
    have htanh_d : HasDerivAt (fun τ => Real.tanh (u₀ + τ)) (1 - (y k) ^ 2) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ => u₀ + τ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add u₀
      have he1 : HasDerivAt (fun τ : ℝ => Real.exp (u₀ + τ)) (Real.exp u₀) 0 := by
        simpa [add_zero] using hlin.exp
      have he2 : HasDerivAt (fun τ : ℝ => Real.exp (-(u₀ + τ))) (-Real.exp (-u₀)) 0 := by
        simpa [add_zero] using hlin.neg.exp
      have hs : HasDerivAt (fun τ : ℝ => Real.sinh (u₀ + τ)) (Real.cosh u₀) 0 := by
        have hfun : (fun τ : ℝ => Real.sinh (u₀ + τ)) = fun τ => (Real.exp (u₀ + τ) - Real.exp (-(u₀ + τ))) / 2 :=
          funext fun τ => Real.sinh_eq _
        rw [hfun, Real.cosh_eq]
        exact ((he1.sub he2).div_const 2).congr_deriv (by ring)
      have hc : HasDerivAt (fun τ : ℝ => Real.cosh (u₀ + τ)) (Real.sinh u₀) 0 := by
        have hfun : (fun τ : ℝ => Real.cosh (u₀ + τ)) = fun τ => (Real.exp (u₀ + τ) + Real.exp (-(u₀ + τ))) / 2 :=
          funext fun τ => Real.cosh_eq _
        rw [hfun, Real.sinh_eq]
        exact ((he1.add he2).div_const 2).congr_deriv (by ring)
      have h1 := hs.div hc (by rw [add_zero]; exact (Real.cosh_pos u₀).ne')
      have hfn : (fun τ => Real.tanh (u₀ + τ)) = fun τ => Real.sinh (u₀ + τ) / Real.cosh (u₀ + τ) :=
        funext fun τ => Real.tanh_eq_sinh_div_cosh _
      rw [hfn]
      refine h1.congr_deriv ?_
      rw [add_zero, ← htanh_u₀, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos u₀).ne']
    have hd := (insertCoord k).hasFDerivAt.comp_hasDerivAt 0 ((hdu.add hdv).prodMk htanh_d)
    refine hd.congr_deriv ?_
    ext i; refine Fin.succAboveCases k ?_ ?_ i
    · change (insertCoord k (_, _)) k = _; rw [insertCoord_apply_same]; unfold modelMorseVF
      have hnot : ¬ (k.1 < k.1) := lt_irrefl _
      change 1 - (y k) ^ 2 = if k.1 < k.1 then -2 * y k else if k = k then 1 - (y k) ^ 2 else 2 * y k
      simp only [hnot, ↓reduceIte]
    · intro j
      change (insertCoord k (_, _)) (k.succAbove j) = _; rw [insertCoord_apply_succAbove]; unfold modelMorseVF
      have hiff : (k.succAbove j).1 < k.1 ↔ j.1 < k.1 := by
        by_cases hlt : j.castSucc < k
        · rw [Fin.succAbove_of_castSucc_lt k j hlt]; rfl
        · rw [Fin.succAbove_of_le_castSucc k j (not_lt.mp hlt)]
          have hj : ¬ (j.1 < k.1) := hlt; change j.1 + 1 < k.1 ↔ j.1 < k.1; omega
      have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
      change (-2 : ℝ) * (projU4 k (dropCoord k y) j) + 2 * (projV4 k (dropCoord k y) j) =
        if (k.succAbove j).1 < k.1 then -2 * y (k.succAbove j) else if k.succAbove j = k then _ else 2 * y (k.succAbove j)
      by_cases hj : j.1 < k.1
      · simp only [hiff.mpr hj, projU4_apply, projV4_apply, hj, ↓reduceIte]; change -2 * y (k.succAbove j) + 2 * 0 = -2 * y (k.succAbove j); ring
      · simp only [mt hiff.mp hj, hne, projU4_apply, projV4_apply, hj, ↓reduceIte]; change -2 * 0 + 2 * y (k.succAbove j) = 2 * y (k.succAbove j); ring
  have hψy_mid := (hev_ψ.self_of_nhds).2
  have hev_γ : (fun τ => ψ_ch (Φ τ (ψ_ch.symm y))) =ᶠ[𝓝 (0 : ℝ)] γ := by
    have hpre : ∀ᶠ τ in 𝓝 (0 : ℝ), γ τ ∈ ψ_ch.target ∧ ψ_ch.symm (γ τ) =
        Φ (mobiusTime T_big (γ τ k))
          (φ_p.symm (insertCoord k (expScale4 k (T_big / 2 - mobiusTime T_big (γ τ k)) (dropCoord k (γ τ)), s_p))) := by
      have h1 := hγ_deriv.continuousAt.eventually (by rw [hγ0]; exact hev_ψ)
      exact h1
    filter_upwards [hpre] with τ hτ
    have hψ_mid_γ : ψ_ch.symm (γ τ) = Φ τ (ψ_ch.symm y) := by
      rw [hτ.2, hψy_mid]
      have ht_γ : mobiusTime T_big (γ τ k) = mobiusTime T_big (y k) + τ := by
        dsimp only [γ]; rw [insertCoord_apply_same]
        obtain ⟨_, _, _, hrat, _⟩ := tanh_ratio_identities (2 * (u₀ + τ))
        have h2 : (2 * (u₀ + τ)) / 2 = u₀ + τ := by ring
        rw [h2] at hrat
        dsimp only [mobiusTime]; rw [hrat, Real.log_exp]; dsimp only [u₀, mobiusTime]; ring
      rw [ht_γ]
      have hw_γ : expScale4 k (T_big / 2 - (mobiusTime T_big (y k) + τ)) (dropCoord k (γ τ)) =
          expScale4 k (T_big / 2 - mobiusTime T_big (y k)) (dropCoord k y) := by
        dsimp only [γ]; rw [dropCoord_insertCoord, expScale4_add]; congr 1; ring
      rw [hw_γ, add_comm (mobiusTime T_big (y k)) τ, ← hΦ_add]
    rw [← hψ_mid_γ, ψ_ch.right_inv hτ.1]
  have hd_flow : HasDerivAt (fun τ => ψ_ch (Φ τ (ψ_ch.symm y))) (chartVec ψ_ch X_cut.toFun y) 0 := by
    have hsrc : ψ_ch.symm y ∈ ψ_ch.source := ψ_ch.map_target hy_tgt
    have h1 := (hΦ_curve (ψ_ch.symm y)).2 0 trivial ψ_ch hψch_ma (by dsimp only; rw [hΦ0]; exact hsrc)
    dsimp only at h1; rwa [hΦ0, ψ_ch.right_inv hy_tgt] at h1
  exact (hd_flow.congr_of_eventuallyEq hev_γ.symm).unique hγ_deriv

private lemma dropCoord_single_eq_zero (k : Fin 5) (a : ℝ) :
    dropCoord k (EuclideanSpace.single k a) = 0 := by
  ext j; have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
  change (EuclideanSpace.single k a) (k.succAbove j) = 0; simp [EuclideanSpace.single, hne]

private lemma single_apply_self_euc5 (k : Fin 5) (a : ℝ) :
    (EuclideanSpace.single k a) k = a := by
  simp [EuclideanSpace.single]

set_option maxHeartbeats 800000 in
/-- **Part 3B — Exact Closed-Form 3-Piece Möbius Cancellation Chart (`exists_mobius_cancel_chart_5d`)**:
Given a straightened pair `(p, q)` with `chartVec φ_p X = morseGrad2 k` on `closedBall 0 r_p`,
`chartVec φ_q X = morseGrad2 (k + 1)` on `closedBall 0 r_q`, a global `C^∞` flow `Φ` agreeing with `X`
on an open `W₀ ⊆ M`, and an exact identity constant-time Poincaré map `Φ T_big (φ_p⁻¹(w, s_p)) = φ_q⁻¹(w, s_q)`
for `w ∈ ball 0 r_eq` (with `0 < X.lieDeriv F` along `γ_0`):
constructs a maximal-atlas chart `ψ_ch : OpenPartialHomeomorph M Euc5` on a box
`U_box = {y | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x}` such that:
1. `ψ_ch.symm '' U_box ⊆ W₀`,
2. `ψ_ch.symm (-e_k) = p` and `ψ_ch.symm (+e_k) = q`,
3. `ψ_ch.symm` equals the exact closed-form `ψ_p` near `x = -1` and `ψ_q` near `x = +1`, AND
4. **`chartVec ψ_ch X.toFun y = modelMorseVF k y` IDENTICALLY FOR EVERY `y ∈ U_box`!!** -/
theorem exists_mobius_cancel_chart_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut : SmoothVectorField 5 M}
    {W₀ : Set M} (hW₀_open : IsOpen W₀)
    (hXcut_eq : ∀ x ∈ W₀, X_cut.toFun x = X.toFun x)
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦ_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {k : Fin 5} {p q : M} {r_p r_q s_p s_q r_eq T_big : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 4)
    (hreq : 0 < r_eq) (hTbig : 0 < T_big)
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
    (hP_id : ∀ w ∈ Metric.ball (0 : Euc4) r_eq,
      (∀ t ∈ Set.Icc (0 : ℝ) T_big, Φ t (φ_p.symm (insertCoord k (w, s_p))) ∈ W₀) ∧
      Φ T_big (φ_p.symm (insertCoord k (w, s_p))) = φ_q.symm (insertCoord k (w, s_q)))
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T_big,
      0 < X.lieDeriv F (Φ t (φ_p.symm (insertCoord k (0, s_p))))) :
    ∃ (ψ_ch : OpenPartialHomeomorph M Euc5) (R_ch δ_x : ℝ),
      0 < R_ch ∧ 0 < δ_x ∧ δ_x < 1 / 4 ∧
      ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x} ∧
      ψ_ch.source ⊆ W₀ ∧
      ψ_ch.symm (EuclideanSpace.single k (-1 : ℝ)) = p ∧
      ψ_ch.symm (EuclideanSpace.single k (1 : ℝ)) = q ∧
      (∀ y ∈ ψ_ch.target, y k < -Real.tanh (T_big / 2) →
        ψ_ch.symm y = φ_p.symm (insertCoord k (expScale4 k (T_big / 2) (dropCoord k y), mobiusSP s_p T_big (y k)))) ∧
      (∀ y ∈ ψ_ch.target, Real.tanh (T_big / 2) < y k →
        ψ_ch.symm y = φ_q.symm (insertCoord k (expScale4 k (-T_big / 2) (dropCoord k y), mobiusSQ s_q T_big (y k)))) ∧
      (∀ y ∈ ψ_ch.target, chartVec ψ_ch X.toFun y = modelMorseVF k y) := by
  classical
  have hφp_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ_p φ_p.source := contMDiffOn_of_mem_maximalAtlas hφp_ma
  have hφps_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ_p.symm φ_p.target := contMDiffOn_symm_of_mem_maximalAtlas hφp_ma
  have hφq_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ_q φ_q.source := contMDiffOn_of_mem_maximalAtlas hφq_ma
  have hφqs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ_q.symm φ_q.target := contMDiffOn_symm_of_mem_maximalAtlas hφq_ma
  let x_q : ℝ := Real.tanh (T_big / 2)
  let x_p : ℝ := -Real.tanh (T_big / 2)
  obtain ⟨⟨hxp_lo, hxp_hi⟩, ⟨hxq_lo, hxq_hi⟩, hrat_p, hrat_q, hrat_qi⟩ := tanh_ratio_identities T_big
  have hxq_pos : 0 < x_q := by
    dsimp only [x_q]; rw [Real.tanh_eq_sinh_div_cosh]
    have hsinh : 0 < Real.sinh (T_big / 2) := by
      rw [Real.sinh_eq]
      have : Real.exp (-(T_big / 2)) < Real.exp (T_big / 2) := Real.exp_lt_exp.mpr (by linarith)
      linarith
    exact div_pos hsinh (Real.cosh_pos _)
  have hxp_lt_xq : x_p < x_q := by dsimp [x_p]; linarith
  have htMob_p : mobiusTime T_big x_p = 0 := by
    dsimp only [mobiusTime]; rw [hrat_p, Real.log_exp]; ring
  have htMob_q : mobiusTime T_big x_q = T_big := by
    dsimp only [mobiusTime]; rw [hrat_q, Real.log_exp]; ring
  have hsP_p : mobiusSP s_p T_big x_p = s_p := by
    dsimp only [mobiusSP]; rw [hrat_p, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hsQ_q : mobiusSQ s_q T_big x_q = s_q := by
    dsimp only [mobiusSQ]; rw [hrat_qi, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  -- Choose `δ_x ∈ (0, 1/4)` small so `|mobiusSP| < s_p` on `[-(1+δ_x), -1]` and `|mobiusSQ| < s_q` on `[1, 1+δ_x]`!
  let δ_x : ℝ := min (min (1 / 8 : ℝ) (Real.exp (-T_big) / 2))
    (min (r_p / (8 * s_p * Real.exp T_big)) (r_q / (8 * s_q * Real.exp T_big)))
  have hδx_pos : 0 < δ_x := lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  have hδx_lt : δ_x < 1 / 4 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hδx_exp : δ_x ≤ Real.exp (-T_big) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  -- Choose overlap width `ε_x > 0` small enough so `x_p + 2ε_x < x_q - 2ε_x`, `-1 < x_p - 2ε_x`, `x_q + 2ε_x < 1`,
  -- AND `|mobiusTime T_big x| < 1/8` near `x_p` and `|mobiusTime T_big x - T_big| < 1/8` near `x_q`!
  have hεx_ex : ∃ ε_x : ℝ, 0 < ε_x ∧
      -1 < x_p - 2 * ε_x ∧ x_p + 2 * ε_x < x_q - 2 * ε_x ∧ x_q + 2 * ε_x < 1 ∧
      (∀ x ∈ Set.Icc (x_p - 2 * ε_x) (x_p + 2 * ε_x), |mobiusTime T_big x| < 1 / 8 ∧ |mobiusSP s_p T_big x| < r_p / 3) ∧
      (∀ x ∈ Set.Icc (x_q - 2 * ε_x) (x_q + 2 * ε_x), |mobiusTime T_big x - T_big| < 1 / 8 ∧ |mobiusSQ s_q T_big x| < r_q / 3) := by
    have ht_cont_p : ContinuousAt (mobiusTime T_big) x_p := (mobiusTime_deriv ⟨hxp_lo, hxp_hi⟩).continuousAt
    have ht_cont_q : ContinuousAt (mobiusTime T_big) x_q := (mobiusTime_deriv ⟨hxq_lo, hxq_hi⟩).continuousAt
    have hsp_cont : ContinuousAt (mobiusSP s_p T_big) x_p := (mobiusSP_deriv hxp_hi).continuousAt
    have hsq_cont : ContinuousAt (mobiusSQ s_q T_big) x_q := (mobiusSQ_deriv hxq_lo).continuousAt
    have hp_ev : ∀ᶠ x in 𝓝 x_p, |mobiusTime T_big x| < 1 / 8 ∧ |mobiusSP s_p T_big x| < r_p / 3 := by
      refine (ht_cont_p.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 8))).and
        (hsp_cont.eventually (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < r_p / 3 - s_p))) |>.mono fun x hx => ?_
      rw [Real.dist_eq, Real.dist_eq, htMob_p, sub_zero, hsP_p] at hx
      exact ⟨hx.1, by rw [abs_lt]; exact ⟨by linarith [(abs_lt.mp hx.2).1], by linarith [(abs_lt.mp hx.2).2]⟩⟩
    have hq_ev : ∀ᶠ x in 𝓝 x_q, |mobiusTime T_big x - T_big| < 1 / 8 ∧ |mobiusSQ s_q T_big x| < r_q / 3 := by
      refine (ht_cont_q.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 8))).and
        (hsq_cont.eventually (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < r_q / 3 - s_q))) |>.mono fun x hx => ?_
      rw [Real.dist_eq, Real.dist_eq, htMob_q, hsQ_q] at hx
      exact ⟨hx.1, by rw [abs_lt]; exact ⟨by linarith [(abs_lt.mp hx.2).1], by linarith [(abs_lt.mp hx.2).2]⟩⟩
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhds_iff.mp hp_ev
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp hq_ev
    let ε_x := min (min ((1 + x_p) / 4) ((x_q - x_p) / 8)) (min (δ₁ / 4) (δ₂ / 4))
    have hεx_pos : 0 < ε_x := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by positivity) (by positivity))
    have h1 : ε_x ≤ (1 + x_p) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : ε_x ≤ (x_q - x_p) / 8 := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : ε_x ≤ δ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : ε_x ≤ δ₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hxq_sym : 1 - x_q = 1 + x_p := by dsimp [x_p]; ring
    refine ⟨ε_x, hεx_pos, by linarith, by linarith, by linarith, ?_, ?_⟩
    · intro x hx; apply hsub₁; rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro x hx; apply hsub₂; rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ε_x, hεx_pos, hxp_m1, hxp_xq_gap, hxq_p1, hband_p, hband_q⟩ := hεx_ex
  -- Bound `|mobiusSP|` on `[-(1 + δ_x), x_p + 2ε_x]` and `|mobiusSQ|` on `[x_q - 2ε_x, 1 + δ_x]`!
  have hsP_bd : ∀ x ∈ Set.Icc (-(1 + δ_x)) (x_p + 2 * ε_x), |mobiusSP s_p T_big x| < r_p / 3 := by
    intro x hx
    by_cases hxp_le : x_p - 2 * ε_x ≤ x
    · exact (hband_p x ⟨hxp_le, hx.2⟩).2
    · push Not at hxp_le
      have hx_le_xp : x ≤ x_p := by linarith
      dsimp only [mobiusSP]
      have h1mx_pos : 0 < 1 - x := by linarith [hxp_hi]
      by_cases hneg : -1 ≤ x
      · have hmon : (1 + x) / (1 - x) ≤ (1 + x_p) / (1 - x_p) := by
          rw [div_le_div_iff₀ h1mx_pos (by linarith [hxp_hi])]; nlinarith only [hx_le_xp]
        have hnn : 0 ≤ (1 + x) / (1 - x) := div_nonneg (by linarith) h1mx_pos.le
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hsp.le (Real.exp_pos _).le) hnn)]
        calc s_p * Real.exp T_big * ((1 + x) / (1 - x))
            ≤ s_p * Real.exp T_big * ((1 + x_p) / (1 - x_p)) := mul_le_mul_of_nonneg_left hmon (by positivity)
          _ = s_p := hsP_p
          _ < r_p / 3 := by linarith
      · push Not at hneg
        have h1px_neg : 1 + x < 0 := by linarith
        have h1mx_ge2 : 2 ≤ 1 - x := by linarith
        have habs : |(1 + x) / (1 - x)| ≤ δ_x / 2 := by
          rw [abs_div, abs_of_neg h1px_neg, abs_of_pos h1mx_pos]
          rw [div_le_div_iff₀ h1mx_pos (by norm_num)]; nlinarith only [hx.1, h1mx_ge2, hδx_pos]
        rw [abs_mul, abs_of_pos (mul_pos hsp (Real.exp_pos T_big))]
        have hδ_le : δ_x ≤ r_p / (8 * s_p * Real.exp T_big) := (min_le_right _ _).trans (min_le_left _ _)
        calc s_p * Real.exp T_big * |(1 + x) / (1 - x)|
            ≤ s_p * Real.exp T_big * (δ_x / 2) := mul_le_mul_of_nonneg_left habs (by positivity)
          _ ≤ s_p * Real.exp T_big * ((r_p / (8 * s_p * Real.exp T_big)) / 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = r_p / 16 := by field_simp [hsp.ne', (Real.exp_pos T_big).ne']; ring
          _ < r_p / 3 := by linarith
  have hsQ_bd : ∀ x ∈ Set.Icc (x_q - 2 * ε_x) (1 + δ_x), |mobiusSQ s_q T_big x| < r_q / 3 := by
    intro x hx
    by_cases hxq_ge : x ≤ x_q + 2 * ε_x
    · exact (hband_q x ⟨hx.1, hxq_ge⟩).2
    · push Not at hxq_ge
      have hxq_le_x : x_q ≤ x := by linarith
      dsimp only [mobiusSQ]
      have h1px_pos : 0 < 1 + x := by linarith [hxq_lo]
      by_cases hle1 : x ≤ 1
      · have hmon : (1 - x) / (1 + x) ≤ (1 - x_q) / (1 + x_q) := by
          rw [div_le_div_iff₀ h1px_pos (by linarith [hxq_lo])]; nlinarith only [hxq_le_x]
        have hnn : 0 ≤ (1 - x) / (1 + x) := div_nonneg (by linarith) h1px_pos.le
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hsq.le (Real.exp_pos _).le) hnn)]
        calc s_q * Real.exp T_big * ((1 - x) / (1 + x))
            ≤ s_q * Real.exp T_big * ((1 - x_q) / (1 + x_q)) := mul_le_mul_of_nonneg_left hmon (by positivity)
          _ = s_q := hsQ_q
          _ < r_q / 3 := by linarith
      · push Not at hle1
        have h1mx_neg : 1 - x < 0 := by linarith
        have h1px_ge2 : 2 ≤ 1 + x := by linarith
        have habs : |(1 - x) / (1 + x)| ≤ δ_x / 2 := by
          rw [abs_div, abs_of_neg h1mx_neg, abs_of_pos h1px_pos]
          rw [div_le_div_iff₀ h1px_pos (by norm_num)]; nlinarith only [hx.2, h1px_ge2, hδx_pos]
        rw [abs_mul, abs_of_pos (mul_pos hsq (Real.exp_pos T_big))]
        have hδ_le : δ_x ≤ r_q / (8 * s_q * Real.exp T_big) := (min_le_right _ _).trans (min_le_right _ _)
        calc s_q * Real.exp T_big * |(1 - x) / (1 + x)|
            ≤ s_q * Real.exp T_big * (δ_x / 2) := mul_le_mul_of_nonneg_left habs (by positivity)
          _ ≤ s_q * Real.exp T_big * ((r_q / (8 * s_q * Real.exp T_big)) / 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = r_q / 16 := by field_simp [hsq.ne', (Real.exp_pos T_big).ne']; ring
          _ < r_q / 3 := by linarith
  -- Choose `R_base > 0` small enough so all scaled `w` vectors fit strictly inside `ball 0 (min r_eq (min (r_p/6) (r_q/6)))`!
  let M_exp : ℝ := Real.exp (2 * T_big + 2)
  have hMexp_pos : 0 < M_exp := Real.exp_pos _
  let R_base : ℝ := min r_eq (min (r_p / 6) (r_q / 6)) / (2 * M_exp)
  have hRbase_pos : 0 < R_base := by positivity
  -- Define the 3 closed-form pieces `ψ_p`, `ψ_mid`, `ψ_q` and glued `ψ`!
  let ψ_p : Euc5 → M := fun y =>
    φ_p.symm (insertCoord k (expScale4 k (T_big / 2) (dropCoord k y), mobiusSP s_p T_big (y k)))
  let ψ_q : Euc5 → M := fun y =>
    φ_q.symm (insertCoord k (expScale4 k (-T_big / 2) (dropCoord k y), mobiusSQ s_q T_big (y k)))
  let ψ_mid : Euc5 → M := fun y =>
    Φ (mobiusTime T_big (y k))
      (φ_p.symm (insertCoord k (expScale4 k (T_big / 2 - mobiusTime T_big (y k)) (dropCoord k y), s_p)))
  let ψ : Euc5 → M := fun y =>
    if y k < x_p then ψ_p y else if y k ≤ x_q then ψ_mid y else ψ_q y
  -- Helper: norm bounds for `expScale4` when `‖w‖ < R_base` and `|t| ≤ T_big + 1`!
  have hexp_small : ∀ (t : ℝ) (w : Euc4), |t| ≤ T_big + 1 → ‖w‖ < R_base →
      ‖expScale4 k t w‖ < min r_eq (min (r_p / 6) (r_q / 6)) / 2 := by
    intro t w ht hw
    have he_le : Real.exp (2 * |t|) ≤ M_exp := Real.exp_le_exp.mpr (by linarith)
    calc ‖expScale4 k t w‖ ≤ Real.exp (2 * |t|) * ‖w‖ := norm_expScale4_le k t w
      _ ≤ M_exp * ‖w‖ := mul_le_mul_of_nonneg_right he_le (norm_nonneg w)
      _ < M_exp * R_base := mul_lt_mul_of_pos_left hw hMexp_pos
      _ = min r_eq (min (r_p / 6) (r_q / 6)) / 2 := by
            dsimp only [R_base]; field_simp [hMexp_pos.ne']
  -- Overlap Lemma 1: `ψ_mid y = ψ_p y` whenever `‖dropCoord k y‖ < R_base` and `y k ∈ [x_p - 2ε_x, x_p + 2ε_x]`!
  have hoverlap_p : ∀ y : Euc5, ‖dropCoord k y‖ < R_base →
      y k ∈ Set.Icc (x_p - 2 * ε_x) (x_p + 2 * ε_x) → ψ_mid y = ψ_p y := by
    intro y hw hx
    let t_y : ℝ := mobiusTime T_big (y k)
    let w_p : Euc4 := expScale4 k (T_big / 2 - t_y) (dropCoord k y)
    have hty_bd : |t_y| < 1 / 8 := (hband_p (y k) hx).1
    have hty_abs : |T_big / 2 - t_y| ≤ T_big + 1 := by
      rw [abs_lt] at hty_bd; rw [abs_le]; constructor <;> linarith
    have hwp_lt : ‖w_p‖ < r_p / 12 :=
      lt_of_lt_of_le (hexp_small _ _ hty_abs hw) (by
        have h1 := (min_le_right r_eq (min (r_p / 6) (r_q / 6))).trans (min_le_left _ _); linarith)
    have huniq := flow_morseGrad2_p_eq_5d hXcut_eq hΦ0 hΦ_curve hsp hsp_lt hφp_ma hcb_p hφp_W₀ hφp_X hwp_lt
      (by linarith : |t_y| < 1 / 4)
    have hEq_sp : s_p * Real.exp (2 * t_y) = mobiusSP s_p T_big (y k) :=
      (mobiusSP_eq_exp_mobiusTime ⟨by linarith [hx.1], by linarith [hx.2]⟩).symm
    have hEq_w : expScale4 k t_y w_p = expScale4 k (T_big / 2) (dropCoord k y) := by
      dsimp only [w_p]; rw [expScale4_add]; congr 1; ring
    dsimp only [ψ_mid, ψ_p]
    rw [show Φ (mobiusTime T_big (y k)) (φ_p.symm (insertCoord k (expScale4 k (T_big / 2 - mobiusTime T_big (y k)) (dropCoord k y), s_p))) =
      φ_p.symm (insertCoord k (expScale4 k t_y w_p, s_p * Real.exp (2 * t_y))) from huniq, hEq_w, hEq_sp]
  -- Overlap Lemma 2: `ψ_mid y = ψ_q y` whenever `‖dropCoord k y‖ < R_base` and `y k ∈ [x_q - 2ε_x, x_q + 2ε_x]`!
  have hoverlap_q : ∀ y : Euc5, ‖dropCoord k y‖ < R_base →
      y k ∈ Set.Icc (x_q - 2 * ε_x) (x_q + 2 * ε_x) → ψ_mid y = ψ_q y := by
    intro y hw hx
    let t_y : ℝ := mobiusTime T_big (y k)
    let τ_y : ℝ := t_y - T_big
    let w_p : Euc4 := expScale4 k (T_big / 2 - t_y) (dropCoord k y)
    have hτy_bd : |τ_y| < 1 / 8 := (hband_q (y k) hx).1
    have hty_abs : |T_big / 2 - t_y| ≤ T_big + 1 := by
      have : T_big / 2 - t_y = -(T_big / 2) - τ_y := by dsimp [τ_y]; ring
      rw [this, abs_le]; rw [abs_lt] at hτy_bd; constructor <;> linarith
    have hwp_small := hexp_small _ _ hty_abs hw
    have hwp_req : w_p ∈ Metric.ball (0 : Euc4) r_eq := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hwp_small (by have := min_le_left r_eq (min (r_p / 6) (r_q / 6)); linarith)
    have hwp_rq : ‖w_p‖ < r_q / 12 :=
      lt_of_lt_of_le hwp_small (by
        have h1 := (min_le_right r_eq (min (r_p / 6) (r_q / 6))).trans (min_le_right _ _); linarith)
    have hΦ_T : Φ T_big (φ_p.symm (insertCoord k (w_p, s_p))) = φ_q.symm (insertCoord k (w_p, s_q)) :=
      (hP_id w_p hwp_req).2
    have huniq := flow_morseGrad2_q_eq_5d hXcut_eq hΦ0 hΦ_curve hsq hsq_lt hφq_ma hcb_q hφq_W₀ hφq_X
      hwp_rq (lt_trans hτy_bd (by norm_num))
    have hEq_sq : s_q * Real.exp (-2 * τ_y) = mobiusSQ s_q T_big (y k) :=
      (mobiusSQ_eq_exp_mobiusTime ⟨by linarith [hx.1], by linarith [hx.2]⟩).symm
    have hEq_w : expScale4 k τ_y w_p = expScale4 k (-T_big / 2) (dropCoord k y) := by
      dsimp only [w_p, τ_y]; rw [expScale4_add]; congr 1; ring
    dsimp only [ψ_mid, ψ_q]
    have hstep : Φ t_y (φ_p.symm (insertCoord k (w_p, s_p))) = Φ τ_y (φ_q.symm (insertCoord k (w_p, s_q))) := by
      rw [← hΦ_T, hΦ_add]; congr 1; dsimp [τ_y]; ring
    change Φ t_y (φ_p.symm (insertCoord k (w_p, s_p))) = _
    rw [hstep, huniq, hEq_w, hEq_sq]
  -- Local agreement of `ψ` with `ψ_p`, `ψ_mid`, `ψ_q` on the 3 open bands covering `U_base`!
  let U_base : Set Euc5 := {y : Euc5 | ‖dropCoord k y‖ < R_base ∧ |y k| < 1 + δ_x}
  have hUbase_open : IsOpen U_base :=
    (isOpen_lt (continuous_norm.comp (dropCoord k).continuous) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const)
  have hψ_eq_p : ∀ y ∈ U_base, y k < x_p + 2 * ε_x → ψ y = ψ_p y := by
    intro y hy hlt; dsimp only [ψ]
    by_cases h1 : y k < x_p
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      have h2 : y k ≤ x_q := by linarith
      simp only [h2, ↓reduceIte]
      exact hoverlap_p y hy.1 ⟨by linarith [not_lt.mp h1], hlt.le⟩
  have hψ_eq_q : ∀ y ∈ U_base, x_q - 2 * ε_x < y k → ψ y = ψ_q y := by
    intro y hy hgt; dsimp only [ψ]
    have h1 : ¬ (y k < x_p) := by linarith
    simp only [h1, ↓reduceIte]
    by_cases h2 : y k ≤ x_q
    · simp only [h2, ↓reduceIte]
      exact hoverlap_q y hy.1 ⟨hgt.le, by linarith⟩
    · simp only [h2, ↓reduceIte]
  have hψ_eq_mid : ∀ y ∈ U_base, y k ∈ Set.Ioo (x_p - 2 * ε_x) (x_q + 2 * ε_x) → ψ y = ψ_mid y := by
    intro y hy hmid; dsimp only [ψ]
    by_cases h1 : y k < x_p
    · simp only [h1, ↓reduceIte]
      exact (hoverlap_p y hy.1 ⟨hmid.1.le, by linarith⟩).symm
    · simp only [h1, ↓reduceIte]
      by_cases h2 : y k ≤ x_q
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        exact (hoverlap_q y hy.1 ⟨by linarith [not_le.mp h2], hmid.2.le⟩).symm
  -- Helper: `ψ` is `C^∞` AND a local diffeomorphism (with invertible `fderiv` in a chart!) at EVERY `y ∈ U_base`!
  have hψ_sm_imm : ∀ y ∈ U_base,
      ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ψ y ∧
      ∃ (e : OpenPartialHomeomorph M Euc5) (L : Euc5 ≃L[ℝ] Euc5),
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧ ψ y ∈ e.source ∧
        HasFDerivAt (e ∘ ψ) L.toContinuousLinearMap y := by
    intro y hy
    by_cases h_p : y k < x_p + ε_x
    · -- Region P: `ψ =ᶠ[𝓝 y] ψ_p`!
      have hopenP : IsOpen (U_base ∩ {z : Euc5 | z k < x_p + 2 * ε_x}) :=
        hUbase_open.inter (isOpen_lt (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous continuous_const)
      have hev : ψ =ᶠ[𝓝 y] ψ_p :=
        Filter.eventually_of_mem (hopenP.mem_nhds ⟨hy, by change y k < _; linarith⟩) fun z hz => hψ_eq_p z hz.1 hz.2
      -- Coordinate formula `A_p z := insertCoord k (expScale4 k (T_big/2) (dropCoord k z), mobiusSP s_p T_big (z k))`!
      let A_p : Euc5 → Euc5 := fun z =>
        insertCoord k (expScale4 k (T_big / 2) (dropCoord k z), mobiusSP s_p T_big (z k))
      have hAp_ball : A_p y ∈ Metric.ball (0 : Euc5) (r_p / 2) := by
        have hw1 : ‖expScale4 k (T_big / 2) (dropCoord k y)‖ < r_p / 12 :=
          lt_of_lt_of_le (hexp_small _ _ (by rw [abs_of_pos (half_pos hTbig)]; linarith) hy.1)
            (by have h := (min_le_right r_eq (min (r_p / 6) (r_q / 6))).trans (min_le_left _ _); linarith)
        have hs1 : |mobiusSP s_p T_big (y k)| < r_p / 3 :=
          hsP_bd (y k) ⟨by linarith [(abs_lt.mp hy.2).1], by linarith⟩
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖A_p y‖ ≤ ‖expScale4 k (T_big / 2) (dropCoord k y)‖ + |mobiusSP s_p T_big (y k)| := norm_insertCoord_le k _ _
          _ < r_p / 2 := by linarith
      have hAp_tgt : A_p y ∈ φ_p.target := hcb_p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hAp_ball))
      have hAp_cd : ContDiffAt ℝ ∞ A_p y := by
        have hxk_lt : y k < 1 := by linarith [hxp_xq_gap, hxq_p1]
        have hs_cd : ContDiffAt ℝ ∞ (mobiusSP s_p T_big) (y k) := by
          unfold mobiusSP
          exact contDiffAt_const.mul
            ((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) (by dsimp; linarith))
        have hw_cd : ContDiffAt ℝ ∞ (fun z : Euc5 => expScale4 k (T_big / 2) (dropCoord k z)) y :=
          (contDiff_expScale4 k).contDiffAt.comp y (contDiffAt_const.prodMk (dropCoord k).contDiff.contDiffAt)
        have hpk_cd : ContDiffAt ℝ ∞ (fun z : Euc5 => z k) y :=
          (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).contDiff.contDiffAt
        have hs_comp : ContDiffAt ℝ ∞ (fun z : Euc5 => mobiusSP s_p T_big (z k)) y :=
          ContDiffAt.comp (g := mobiusSP s_p T_big) (f := fun z : Euc5 => z k) y hs_cd hpk_cd
        exact (insertCoord k).contDiff.contDiffAt.comp y (hw_cd.prodMk hs_comp)
      have hψp_cd : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ψ_p y :=
        (hφps_sm.contMDiffAt (φ_p.open_target.mem_nhds hAp_tgt)).comp y hAp_cd.contMDiffAt
      -- Build explicit `CLE` for `fderiv A_p y`!
      have hxk_lt : y k < 1 := by linarith [hxp_xq_gap, hxq_p1]
      let c_d : ℝ := 2 * s_p * Real.exp T_big / (1 - y k) ^ 2
      have hcd_pos : 0 < c_d := by dsimp [c_d]; positivity
      let E_w : Euc4 ≃L[ℝ] Euc4 := expScale4CLE k (T_big / 2)
      let L_s : ℝ ≃L[ℝ] ℝ := scaleRealCLE c_d hcd_pos.ne'
      let L_p : Euc5 ≃L[ℝ] Euc5 := ((insertCoord k).symm.trans (E_w.prodCongr L_s)).trans (insertCoord k)
      have hAp_fd : HasFDerivAt A_p L_p.toContinuousLinearMap y := by
        have h1 : HasFDerivAt (fun z : Euc5 => expScale4 k (T_big / 2) (dropCoord k z))
            (E_w.toContinuousLinearMap.comp (dropCoord k)) y :=
          E_w.hasFDerivAt.comp y (dropCoord k).hasFDerivAt
        have h2 : HasFDerivAt (fun z : Euc5 => mobiusSP s_p T_big (z k))
            (L_s.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ)) y := by
          have hd := (mobiusSP_deriv (s_p := s_p) (T_big := T_big) hxk_lt).hasFDerivAt.comp y
            (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).hasFDerivAt
          have hclm : L_s.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ) =
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * s_p * Real.exp T_big / (1 - y k) ^ 2)).comp
                (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ) := by
            ext v; change c_d * v k = v k * c_d; ring
          rw [hclm]; exact hd
        have h3 := (insertCoord k).hasFDerivAt.comp y (h1.prodMk h2)
        have hclm : L_p.toContinuousLinearMap =
            (insertCoord k).toContinuousLinearMap.comp
              ((E_w.toContinuousLinearMap.comp (dropCoord k)).prod
                (L_s.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ))) := by
          ext v; rfl
        rw [hclm]; exact h3
      have hφp_comp : (φ_p ∘ ψ) =ᶠ[𝓝 y] A_p := by
        filter_upwards [hev, hAp_cd.continuousAt.preimage_mem_nhds (φ_p.open_target.mem_nhds hAp_tgt)] with z hz1 hz2
        change φ_p (ψ z) = A_p z; rw [hz1]; exact φ_p.right_inv hz2
      refine ⟨hψp_cd.congr_of_eventuallyEq hev, φ_p, L_p, hφp_ma, ?_, hAp_fd.congr_of_eventuallyEq hφp_comp⟩
      rw [hev.eq_of_nhds]; exact φ_p.map_target hAp_tgt
    · by_cases h_q : x_q - ε_x < y k
      · -- Region Q: `ψ =ᶠ[𝓝 y] ψ_q`!
        have hopenQ : IsOpen (U_base ∩ {z : Euc5 | x_q - 2 * ε_x < z k}) :=
          hUbase_open.inter (isOpen_lt continuous_const (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous)
        have hev : ψ =ᶠ[𝓝 y] ψ_q :=
          Filter.eventually_of_mem (hopenQ.mem_nhds ⟨hy, by change _ < y k; linarith⟩) fun z hz => hψ_eq_q z hz.1 hz.2
        let A_q : Euc5 → Euc5 := fun z =>
          insertCoord k (expScale4 k (-T_big / 2) (dropCoord k z), mobiusSQ s_q T_big (z k))
        have hAq_ball : A_q y ∈ Metric.ball (0 : Euc5) (r_q / 2) := by
          have hw1 : ‖expScale4 k (-T_big / 2) (dropCoord k y)‖ < r_q / 12 :=
            lt_of_lt_of_le (hexp_small _ _ (by rw [abs_of_neg (by linarith)]; linarith) hy.1)
              (by have h := (min_le_right r_eq (min (r_p / 6) (r_q / 6))).trans (min_le_right _ _); linarith)
          have hs1 : |mobiusSQ s_q T_big (y k)| < r_q / 3 :=
            hsQ_bd (y k) ⟨by linarith, by linarith [(abs_lt.mp hy.2).2]⟩
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖A_q y‖ ≤ ‖expScale4 k (-T_big / 2) (dropCoord k y)‖ + |mobiusSQ s_q T_big (y k)| := norm_insertCoord_le k _ _
            _ < r_q / 2 := by linarith
        have hAq_tgt : A_q y ∈ φ_q.target := hcb_q (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hAq_ball))
        have hxk_gt : -1 < y k := by linarith [hxp_m1, hxp_xq_gap]
        have hAq_cd : ContDiffAt ℝ ∞ A_q y := by
          have hs_cd : ContDiffAt ℝ ∞ (mobiusSQ s_q T_big) (y k) := by
            unfold mobiusSQ
            exact contDiffAt_const.mul
              ((contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) (by dsimp; linarith))
          have hw_cd : ContDiffAt ℝ ∞ (fun z : Euc5 => expScale4 k (-T_big / 2) (dropCoord k z)) y :=
            (contDiff_expScale4 k).contDiffAt.comp y (contDiffAt_const.prodMk (dropCoord k).contDiff.contDiffAt)
          have hpk_cd : ContDiffAt ℝ ∞ (fun z : Euc5 => z k) y :=
            (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).contDiff.contDiffAt
          have hs_comp : ContDiffAt ℝ ∞ (fun z : Euc5 => mobiusSQ s_q T_big (z k)) y :=
            ContDiffAt.comp (g := mobiusSQ s_q T_big) (f := fun z : Euc5 => z k) y hs_cd hpk_cd
          exact (insertCoord k).contDiff.contDiffAt.comp y (hw_cd.prodMk hs_comp)
        have hψq_cd : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ψ_q y :=
          (hφqs_sm.contMDiffAt (φ_q.open_target.mem_nhds hAq_tgt)).comp y hAq_cd.contMDiffAt
        let c_d : ℝ := -(2 * s_q * Real.exp T_big) / (1 + y k) ^ 2
        have hcd_ne : c_d ≠ 0 := by dsimp [c_d]; exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (pow_ne_zero 2 (by linarith))
        let E_w : Euc4 ≃L[ℝ] Euc4 := expScale4CLE k (-T_big / 2)
        let L_s : ℝ ≃L[ℝ] ℝ := scaleRealCLE c_d hcd_ne
        let L_q : Euc5 ≃L[ℝ] Euc5 := ((insertCoord k).symm.trans (E_w.prodCongr L_s)).trans (insertCoord k)
        have hAq_fd : HasFDerivAt A_q L_q.toContinuousLinearMap y := by
          have h1 : HasFDerivAt (fun z : Euc5 => expScale4 k (-T_big / 2) (dropCoord k z))
              (E_w.toContinuousLinearMap.comp (dropCoord k)) y :=
            E_w.hasFDerivAt.comp y (dropCoord k).hasFDerivAt
          have h2 : HasFDerivAt (fun z : Euc5 => mobiusSQ s_q T_big (z k))
              (L_s.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ)) y := by
            have hd := (mobiusSQ_deriv (s_q := s_q) (T_big := T_big) hxk_gt).hasFDerivAt.comp y
              (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).hasFDerivAt
            have hclm : L_s.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ) =
                (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(2 * s_q * Real.exp T_big) / (1 + y k) ^ 2)).comp
                  (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ) := by
              ext v; change c_d * v k = v k * c_d; ring
            rw [hclm]; exact hd
          have h3 := (insertCoord k).hasFDerivAt.comp y (h1.prodMk h2)
          have hclm : L_q.toContinuousLinearMap =
              (insertCoord k).toContinuousLinearMap.comp
                ((E_w.toContinuousLinearMap.comp (dropCoord k)).prod
                  (L_s.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ))) := by
            ext v; rfl
          rw [hclm]; exact h3
        have hφq_comp : (φ_q ∘ ψ) =ᶠ[𝓝 y] A_q := by
          filter_upwards [hev, hAq_cd.continuousAt.preimage_mem_nhds (φ_q.open_target.mem_nhds hAq_tgt)] with z hz1 hz2
          change φ_q (ψ z) = A_q z; rw [hz1]; exact φ_q.right_inv hz2
        refine ⟨hψq_cd.congr_of_eventuallyEq hev, φ_q, L_q, hφq_ma, ?_, hAq_fd.congr_of_eventuallyEq hφq_comp⟩
        rw [hev.eq_of_nhds]; exact φ_q.map_target hAq_tgt
      · -- Region Mid: `y k ∈ [x_p + ε_x, x_q - ε_x]`, so `ψ =ᶠ[𝓝 y] ψ_mid`!
        push Not at h_p h_q
        have hopenM : IsOpen (U_base ∩ {z : Euc5 | z k ∈ Set.Ioo (x_p - 2 * ε_x) (x_q + 2 * ε_x)}) :=
          hUbase_open.inter (isOpen_Ioo.preimage (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous)
        have hy_mid : y k ∈ Set.Ioo (x_p - 2 * ε_x) (x_q + 2 * ε_x) := ⟨by linarith, by linarith⟩
        have hev : ψ =ᶠ[𝓝 y] ψ_mid :=
          Filter.eventually_of_mem (hopenM.mem_nhds ⟨hy, hy_mid⟩) fun z hz => hψ_eq_mid z hz.1 hz.2
        -- Factor `ψ_mid z = Φ t_0 (ψ_p_shift (Θ z))` where `t_0 = mobiusTime T_big (y k)`!
        let t₀ : ℝ := mobiusTime T_big (y k)
        have hyk_Ioo : y k ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hxp_m1], by linarith [hxq_p1]⟩
        have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) T_big := by
          have ht_mono : MonotoneOn (mobiusTime T_big) (Set.Ioo (-1 : ℝ) 1) :=
            monotoneOn_of_deriv_nonneg (convex_Ioo (-1 : ℝ) 1)
              (fun u hu => (mobiusTime_deriv hu).continuousAt.continuousWithinAt)
              (fun u hu => (mobiusTime_deriv (interior_subset hu)).differentiableAt.differentiableWithinAt)
              (fun u hu => by
                have hu' : u ∈ Set.Ioo (-1 : ℝ) 1 := interior_subset hu
                rw [(mobiusTime_deriv hu').deriv]
                have hden : 0 < 1 - u ^ 2 := by nlinarith only [hu'.1, hu'.2]
                exact div_nonneg zero_le_one hden.le)
          exact ⟨by calc (0 : ℝ) = mobiusTime T_big x_p := htMob_p.symm
                      _ ≤ mobiusTime T_big (y k) := ht_mono ⟨hxp_lo, hxp_hi⟩ hyk_Ioo (by linarith),
                 by calc mobiusTime T_big (y k) ≤ mobiusTime T_big x_q := ht_mono hyk_Ioo ⟨hxq_lo, hxq_hi⟩ (by linarith)
                      _ = T_big := htMob_q⟩
        -- Define `Θ : Euc5 → Euc5` sending `z ↦ insertCoord k (expScale4 k (T_big/2 - t(z)) w, s_p * e^{2(t(z) - t₀)})`!
        -- Notice `ψ_mid z = Φ t₀ (φ_p.symm (Θ z))` near `y` (by `hoverlap_p` / `integralCurve_unique_of_Ioo`)!
        let Θ : Euc5 → Euc5 := fun z =>
          let t := mobiusTime T_big (z k)
          let w_p := expScale4 k (T_big / 2 - t) (dropCoord k z)
          insertCoord k (expScale4 k (t - t₀) w_p, s_p * Real.exp (2 * (t - t₀)))
        -- Note `expScale4 k (t - t₀) (expScale4 k (T_big/2 - t) w) = expScale4 k (T_big/2 - t₀) w` (CONSTANT IN `z k`!!)!
        have hΘ_simp : ∀ z : Euc5,
            Θ z = insertCoord k (expScale4 k (T_big / 2 - t₀) (dropCoord k z), s_p * Real.exp (2 * (mobiusTime T_big (z k) - t₀))) := by
          intro z; dsimp only [Θ]; rw [expScale4_add]; congr 3; ring
        have hΘ_ball : Θ y ∈ Metric.ball (0 : Euc5) (r_p / 2) := by
          rw [hΘ_simp y]; dsimp only [t₀]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
          have hw1 : ‖expScale4 k (T_big / 2 - t₀) (dropCoord k y)‖ < r_p / 12 :=
            lt_of_lt_of_le (hexp_small _ _ (by rw [abs_le]; constructor <;> linarith [ht₀_Icc.1, ht₀_Icc.2]) hy.1)
              (by have h := (min_le_right r_eq (min (r_p / 6) (r_q / 6))).trans (min_le_left _ _); linarith)
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖insertCoord k (expScale4 k (T_big / 2 - t₀) (dropCoord k y), s_p)‖
              ≤ ‖expScale4 k (T_big / 2 - t₀) (dropCoord k y)‖ + |s_p| := norm_insertCoord_le k _ _
            _ = ‖expScale4 k (T_big / 2 - t₀) (dropCoord k y)‖ + s_p := by rw [abs_of_pos hsp]
            _ < r_p / 2 := by linarith
        have hΘ_tgt : Θ y ∈ φ_p.target := hcb_p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hΘ_ball))
        -- Show `ψ_mid =ᶠ[𝓝 y] fun z => Φ t₀ (φ_p.symm (Θ z))`!
        have ht_cd : ContDiffAt ℝ ∞ (mobiusTime T_big) (y k) := by
          unfold mobiusTime
          have hpos : 0 < (1 + y k) / (1 - y k) := div_pos (by linarith [hyk_Ioo.1]) (by linarith [hyk_Ioo.2])
          exact (contDiffAt_const.mul
            (((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) (by dsimp; linarith [hyk_Ioo.2])).log hpos.ne')).add
              contDiffAt_const
        have hmid_fact : ψ_mid =ᶠ[𝓝 y] fun z => Φ t₀ (φ_p.symm (Θ z)) := by
          have hpk_cont : ContinuousAt (fun z : Euc5 => z k) y :=
            (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous.continuousAt
          have ht_cont_y : ContinuousAt (fun z : Euc5 => mobiusTime T_big (z k)) y :=
            ContinuousAt.comp (g := mobiusTime T_big) (f := fun z : Euc5 => z k) ht_cd.continuousAt hpk_cont
          have hnhds1 : ∀ᶠ z in 𝓝 y, |mobiusTime T_big (z k) - t₀| < 1 / 8 :=
            ht_cont_y.preimage_mem_nhds
              ((isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds
                (by change |t₀ - t₀| < 1 / 8; simp))
          have hnhds2 : ∀ᶠ z in 𝓝 y, ‖dropCoord k z‖ < R_base :=
            (isOpen_lt (continuous_norm.comp (dropCoord k).continuous) continuous_const).mem_nhds hy.1
          filter_upwards [hnhds1, hnhds2] with z hzt hzw
          let tz := mobiusTime T_big (z k)
          let wp := expScale4 k (T_big / 2 - tz) (dropCoord k z)
          have hwp_lt : ‖wp‖ < r_p / 12 := by
            have hab : |T_big / 2 - tz| ≤ T_big + 1 := by
              rw [abs_lt] at hzt; rw [abs_le]; constructor <;> linarith [ht₀_Icc.1, ht₀_Icc.2]
            exact lt_of_lt_of_le (hexp_small _ _ hab hzw)
              (by have h := (min_le_right r_eq (min (r_p / 6) (r_q / 6))).trans (min_le_left _ _); linarith)
          have huniq := flow_morseGrad2_p_eq_5d hXcut_eq hΦ0 hΦ_curve hsp hsp_lt hφp_ma hcb_p hφp_W₀ hφp_X hwp_lt
            (lt_trans hzt (by norm_num) : |tz - t₀| < 1 / 4)
          dsimp only [ψ_mid, Θ]
          change Φ tz (φ_p.symm (insertCoord k (wp, s_p))) = _
          rw [show tz = t₀ + (tz - t₀) by ring, ← hΦ_add, huniq]
        -- Now `Θ` is `C^∞` at `y` with invertible `fderiv Θ y`, and `Φ t₀ ∘ φ_p.symm` is a `C^∞` local diffeomorphism!
        have hΘ_cd : ContDiffAt ℝ ∞ Θ y := by
          have hfun : Θ = fun z => insertCoord k (expScale4 k (T_big / 2 - t₀) (dropCoord k z),
              s_p * Real.exp (2 * (mobiusTime T_big (z k) - t₀))) := funext hΘ_simp
          rw [hfun]
          have hw_cd : ContDiffAt ℝ ∞ (fun z : Euc5 => expScale4 k (T_big / 2 - t₀) (dropCoord k z)) y :=
            (contDiff_expScale4 k).contDiffAt.comp y (contDiffAt_const.prodMk (dropCoord k).contDiff.contDiffAt)
          have hpk_cd : ContDiffAt ℝ ∞ (fun z : Euc5 => z k) y :=
            (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).contDiff.contDiffAt
          have ht_comp : ContDiffAt ℝ ∞ (fun z : Euc5 => mobiusTime T_big (z k)) y :=
            ContDiffAt.comp (g := mobiusTime T_big) (f := fun z : Euc5 => z k) y ht_cd hpk_cd
          have hs_cd : ContDiffAt ℝ ∞ (fun z : Euc5 => s_p * Real.exp (2 * (mobiusTime T_big (z k) - t₀))) y :=
            contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp y
              (contDiffAt_const.mul (ht_comp.sub contDiffAt_const)))
          exact (insertCoord k).contDiff.contDiffAt.comp y (hw_cd.prodMk hs_cd)
        have hΦt₀_sm : ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (Φ t₀) :=
          hΦ_sm.comp (contMDiff_const.prodMk contMDiff_id)
        have hΦmt₀_sm : ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (Φ (-t₀)) :=
          hΦ_sm.comp (contMDiff_const.prodMk contMDiff_id)
        have hψ_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ψ y :=
          ((hΦt₀_sm (φ_p.symm (Θ y))).comp y
            ((hφps_sm.contMDiffAt (φ_p.open_target.mem_nhds hΘ_tgt)).comp y hΘ_cd.contMDiffAt)).congr_of_eventuallyEq
            (hev.trans hmid_fact)
        -- Chart at `ψ y` (`e := chartAt Euc5 (ψ y)`): compute invertible `CLE` for `fderiv (e ∘ ψ) y`!
        let e := chartAt Euc5 (ψ y)
        have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := IsManifold.chart_mem_maximalAtlas _
        have hψy_src : ψ y ∈ e.source := mem_chart_source Euc5 _
        have hψy_eq : ψ y = Φ t₀ (φ_p.symm (Θ y)) := (hev.trans hmid_fact).eq_of_nhds
        -- `G_map := e ∘ Φ t₀ ∘ φ_p.symm` has smooth inverse `G_inv := φ_p ∘ Φ (-t₀) ∘ e.symm` near `Θ y`!
        let G_map : Euc5 → Euc5 := fun u => e (Φ t₀ (φ_p.symm u))
        let G_inv : Euc5 → Euc5 := fun v => φ_p (Φ (-t₀) (e.symm v))
        have hGmap_cd : ContDiffAt ℝ ∞ G_map (Θ y) :=
          contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds (hψy_eq ▸ hψy_src))).comp (Θ y)
              ((hΦt₀_sm _).comp (Θ y) (hφps_sm.contMDiffAt (φ_p.open_target.mem_nhds hΘ_tgt))))
        have hGinv_cd : ContDiffAt ℝ ∞ G_inv (e (ψ y)) := by
          have h1 : Φ (-t₀) (e.symm (e (ψ y))) = φ_p.symm (Θ y) := by
            rw [e.left_inv hψy_src, hψy_eq, hΦ_add, neg_add_cancel, hΦ0]
          have hsrc_p : φ_p.symm (Θ y) ∈ φ_p.source := φ_p.map_target hΘ_tgt
          exact contMDiffAt_iff_contDiffAt.mp
            ((hφp_sm.contMDiffAt (φ_p.open_source.mem_nhds (h1.symm ▸ hsrc_p))).comp (e (ψ y))
              ((hΦmt₀_sm _).comp (e (ψ y)) ((contMDiffOn_symm_of_mem_maximalAtlas he_ma).contMDiffAt
                (e.open_target.mem_nhds (e.map_source hψy_src)))))
        have hG_left : (G_inv ∘ G_map) =ᶠ[𝓝 (Θ y)] id := by
          have hcont1 : ContinuousAt (fun u => Φ t₀ (φ_p.symm u)) (Θ y) :=
            (hΦt₀_sm.continuous.continuousAt).comp (φ_p.continuousOn_symm.continuousAt (φ_p.open_target.mem_nhds hΘ_tgt))
          filter_upwards [φ_p.open_target.mem_nhds hΘ_tgt, hcont1.preimage_mem_nhds (e.open_source.mem_nhds (hψy_eq ▸ hψy_src))] with u hu1 hu2
          change φ_p (Φ (-t₀) (e.symm (e (Φ t₀ (φ_p.symm u))))) = u
          rw [e.left_inv hu2, hΦ_add, neg_add_cancel, hΦ0, φ_p.right_inv hu1]
        have hG_right : (G_map ∘ G_inv) =ᶠ[𝓝 (e (ψ y))] id := by
          have h1 : Φ (-t₀) (e.symm (e (ψ y))) = φ_p.symm (Θ y) := by
            rw [e.left_inv hψy_src, hψy_eq, hΦ_add, neg_add_cancel, hΦ0]
          have hcont2 : ContinuousAt (fun v => Φ (-t₀) (e.symm v)) (e (ψ y)) :=
            (hΦmt₀_sm.continuous.continuousAt).comp (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hψy_src)))
          filter_upwards [e.open_target.mem_nhds (e.map_source hψy_src),
            hcont2.preimage_mem_nhds (φ_p.open_source.mem_nhds (h1.symm ▸ φ_p.map_target hΘ_tgt))] with v hv1 hv2
          change e (Φ t₀ (φ_p.symm (φ_p (Φ (-t₀) (e.symm v))))) = v
          rw [φ_p.left_inv hv2, hΦ_add, add_neg_cancel, hΦ0, e.right_inv hv1]
        have hGmap_val : G_map (Θ y) = e (ψ y) := by dsimp [G_map]; rw [← hψy_eq]
        have hG_fd := (hGmap_cd.differentiableAt (by simp)).hasFDerivAt
        have hGi_fd := (hGinv_cd.differentiableAt (by simp)).hasFDerivAt
        have hGi_fd' : HasFDerivAt G_inv (fderiv ℝ G_inv (e (ψ y))) (G_map (Θ y)) := by rwa [hGmap_val]
        have hL_comp : (fderiv ℝ G_inv (e (ψ y))).comp (fderiv ℝ G_map (Θ y)) = ContinuousLinearMap.id ℝ Euc5 :=
          (hGi_fd'.comp (Θ y) hG_fd).unique ((hasFDerivAt_id (Θ y)).congr_of_eventuallyEq hG_left)
        have hR_comp : (fderiv ℝ G_map (Θ y)).comp (fderiv ℝ G_inv (e (ψ y))) = ContinuousLinearMap.id ℝ Euc5 := by
          have hGinv_val : G_inv (e (ψ y)) = Θ y := by
            dsimp [G_inv]; rw [e.left_inv hψy_src, hψy_eq, hΦ_add, neg_add_cancel, hΦ0, φ_p.right_inv hΘ_tgt]
          have hG_fd' : HasFDerivAt G_map (fderiv ℝ G_map (Θ y)) (G_inv (e (ψ y))) := by rwa [hGinv_val]
          exact (hG_fd'.comp (e (ψ y)) hGi_fd).unique ((hasFDerivAt_id (e (ψ y))).congr_of_eventuallyEq hG_right)
        let L_G : Euc5 ≃L[ℝ] Euc5 :=
          ContinuousLinearEquiv.equivOfInverse (fderiv ℝ G_map (Θ y)) (fderiv ℝ G_inv (e (ψ y)))
            (fun v => congrArg (fun L : Euc5 →L[ℝ] Euc5 => L v) hL_comp)
            (fun v => congrArg (fun L : Euc5 →L[ℝ] Euc5 => L v) hR_comp)
        -- Explicit `CLE` for `fderiv Θ y`!
        let c_m : ℝ := 2 * s_p / (1 - (y k) ^ 2)
        have hcm_pos : 0 < c_m := by
          dsimp [c_m]
          have hden : 0 < 1 - (y k) ^ 2 := by nlinarith only [hyk_Ioo.1, hyk_Ioo.2]
          exact div_pos (by positivity) hden
        let E_wm : Euc4 ≃L[ℝ] Euc4 := expScale4CLE k (T_big / 2 - t₀)
        let L_sm : ℝ ≃L[ℝ] ℝ := scaleRealCLE c_m hcm_pos.ne'
        let L_Θ : Euc5 ≃L[ℝ] Euc5 := ((insertCoord k).symm.trans (E_wm.prodCongr L_sm)).trans (insertCoord k)
        have hΘ_fd : HasFDerivAt Θ L_Θ.toContinuousLinearMap y := by
          have hfun : Θ = fun z => insertCoord k (expScale4 k (T_big / 2 - t₀) (dropCoord k z),
              s_p * Real.exp (2 * (mobiusTime T_big (z k) - t₀))) := funext hΘ_simp
          rw [hfun]
          have h1 : HasFDerivAt (fun z : Euc5 => expScale4 k (T_big / 2 - t₀) (dropCoord k z))
              (E_wm.toContinuousLinearMap.comp (dropCoord k)) y :=
            E_wm.hasFDerivAt.comp y (dropCoord k).hasFDerivAt
          have h2_1d : HasDerivAt (fun u : ℝ => s_p * Real.exp (2 * (mobiusTime T_big u - t₀))) c_m (y k) := by
            have hd0 : HasDerivAt (mobiusTime T_big) (1 / (1 - (y k) ^ 2)) (y k) := mobiusTime_deriv hyk_Ioo
            have hd1 := ((hd0.sub_const t₀).const_mul (2 : ℝ)).exp.const_mul s_p
            exact hd1.congr_deriv (by
              dsimp only [t₀, c_m]; rw [sub_self, mul_zero, Real.exp_zero]; ring)
          have h2 : HasFDerivAt (fun z : Euc5 => s_p * Real.exp (2 * (mobiusTime T_big (z k) - t₀)))
              (L_sm.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ)) y := by
            have hd := h2_1d.hasFDerivAt.comp y (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).hasFDerivAt
            have hclm : L_sm.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ) =
                (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c_m).comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ) := by
              ext v; change c_m * v k = v k * c_m; ring
            rw [hclm]; exact hd
          have h3 := (insertCoord k).hasFDerivAt.comp y (h1.prodMk h2)
          have hclm : L_Θ.toContinuousLinearMap =
              (insertCoord k).toContinuousLinearMap.comp
                ((E_wm.toContinuousLinearMap.comp (dropCoord k)).prod
                  (L_sm.toContinuousLinearMap.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ))) := by
            ext v; rfl
          rw [hclm]; exact h3
        have hcomp_fd : HasFDerivAt (e ∘ ψ) (L_Θ.trans L_G).toContinuousLinearMap y := by
          have hev_e : (e ∘ ψ) =ᶠ[𝓝 y] (G_map ∘ Θ) := (hev.trans hmid_fact).mono fun z hz => congrArg e hz
          exact (hG_fd.comp y hΘ_fd).congr_of_eventuallyEq hev_e
        exact ⟨hψ_at, e, L_Θ.trans L_G, he_ma, hψy_src, hcomp_fd⟩
  -- Verify `ψ` is injective on the core segment `x ↦ ψ (insertCoord k (0, x))` for `|x| ≤ 1 + δ_core`!
  let δ_core : ℝ := δ_x / 2
  have hδcore_eq : δ_core = δ_x / 2 := rfl
  have hδcore_pos : 0 < δ_core := half_pos hδx_pos
  have hδcore_lt : δ_core < 1 / 4 := by dsimp [δ_core]; linarith
  have hmem_base : ∀ x ∈ Set.Icc (-(1 + δ_core)) (1 + δ_core), insertCoord k (0, x) ∈ U_base := fun x hx =>
    ⟨by rw [dropCoord_insertCoord, norm_zero]; exact hRbase_pos,
     by rw [insertCoord_apply_same, abs_lt]; exact ⟨by linarith [hx.1, hδcore_eq], by linarith [hx.2, hδcore_eq]⟩⟩
  -- Check `ψ (insertCoord k (0, x)) ∈ W₀` for ALL `|x| ≤ 1 + δ_core`!
  have hcore_W₀ : ∀ x ∈ Set.Icc (-(1 + δ_core)) (1 + δ_core), ψ (insertCoord k (0, x)) ∈ W₀ := by
    intro x hx
    by_cases h1 : x < x_p
    · have hEq := hψ_eq_p (insertCoord k (0, x)) (hmem_base x hx) (by rw [insertCoord_apply_same]; linarith)
      rw [hEq]; dsimp only [ψ_p]; rw [dropCoord_insertCoord, insertCoord_apply_same]
      have hexp0 : expScale4 k (T_big / 2) 0 = 0 := by simp [expScale4]
      rw [hexp0]
      apply hφp_W₀
      refine ⟨insertCoord k (0, mobiusSP s_p T_big x), ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hs := hsP_bd x ⟨by linarith [hx.1, hδcore_eq], by linarith⟩
      calc ‖insertCoord k (0, mobiusSP s_p T_big x)‖ ≤ ‖(0 : Euc4)‖ + |mobiusSP s_p T_big x| := norm_insertCoord_le k _ _
        _ ≤ r_p := by rw [norm_zero, zero_add]; linarith
    · by_cases h2 : x ≤ x_q
      · have hEq := hψ_eq_mid (insertCoord k (0, x)) (hmem_base x hx)
          ⟨by rw [insertCoord_apply_same]; linarith [not_lt.mp h1], by rw [insertCoord_apply_same]; linarith⟩
        rw [hEq]; dsimp only [ψ_mid]; rw [dropCoord_insertCoord, insertCoord_apply_same]
        have hexp0 : expScale4 k (T_big / 2 - mobiusTime T_big x) 0 = 0 := by simp [expScale4]
        rw [hexp0]
        have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [not_lt.mp h1, hxp_lo], by linarith [hxq_hi]⟩
        have ht_Icc : mobiusTime T_big x ∈ Set.Icc (0 : ℝ) T_big := by
          have ht_mono : MonotoneOn (mobiusTime T_big) (Set.Ioo (-1 : ℝ) 1) :=
            monotoneOn_of_deriv_nonneg (convex_Ioo (-1 : ℝ) 1)
              (fun u hu => (mobiusTime_deriv hu).continuousAt.continuousWithinAt)
              (fun u hu => (mobiusTime_deriv (interior_subset hu)).differentiableAt.differentiableWithinAt)
              (fun u hu => by
                have hu' : u ∈ Set.Ioo (-1 : ℝ) 1 := interior_subset hu
                rw [(mobiusTime_deriv hu').deriv]
                have hden : 0 < 1 - u ^ 2 := by nlinarith only [hu'.1, hu'.2]
                exact div_nonneg zero_le_one hden.le)
          exact ⟨by calc (0 : ℝ) = mobiusTime T_big x_p := htMob_p.symm
                      _ ≤ mobiusTime T_big x := ht_mono ⟨hxp_lo, hxp_hi⟩ hx_Ioo (not_lt.mp h1),
                 by calc mobiusTime T_big x ≤ mobiusTime T_big x_q := ht_mono hx_Ioo ⟨hxq_lo, hxq_hi⟩ h2
                      _ = T_big := htMob_q⟩
        exact (hP_id 0 (Metric.mem_ball_self hreq)).1 _ ht_Icc
      · have hEq := hψ_eq_q (insertCoord k (0, x)) (hmem_base x hx) (by rw [insertCoord_apply_same]; linarith [not_le.mp h2])
        rw [hEq]; dsimp only [ψ_q]; rw [dropCoord_insertCoord, insertCoord_apply_same]
        have hexp0 : expScale4 k (-T_big / 2) 0 = 0 := by simp [expScale4]
        rw [hexp0]
        apply hφq_W₀
        refine ⟨insertCoord k (0, mobiusSQ s_q T_big x), ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hs := hsQ_bd x ⟨by linarith [not_le.mp h2], by linarith [hx.2, hδcore_eq]⟩
        calc ‖insertCoord k (0, mobiusSQ s_q T_big x)‖ ≤ ‖(0 : Euc4)‖ + |mobiusSQ s_q T_big x| := norm_insertCoord_le k _ _
          _ ≤ r_q := by rw [norm_zero, zero_add]; linarith
  -- Height separation + strict monotonicity on `(x_p, x_q)` gives injectivity on `[-(1+δ_core), 1+δ_core]`!
  have hcore_inj : Set.InjOn (fun x : ℝ => ψ (insertCoord k (0, x))) (Set.Icc (-(1 + δ_core)) (1 + δ_core)) := by
    have hF_P : ∀ x ∈ Set.Icc (-(1 + δ_core)) x_p,
        F (ψ (insertCoord k (0, x))) ≤ F p + s_p ^ 2 ∧
        ψ (insertCoord k (0, x)) = φ_p.symm (insertCoord k (0, mobiusSP s_p T_big x)) := by
      intro x hx
      have hEq := hψ_eq_p (insertCoord k (0, x)) (hmem_base x ⟨hx.1, by linarith [hx.2, hxp_hi]⟩)
        (by rw [insertCoord_apply_same]; linarith [hx.2])
      have hexp0 : expScale4 k (T_big / 2) 0 = 0 := by simp [expScale4]
      have hval : ψ (insertCoord k (0, x)) = φ_p.symm (insertCoord k (0, mobiusSP s_p T_big x)) := by
        rw [hEq]; dsimp only [ψ_p]; rw [dropCoord_insertCoord, insertCoord_apply_same, hexp0]
      refine ⟨?_, hval⟩
      rw [hval]
      have hcb : insertCoord k (0, mobiusSP s_p T_big x) ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hs := hsP_bd x ⟨by linarith [hx.1, hδcore_eq], by linarith [hx.2]⟩
        calc ‖insertCoord k (0, mobiusSP s_p T_big x)‖ ≤ ‖(0 : Euc4)‖ + |mobiusSP s_p T_big x| := norm_insertCoord_le k _ _
          _ ≤ r_p := by rw [norm_zero, zero_add]; linarith
      rw [hφp_F _ hcb, morseQuad_p_insertCoord, map_zero, map_zero, norm_zero, zero_pow (by norm_num)]
      have habs_le : |mobiusSP s_p T_big x| ≤ s_p := by
        by_cases hneg : -1 ≤ x
        · have h1mx : 0 < 1 - x := by linarith [hx.2, hxp_hi]
          have hmon : (1 + x) / (1 - x) ≤ (1 + x_p) / (1 - x_p) := by
            rw [div_le_div_iff₀ h1mx (by linarith [hxp_hi])]; nlinarith only [hx.2]
          dsimp only [mobiusSP]
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg hsp.le (Real.exp_pos _).le) (div_nonneg (by linarith) h1mx.le))]
          calc s_p * Real.exp T_big * ((1 + x) / (1 - x))
              ≤ s_p * Real.exp T_big * ((1 + x_p) / (1 - x_p)) := mul_le_mul_of_nonneg_left hmon (by positivity)
            _ = s_p := hsP_p
        · push Not at hneg
          have h1mx : 2 ≤ 1 - x := by linarith
          have habs : |(1 + x) / (1 - x)| ≤ δ_x / 2 := by
            rw [abs_div, abs_of_neg (by linarith), abs_of_pos (by linarith)]
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith only [hx.1, hδcore_eq, h1mx, hδx_pos]
          dsimp only [mobiusSP]
          rw [abs_mul, abs_of_pos (mul_pos hsp (Real.exp_pos T_big))]
          calc s_p * Real.exp T_big * |(1 + x) / (1 - x)|
              ≤ s_p * Real.exp T_big * (Real.exp (-T_big) / 4) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = s_p / 4 := by rw [Real.exp_neg]; field_simp [(Real.exp_pos T_big).ne']
            _ ≤ s_p := by linarith
      have hsq_le : mobiusSP s_p T_big x ^ 2 ≤ s_p ^ 2 := by
        rw [← sq_abs (mobiusSP s_p T_big x)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      linarith
    have hF_Q : ∀ x ∈ Set.Icc x_q (1 + δ_core),
        F q - s_q ^ 2 ≤ F (ψ (insertCoord k (0, x))) ∧
        ψ (insertCoord k (0, x)) = φ_q.symm (insertCoord k (0, mobiusSQ s_q T_big x)) := by
      intro x hx
      have hEq := hψ_eq_q (insertCoord k (0, x)) (hmem_base x ⟨by linarith [hx.1, hxq_lo], hx.2⟩)
        (by rw [insertCoord_apply_same]; linarith [hx.1])
      have hexp0 : expScale4 k (-T_big / 2) 0 = 0 := by simp [expScale4]
      have hval : ψ (insertCoord k (0, x)) = φ_q.symm (insertCoord k (0, mobiusSQ s_q T_big x)) := by
        rw [hEq]; dsimp only [ψ_q]; rw [dropCoord_insertCoord, insertCoord_apply_same, hexp0]
      refine ⟨?_, hval⟩
      rw [hval]
      have hcb : insertCoord k (0, mobiusSQ s_q T_big x) ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hs := hsQ_bd x ⟨by linarith [hx.1], by linarith [hx.2, hδcore_eq]⟩
        calc ‖insertCoord k (0, mobiusSQ s_q T_big x)‖ ≤ ‖(0 : Euc4)‖ + |mobiusSQ s_q T_big x| := norm_insertCoord_le k _ _
          _ ≤ r_q := by rw [norm_zero, zero_add]; linarith
      rw [hφq_F _ hcb, morseQuad_q_insertCoord, map_zero, map_zero, norm_zero, zero_pow (by norm_num)]
      have habs_le : |mobiusSQ s_q T_big x| ≤ s_q := by
        by_cases hle1 : x ≤ 1
        · have h1px : 0 < 1 + x := by linarith [hx.1, hxq_lo]
          have hmon : (1 - x) / (1 + x) ≤ (1 - x_q) / (1 + x_q) := by
            rw [div_le_div_iff₀ h1px (by linarith [hxq_lo])]; nlinarith only [hx.1]
          dsimp only [mobiusSQ]
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg hsq.le (Real.exp_pos _).le) (div_nonneg (by linarith) h1px.le))]
          calc s_q * Real.exp T_big * ((1 - x) / (1 + x))
              ≤ s_q * Real.exp T_big * ((1 - x_q) / (1 + x_q)) := mul_le_mul_of_nonneg_left hmon (by positivity)
            _ = s_q := hsQ_q
        · push Not at hle1
          have habs : |(1 - x) / (1 + x)| ≤ δ_x / 2 := by
            rw [abs_div, abs_of_neg (by linarith), abs_of_pos (by linarith)]
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith only [hx.2, hδcore_eq, hle1, hδx_pos]
          dsimp only [mobiusSQ]
          rw [abs_mul, abs_of_pos (mul_pos hsq (Real.exp_pos T_big))]
          calc s_q * Real.exp T_big * |(1 - x) / (1 + x)|
              ≤ s_q * Real.exp T_big * (Real.exp (-T_big) / 4) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = s_q / 4 := by rw [Real.exp_neg]; field_simp [(Real.exp_pos T_big).ne']
            _ ≤ s_q := by linarith
      have hsq_le : mobiusSQ s_q T_big x ^ 2 ≤ s_q ^ 2 := by
        rw [← sq_abs (mobiusSQ s_q T_big x)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      linarith
    have hF_mid_smono : StrictMonoOn (fun x : ℝ => F (ψ (insertCoord k (0, x)))) (Set.Icc x_p x_q) := by
      -- On `[x_p, x_q]`, `F (ψ (insertCoord k (0, x))) = F (Φ (mobiusTime T_big x) (φ_p.symm (0, s_p)))`!
      have hEq_fun : Set.EqOn (fun x : ℝ => F (ψ (insertCoord k (0, x))))
          (fun x : ℝ => F (Φ (mobiusTime T_big x) (φ_p.symm (insertCoord k (0, s_p))))) (Set.Icc x_p x_q) := by
        intro x hx
        have h1 := hψ_eq_mid (insertCoord k (0, x))
          (hmem_base x ⟨by linarith [hx.1, hxp_lo], by linarith [hx.2, hxq_hi]⟩)
          ⟨by rw [insertCoord_apply_same]; linarith [hx.1], by rw [insertCoord_apply_same]; linarith [hx.2]⟩
        change F (ψ (insertCoord k (0, x))) = _
        rw [h1]; dsimp only [ψ_mid]; rw [dropCoord_insertCoord, insertCoord_apply_same]
        have hexp0 : expScale4 k (T_big / 2 - mobiusTime T_big x) 0 = 0 := by simp [expScale4]
        rw [hexp0]
      have hγ_smono : StrictMonoOn (fun t : ℝ => F (Φ t (φ_p.symm (insertCoord k (0, s_p))))) (Set.Icc (0 : ℝ) T_big) := by
        have hd : ∀ t ∈ Set.Icc (0 : ℝ) T_big,
            HasDerivAt (fun s => F (Φ s (φ_p.symm (insertCoord k (0, s_p)))))
              (X.lieDeriv F (Φ t (φ_p.symm (insertCoord k (0, s_p))))) t := by
          intro t ht
          have hd1 := (hΦ_curve (φ_p.symm (insertCoord k (0, s_p)))).hasDerivAt_comp isOpen_univ hF (t := t) trivial
          have hmemW := (hP_id 0 (Metric.mem_ball_self hreq)).1 t ht
          have hlie : X_cut.lieDeriv F (Φ t (φ_p.symm (insertCoord k (0, s_p)))) =
              X.lieDeriv F (Φ t (φ_p.symm (insertCoord k (0, s_p)))) := by
            change mfderivReal 5 F _ (X_cut.toFun _) = mfderivReal 5 F _ (X.toFun _)
            rw [hXcut_eq _ hmemW]
          rwa [hlie] at hd1
        exact strictMonoOn_of_deriv_pos (convex_Icc 0 T_big)
          (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
          (fun t ht => by
            have ht' : t ∈ Set.Icc (0 : ℝ) T_big := interior_subset ht
            rw [(hd t ht').deriv]; exact hγ₀_pos t ht')
      have ht_smono : StrictMonoOn (mobiusTime T_big) (Set.Icc x_p x_q) :=
        strictMonoOn_of_deriv_pos (convex_Icc x_p x_q)
          (fun u hu => (mobiusTime_deriv ⟨by linarith [hu.1, hxp_lo], by linarith [hu.2, hxq_hi]⟩).continuousAt.continuousWithinAt)
          (fun u hu => by
            have hu' : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [(interior_subset hu).1, hxp_lo], by linarith [(interior_subset hu).2, hxq_hi]⟩
            rw [(mobiusTime_deriv hu').deriv]
            have hden : 0 < 1 - u ^ 2 := by nlinarith only [hu'.1, hu'.2]
            exact div_pos zero_lt_one hden)
      intro a ha b hb hab
      rw [hEq_fun ha, hEq_fun hb]
      refine hγ_smono ⟨by calc (0 : ℝ) = mobiusTime T_big x_p := htMob_p.symm
                            _ ≤ mobiusTime T_big a := ht_smono.monotoneOn ⟨le_rfl, hxp_lt_xq.le⟩ ha ha.1,
        by calc mobiusTime T_big a ≤ mobiusTime T_big x_q := ht_smono.monotoneOn ha ⟨hxp_lt_xq.le, le_rfl⟩ ha.2
             _ = T_big := htMob_q⟩
        ⟨by calc (0 : ℝ) = mobiusTime T_big x_p := htMob_p.symm
              _ ≤ mobiusTime T_big b := ht_smono.monotoneOn ⟨le_rfl, hxp_lt_xq.le⟩ hb hb.1,
        by calc mobiusTime T_big b ≤ mobiusTime T_big x_q := ht_smono.monotoneOn hb ⟨hxp_lt_xq.le, le_rfl⟩ hb.2
             _ = T_big := htMob_q⟩
        (ht_smono ha hb hab)
    have hF_xp : F (ψ (insertCoord k (0, x_p))) = F p + s_p ^ 2 := by
      rw [(hF_P x_p ⟨by linarith [hxp_lo], le_rfl⟩).2, hsP_p]
      have hcb : insertCoord k (0, s_p) ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖insertCoord k (0, s_p)‖ ≤ ‖(0 : Euc4)‖ + |s_p| := norm_insertCoord_le k _ _
          _ ≤ r_p := by rw [norm_zero, zero_add, abs_of_pos hsp]; linarith
      rw [hφp_F _ hcb, morseQuad_p_insertCoord, map_zero, map_zero, norm_zero, zero_pow (by norm_num)]; ring
    have hF_xq : F (ψ (insertCoord k (0, x_q))) = F q - s_q ^ 2 := by
      rw [(hF_Q x_q ⟨le_rfl, by linarith [hxq_hi]⟩).2, hsQ_q]
      have hcb : insertCoord k (0, s_q) ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖insertCoord k (0, s_q)‖ ≤ ‖(0 : Euc4)‖ + |s_q| := norm_insertCoord_le k _ _
          _ ≤ r_q := by rw [norm_zero, zero_add, abs_of_pos hsq]; linarith
      rw [hφq_F _ hcb, morseQuad_q_insertCoord, map_zero, map_zero, norm_zero, zero_pow (by norm_num)]; ring
    have hFp_lt_Fq : F p + s_p ^ 2 < F q - s_q ^ 2 := by
      nlinarith only [hFpq_lt, hsp, hsp_lt, hsq, hsq_lt, hrp, hrq]
    intro a ha b hb hEq
    dsimp only at hEq
    by_cases haP : a ≤ x_p
    · by_cases hbP : b ≤ x_p
      · have h1 := (hF_P a ⟨ha.1, haP⟩).2
        have h2 := (hF_P b ⟨hb.1, hbP⟩).2
        rw [h1, h2] at hEq
        have hcb_a : insertCoord k (0, mobiusSP s_p T_big a) ∈ φ_p.target := hcb_p (by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hs := hsP_bd a ⟨by linarith [ha.1], by linarith⟩
          calc ‖insertCoord k (0, mobiusSP s_p T_big a)‖ ≤ ‖(0 : Euc4)‖ + |mobiusSP s_p T_big a| := norm_insertCoord_le k _ _
            _ ≤ r_p := by rw [norm_zero, zero_add]; linarith)
        have hcb_b : insertCoord k (0, mobiusSP s_p T_big b) ∈ φ_p.target := hcb_p (by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hs := hsP_bd b ⟨by linarith [hb.1], by linarith⟩
          calc ‖insertCoord k (0, mobiusSP s_p T_big b)‖ ≤ ‖(0 : Euc4)‖ + |mobiusSP s_p T_big b| := norm_insertCoord_le k _ _
            _ ≤ r_p := by rw [norm_zero, zero_add]; linarith)
        have hsp_eq : mobiusSP s_p T_big a = mobiusSP s_p T_big b := by
          have := congrArg (fun u : Euc5 => u k) (φ_p.symm.injOn hcb_a hcb_b hEq)
          simpa [insertCoord_apply_same] using this
        have hmul_ne : s_p * Real.exp T_big ≠ 0 := by positivity
        have hfrac : (1 + a) / (1 - a) = (1 + b) / (1 - b) := mul_left_cancel₀ hmul_ne hsp_eq
        have h1ma : 1 - a ≠ 0 := by linarith [hxp_hi]
        have h1mb : 1 - b ≠ 0 := by linarith [hxp_hi]
        rw [div_eq_div_iff h1ma h1mb] at hfrac; linarith
      · push Not at hbP
        exfalso
        have hFa := (hF_P a ⟨ha.1, haP⟩).1
        by_cases hbM : b ≤ x_q
        · have hFb : F p + s_p ^ 2 < F (ψ (insertCoord k (0, b))) := by
            rw [← hF_xp]; exact hF_mid_smono ⟨le_rfl, hxp_lt_xq.le⟩ ⟨hbP.le, hbM⟩ hbP
          rw [hEq] at hFa; linarith
        · push Not at hbM
          have hFb := (hF_Q b ⟨hbM.le, hb.2⟩).1
          rw [hEq] at hFa; linarith
    · push Not at haP
      by_cases haM : a ≤ x_q
      · by_cases hbP : b ≤ x_p
        · exfalso
          have hFa : F p + s_p ^ 2 < F (ψ (insertCoord k (0, a))) := by
            rw [← hF_xp]; exact hF_mid_smono ⟨le_rfl, hxp_lt_xq.le⟩ ⟨haP.le, haM⟩ haP
          have hFb := (hF_P b ⟨hb.1, hbP⟩).1
          rw [hEq] at hFa; linarith
        · push Not at hbP
          by_cases hbM : b ≤ x_q
          · exact hF_mid_smono.injOn ⟨haP.le, haM⟩ ⟨hbP.le, hbM⟩ (congrArg F hEq)
          · push Not at hbM
            exfalso
            have hFa : F (ψ (insertCoord k (0, a))) ≤ F q - s_q ^ 2 := by
              rw [← hF_xq]; exact hF_mid_smono.monotoneOn ⟨haP.le, haM⟩ ⟨hxp_lt_xq.le, le_rfl⟩ haM
            by_cases ha_eq : a = x_q
            · subst ha_eq
              have h1 := (hF_Q x_q ⟨le_rfl, by linarith [hxq_hi]⟩).2
              have h2 := (hF_Q b ⟨hbM.le, hb.2⟩).2
              rw [h1, h2] at hEq
              have hcb_a : insertCoord k (0, mobiusSQ s_q T_big x_q) ∈ φ_q.target := hcb_q (by
                rw [Metric.mem_closedBall, dist_zero_right]
                have hs := hsQ_bd x_q ⟨by linarith, by linarith [hxq_hi]⟩
                calc ‖insertCoord k (0, mobiusSQ s_q T_big x_q)‖ ≤ ‖(0 : Euc4)‖ + |mobiusSQ s_q T_big x_q| := norm_insertCoord_le k _ _
                  _ ≤ r_q := by rw [norm_zero, zero_add]; linarith)
              have hcb_b : insertCoord k (0, mobiusSQ s_q T_big b) ∈ φ_q.target := hcb_q (by
                rw [Metric.mem_closedBall, dist_zero_right]
                have hs := hsQ_bd b ⟨by linarith, by linarith [hb.2]⟩
                calc ‖insertCoord k (0, mobiusSQ s_q T_big b)‖ ≤ ‖(0 : Euc4)‖ + |mobiusSQ s_q T_big b| := norm_insertCoord_le k _ _
                  _ ≤ r_q := by rw [norm_zero, zero_add]; linarith)
              have hsq_eq : mobiusSQ s_q T_big x_q = mobiusSQ s_q T_big b := by
                have := congrArg (fun u : Euc5 => u k) (φ_q.symm.injOn hcb_a hcb_b hEq)
                simpa [insertCoord_apply_same] using this
              have hmul_ne : s_q * Real.exp T_big ≠ 0 := by positivity
              have hfrac : (1 - x_q) / (1 + x_q) = (1 - b) / (1 + b) := mul_left_cancel₀ hmul_ne hsq_eq
              rw [div_eq_div_iff (by linarith [hxq_lo]) (by linarith [hxq_lo])] at hfrac; linarith
            · have hFa_lt : F (ψ (insertCoord k (0, a))) < F q - s_q ^ 2 := by
                rw [← hF_xq]; exact hF_mid_smono ⟨haP.le, haM⟩ ⟨hxp_lt_xq.le, le_rfl⟩ (lt_of_le_of_ne haM ha_eq)
              have hFb := (hF_Q b ⟨hbM.le, hb.2⟩).1
              rw [hEq] at hFa_lt; linarith
      · push Not at haM
        by_cases hbQ : x_q ≤ b
        · have h1 := (hF_Q a ⟨haM.le, ha.2⟩).2
          have h2 := (hF_Q b ⟨hbQ, hb.2⟩).2
          rw [h1, h2] at hEq
          have hcb_a : insertCoord k (0, mobiusSQ s_q T_big a) ∈ φ_q.target := hcb_q (by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hs := hsQ_bd a ⟨by linarith, by linarith [ha.2]⟩
            calc ‖insertCoord k (0, mobiusSQ s_q T_big a)‖ ≤ ‖(0 : Euc4)‖ + |mobiusSQ s_q T_big a| := norm_insertCoord_le k _ _
              _ ≤ r_q := by rw [norm_zero, zero_add]; linarith)
          have hcb_b : insertCoord k (0, mobiusSQ s_q T_big b) ∈ φ_q.target := hcb_q (by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hs := hsQ_bd b ⟨by linarith, by linarith [hb.2]⟩
            calc ‖insertCoord k (0, mobiusSQ s_q T_big b)‖ ≤ ‖(0 : Euc4)‖ + |mobiusSQ s_q T_big b| := norm_insertCoord_le k _ _
              _ ≤ r_q := by rw [norm_zero, zero_add]; linarith)
          have hsq_eq : mobiusSQ s_q T_big a = mobiusSQ s_q T_big b := by
            have := congrArg (fun u : Euc5 => u k) (φ_q.symm.injOn hcb_a hcb_b hEq)
            simpa [insertCoord_apply_same] using this
          have hmul_ne : s_q * Real.exp T_big ≠ 0 := by positivity
          have hfrac : (1 - a) / (1 + a) = (1 - b) / (1 + b) := mul_left_cancel₀ hmul_ne hsq_eq
          rw [div_eq_div_iff (by linarith [hxq_lo]) (by linarith [hxq_lo])] at hfrac; linarith
        · push Not at hbQ
          exfalso
          have hFa := (hF_Q a ⟨haM.le, ha.2⟩).1
          by_cases hbP : b ≤ x_p
          · have hFb := (hF_P b ⟨hb.1, hbP⟩).1
            rw [hEq] at hFa; linarith
          · push Not at hbP
            have hFb_lt : F (ψ (insertCoord k (0, b))) < F q - s_q ^ 2 := by
              rw [← hF_xq]; exact hF_mid_smono ⟨hbP.le, hbQ.le⟩ ⟨hxp_lt_xq.le, le_rfl⟩ hbQ
            rw [hEq] at hFa; linarith
  -- Shrink `R_ch ∈ (0, R_base)` via compactness of `[-(1+δ_core), 1+δ_core]` so `ψ` is globally INJECTIVE and lands in `W₀`!
  have hψ_cont_base : ContinuousOn ψ U_base := fun y hy => (hψ_sm_imm y hy).1.continuousAt.continuousWithinAt
  have hRch_ex : ∃ R_ch : ℝ, 0 < R_ch ∧ R_ch < R_base ∧
      (∀ y : Euc5, ‖dropCoord k y‖ < R_ch → |y k| < 1 + δ_core → ψ y ∈ W₀) ∧
      Set.InjOn ψ {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_core} := by
    -- Part A: tube lemma gives `R₁ ∈ (0, R_base)` with `ψ '' {‖w‖ < R₁, |x| ≤ 1 + δ_core} ⊆ W₀`!
    have hKseg_cpt : IsCompact ((fun x : ℝ => insertCoord k (0, x)) '' Set.Icc (-(1 + δ_core)) (1 + δ_core)) :=
      isCompact_Icc.image ((insertCoord k).continuous.comp (continuous_const.prodMk continuous_id))
    have hO_W₀ : IsOpen (U_base ∩ ψ ⁻¹' W₀) := hψ_cont_base.isOpen_inter_preimage hUbase_open hW₀_open
    have hKseg_sub : (fun x : ℝ => insertCoord k (0, x)) '' Set.Icc (-(1 + δ_core)) (1 + δ_core) ⊆ U_base ∩ ψ ⁻¹' W₀ := by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨hmem_base x hx, hcore_W₀ x hx⟩
    obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := hKseg_cpt.exists_thickening_subset_open hO_W₀ hKseg_sub
    -- Part B: local injectivity at every point of `K_seg` + sequential compactness gives `R₂ ∈ (0, R_base)`!
    have hloc_inj : ∀ x ∈ Set.Icc (-(1 + δ_core)) (1 + δ_core),
        ∃ r > 0, Set.InjOn ψ (Metric.ball (insertCoord k (0, x)) r) := by
      intro x hx
      let y₀ := insertCoord k (0, x)
      obtain ⟨_, e, L, he_ma, hsrc, hfd⟩ := hψ_sm_imm y₀ (hmem_base x hx)
      have hf_cd : ContDiffAt ℝ ∞ (e ∘ ψ) y₀ :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds hsrc)).comp y₀
            ((hψ_sm_imm y₀ (hmem_base x hx)).1))
      have hstrict := hf_cd.hasStrictFDerivAt' hfd (by simp)
      let ph := hstrict.toOpenPartialHomeomorph (e ∘ ψ)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp ph.open_source y₀ hstrict.mem_toOpenPartialHomeomorph_source
      refine ⟨r, hr_pos, fun y₁ hy₁ y₂ hy₂ hEq => ?_⟩
      exact ph.injOn (hr_sub hy₁) (hr_sub hy₂) (congrArg e hEq)
    have hR₂_ex : ∃ R₂ : ℝ, 0 < R₂ ∧ R₂ < R_base ∧
        Set.InjOn ψ {y : Euc5 | ‖dropCoord k y‖ < R₂ ∧ |y k| ≤ 1 + δ_core} := by
      by_contra hnone
      push Not at hnone
      have hbad : ∀ n : ℕ, ∃ y₁ y₂ : Euc5,
          (‖dropCoord k y₁‖ < R_base / ((n : ℝ) + 2) ∧ |y₁ k| ≤ 1 + δ_core) ∧
          (‖dropCoord k y₂‖ < R_base / ((n : ℝ) + 2) ∧ |y₂ k| ≤ 1 + δ_core) ∧
          ψ y₁ = ψ y₂ ∧ y₁ ≠ y₂ := fun n => by
        have hr_pos : 0 < R_base / ((n : ℝ) + 2) := by positivity
        have hr_lt : R_base / ((n : ℝ) + 2) < R_base := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
          nlinarith only [Nat.cast_nonneg (α := ℝ) n, hRbase_pos]
        have hnot := hnone (R_base / ((n : ℝ) + 2)) hr_pos hr_lt
        unfold Set.InjOn at hnot; push Not at hnot
        rcases hnot with ⟨y₁, hy₁, y₂, hy₂, heq, hne⟩
        exact ⟨y₁, y₂, hy₁, hy₂, heq, hne⟩
      choose y₁ y₂ hy₁ hy₂ hψeq hne using hbad
      let p : ℕ → ℝ × ℝ := fun n => (y₁ n k, y₂ n k)
      have hp_mem : ∀ n, p n ∈ Set.Icc (-(1 + δ_core)) (1 + δ_core) ×ˢ Set.Icc (-(1 + δ_core)) (1 + δ_core) := fun n =>
        ⟨abs_le.mp (hy₁ n).2, abs_le.mp (hy₂ n).2⟩
      obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, φ_sub, hφ_smono, hφ_lim⟩ :=
        (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hp_mem
      have hdrop_lim : ∀ (y : ℕ → Euc5), (∀ n, ‖dropCoord k (y n)‖ < R_base / ((n : ℝ) + 2)) →
          Tendsto (fun n => dropCoord k (y (φ_sub n))) atTop (𝓝 (0 : Euc4)) := by
        intro y hy
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (hy (φ_sub n)).le) ?_
        have hdiv : Tendsto (fun m : ℕ => R_base / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact hdiv.comp hφ_smono.tendsto_atTop
      have hy₁_lim : Tendsto (fun n => y₁ (φ_sub n)) atTop (𝓝 (insertCoord k (0, x₁))) := by
        have h1 : (fun n => y₁ (φ_sub n)) = fun n => insertCoord k (dropCoord k (y₁ (φ_sub n)), y₁ (φ_sub n) k) :=
          funext fun n => (insertCoord_dropCoord k _).symm
        rw [h1]
        exact (insertCoord k).continuous.continuousAt.tendsto.comp
          ((hdrop_lim y₁ fun n => (hy₁ n).1).prodMk_nhds (continuous_fst.continuousAt.tendsto.comp hφ_lim))
      have hy₂_lim : Tendsto (fun n => y₂ (φ_sub n)) atTop (𝓝 (insertCoord k (0, x₂))) := by
        have h1 : (fun n => y₂ (φ_sub n)) = fun n => insertCoord k (dropCoord k (y₂ (φ_sub n)), y₂ (φ_sub n) k) :=
          funext fun n => (insertCoord_dropCoord k _).symm
        rw [h1]
        exact (insertCoord k).continuous.continuousAt.tendsto.comp
          ((hdrop_lim y₂ fun n => (hy₂ n).1).prodMk_nhds (continuous_snd.continuousAt.tendsto.comp hφ_lim))
      have hψ1_lim : Tendsto (fun n => ψ (y₁ (φ_sub n))) atTop (𝓝 (ψ (insertCoord k (0, x₁)))) :=
        (hψ_sm_imm _ (hmem_base x₁ hx₁)).1.continuousAt.tendsto.comp hy₁_lim
      have hψ2_lim : Tendsto (fun n => ψ (y₂ (φ_sub n))) atTop (𝓝 (ψ (insertCoord k (0, x₂)))) :=
        (hψ_sm_imm _ (hmem_base x₂ hx₂)).1.continuousAt.tendsto.comp hy₂_lim
      have hψeq_sub : (fun n => ψ (y₁ (φ_sub n))) = (fun n => ψ (y₂ (φ_sub n))) := funext fun n => hψeq (φ_sub n)
      rw [hψeq_sub] at hψ1_lim
      have hψx_eq : ψ (insertCoord k (0, x₁)) = ψ (insertCoord k (0, x₂)) :=
        tendsto_nhds_unique hψ1_lim hψ2_lim
      have hx_eq : x₁ = x₂ := hcore_inj hx₁ hx₂ hψx_eq
      subst hx_eq
      obtain ⟨r_loc, hr_pos, hloc_i⟩ := hloc_inj x₁ hx₁
      have hev1 := hy₁_lim.eventually (Metric.ball_mem_nhds _ hr_pos)
      have hev2 := hy₂_lim.eventually (Metric.ball_mem_nhds _ hr_pos)
      obtain ⟨N, hN1, hN2⟩ := (hev1.and hev2).exists
      exact hne (φ_sub N) (hloc_i hN1 hN2 (hψeq (φ_sub N)))
    obtain ⟨R₂, hR₂_pos, hR₂_lt, hR₂_inj⟩ := hR₂_ex
    let R_ch : ℝ := min (R₁ / 2) R₂
    have hRch_pos : 0 < R_ch := lt_min (half_pos hR₁_pos) hR₂_pos
    have hRch_lt : R_ch < R_base := lt_of_le_of_lt (min_le_right _ _) hR₂_lt
    refine ⟨R_ch, hRch_pos, hRch_lt, ?_, ?_⟩
    · intro y hw hx
      have hdist : dist y (insertCoord k (0, y k)) < R₁ := by
        have hsub : y - insertCoord k (0, y k) = insertCoord k (dropCoord k y, 0) := by
          have hy_eq : y = insertCoord k (dropCoord k y, y k) := (insertCoord_dropCoord k y).symm
          conv_lhs => arg 1; rw [hy_eq]
          rw [← map_sub]; congr 1
          exact Prod.ext (sub_zero (dropCoord k y)) (sub_self (y k))
        rw [dist_eq_norm, hsub]
        have hle : ‖insertCoord k (dropCoord k y, 0)‖ ≤ ‖dropCoord k y‖ := by
          have := norm_insertCoord_le k (dropCoord k y) 0; simpa using this
        have hlt1 : ‖dropCoord k y‖ < R₁ / 2 := lt_of_lt_of_le hw (min_le_left _ _)
        linarith
      have hmem_th : y ∈ Metric.thickening R₁ ((fun x : ℝ => insertCoord k (0, x)) '' Set.Icc (-(1 + δ_core)) (1 + δ_core)) := by
        rw [Metric.mem_thickening_iff]
        exact ⟨insertCoord k (0, y k), ⟨y k, abs_le.mp hx.le, rfl⟩, hdist⟩
      exact (hR₁_sub hmem_th).2
    · exact hR₂_inj.mono (show {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_core} ⊆
        {y : Euc5 | ‖dropCoord k y‖ < R₂ ∧ |y k| ≤ 1 + δ_core} from
        fun y hy => ⟨lt_of_lt_of_le hy.1 (min_le_right _ _), hy.2.le⟩)
  obtain ⟨R_ch, hRch_pos, hRch_lt, hUch_W₀, hUch_inj⟩ := hRch_ex
  let U_ch : Set Euc5 := {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_core}
  have hUch_open : IsOpen U_ch :=
    (isOpen_lt (continuous_norm.comp (dropCoord k).continuous) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const)
  have hUch_sub : U_ch ⊆ U_base := fun y hy => ⟨lt_trans hy.1 hRch_lt, by linarith [hy.2, hδcore_eq]⟩
  obtain ⟨ψ_ch, hψch_ma, hψch_src, hψch_tgt, hψch_symm, hψch_inv⟩ :=
    openPartialHomeomorph_of_inj_localDiffeo_5d hUch_open
      (fun y hy => (hψ_sm_imm y (hUch_sub hy)).1.contMDiffWithinAt)
      hUch_inj (fun y hy => (hψ_sm_imm y (hUch_sub hy)).2)
  refine ⟨ψ_ch, R_ch, δ_core, hRch_pos, hδcore_pos, hδcore_lt, hψch_ma, hψch_tgt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hψch_src]; rintro _ ⟨y, hy, rfl⟩; exact hUch_W₀ y hy.1 hy.2
  · have hm1_drop : dropCoord k (EuclideanSpace.single k (-1 : ℝ)) = 0 :=
      dropCoord_single_eq_zero k (-1 : ℝ)
    have hm1_k : (EuclideanSpace.single k (-1 : ℝ)) k = -1 :=
      single_apply_self_euc5 k (-1 : ℝ)
    have hm1_in : EuclideanSpace.single k (-1 : ℝ) ∈ U_ch :=
      ⟨by rw [hm1_drop, norm_zero]; exact hRch_pos,
       by rw [hm1_k, abs_neg, abs_one]; linarith⟩
    rw [hψch_symm _ hm1_in, hψ_eq_p _ (hUch_sub hm1_in) (by rw [hm1_k]; linarith [hxp_lo])]
    dsimp only [ψ_p]
    rw [hm1_drop, hm1_k]
    have hexp0 : expScale4 k (T_big / 2) 0 = 0 := by simp [expScale4]
    have hs0 : mobiusSP s_p T_big (-1) = 0 := by simp [mobiusSP]
    rw [hexp0, hs0]; change φ_p.symm (insertCoord k 0) = p; rw [map_zero, hp_zero]
  · have hp1_drop : dropCoord k (EuclideanSpace.single k (1 : ℝ)) = 0 :=
      dropCoord_single_eq_zero k (1 : ℝ)
    have hp1_k : (EuclideanSpace.single k (1 : ℝ)) k = 1 :=
      single_apply_self_euc5 k (1 : ℝ)
    have hp1_in : EuclideanSpace.single k (1 : ℝ) ∈ U_ch :=
      ⟨by rw [hp1_drop, norm_zero]; exact hRch_pos,
       by rw [hp1_k, abs_one]; linarith⟩
    rw [hψch_symm _ hp1_in, hψ_eq_q _ (hUch_sub hp1_in) (by rw [hp1_k]; linarith [hxq_hi])]
    dsimp only [ψ_q]
    rw [hp1_drop, hp1_k]
    have hexp0 : expScale4 k (-T_big / 2) 0 = 0 := by simp [expScale4]
    have hs0 : mobiusSQ s_q T_big 1 = 0 := by simp [mobiusSQ]
    rw [hexp0, hs0]; change φ_q.symm (insertCoord k 0) = q; rw [map_zero, hq_zero]
  · intro y hy hlt
    rw [hψch_tgt] at hy
    rw [hψch_symm y hy, hψ_eq_p y (hUch_sub hy) (by change y k < -Real.tanh (T_big / 2) at hlt; dsimp [x_p]; linarith)]
  · intro y hy hgt
    rw [hψch_tgt] at hy
    rw [hψch_symm y hy, hψ_eq_q y (hUch_sub hy) (by change Real.tanh (T_big / 2) < y k at hgt; dsimp [x_q]; linarith)]
  · -- Verify `chartVec ψ_ch X.toFun y = modelMorseVF k y` on ALL of `U_ch`!
    intro y hy
    rw [hψch_tgt] at hy
    have hψy_W₀ : ψ_ch.symm y ∈ W₀ := by rw [hψch_symm y hy]; exact hUch_W₀ y hy.1 hy.2
    have hXeq : chartVec ψ_ch X.toFun y = chartVec ψ_ch X_cut.toFun y := by
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm y) (X.toFun (ψ_ch.symm y)) =
        mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm y) (X_cut.toFun (ψ_ch.symm y))
      rw [hXcut_eq _ hψy_W₀]
    -- Use `HasDerivAt` along the explicit integral curve `τ ↦ ψ_ch (Φ τ (ψ_ch.symm y))` OR explicit chart change!
    -- On P and Q regions: explicit `chartVec_change`; on Mid region: explicit curve `γ(τ)`!
    by_cases h_p : y k < x_p + ε_x
    · have hopenP : IsOpen (U_ch ∩ {z : Euc5 | z k < x_p + 2 * ε_x}) :=
        hUch_open.inter (isOpen_lt (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous continuous_const)
      have hAp_cb : insertCoord k (expScale4 k (T_big / 2) (dropCoord k y), mobiusSP s_p T_big (y k)) ∈
          Metric.closedBall (0 : Euc5) r_p := by
        have hw1 : ‖expScale4 k (T_big / 2) (dropCoord k y)‖ < r_p / 12 :=
          lt_of_lt_of_le (hexp_small _ _ (by rw [abs_of_pos (half_pos hTbig)]; linarith) (lt_trans hy.1 hRch_lt))
            (by have h := (min_le_right r_eq (min (r_p / 6) (r_q / 6))).trans (min_le_left _ _); linarith)
        have hs1 : |mobiusSP s_p T_big (y k)| < r_p / 3 :=
          hsP_bd (y k) ⟨by linarith [(abs_lt.mp hy.2).1, hδcore_eq], by linarith⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖insertCoord k (expScale4 k (T_big / 2) (dropCoord k y), mobiusSP s_p T_big (y k))‖
            ≤ ‖expScale4 k (T_big / 2) (dropCoord k y)‖ + |mobiusSP s_p T_big (y k)| := norm_insertCoord_le k _ _
          _ ≤ r_p := by linarith
      have hev_ψ : ∀ᶠ z in 𝓝 y, ψ_ch.symm z =
          φ_p.symm (insertCoord k (expScale4 k (T_big / 2) (dropCoord k z), mobiusSP s_p T_big (z k))) :=
        Filter.eventually_of_mem (hopenP.mem_nhds ⟨hy, by change y k < _; linarith⟩) fun z hz => by
          rw [hψch_symm z hz.1, hψ_eq_p z (hUch_sub hz.1) hz.2]
      exact mobius_chartVec_piece_P_5d hsp hφp_ma hψch_ma hcb_p hφp_X (by rw [hψch_tgt]; exact hy)
        (by linarith [hxp_xq_gap, hxq_p1]) hAp_cb hev_ψ
    · by_cases h_q : x_q - ε_x < y k
      · have hopenQ : IsOpen (U_ch ∩ {z : Euc5 | x_q - 2 * ε_x < z k}) :=
          hUch_open.inter (isOpen_lt continuous_const (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous)
        have hAq_cb : insertCoord k (expScale4 k (-T_big / 2) (dropCoord k y), mobiusSQ s_q T_big (y k)) ∈
            Metric.closedBall (0 : Euc5) r_q := by
          have hw1 : ‖expScale4 k (-T_big / 2) (dropCoord k y)‖ < r_q / 12 :=
            lt_of_lt_of_le (hexp_small _ _ (by rw [abs_of_neg (by linarith)]; linarith) (lt_trans hy.1 hRch_lt))
              (by have h := (min_le_right r_eq (min (r_p / 6) (r_q / 6))).trans (min_le_right _ _); linarith)
          have hs1 : |mobiusSQ s_q T_big (y k)| < r_q / 3 :=
            hsQ_bd (y k) ⟨by linarith, by linarith [(abs_lt.mp hy.2).2, hδcore_eq]⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖insertCoord k (expScale4 k (-T_big / 2) (dropCoord k y), mobiusSQ s_q T_big (y k))‖
              ≤ ‖expScale4 k (-T_big / 2) (dropCoord k y)‖ + |mobiusSQ s_q T_big (y k)| := norm_insertCoord_le k _ _
            _ ≤ r_q := by linarith
        have hev_ψ : ∀ᶠ z in 𝓝 y, ψ_ch.symm z =
            φ_q.symm (insertCoord k (expScale4 k (-T_big / 2) (dropCoord k z), mobiusSQ s_q T_big (z k))) :=
          Filter.eventually_of_mem (hopenQ.mem_nhds ⟨hy, by change _ < y k; linarith⟩) fun z hz => by
            rw [hψch_symm z hz.1, hψ_eq_q z (hUch_sub hz.1) hz.2]
        exact mobius_chartVec_piece_Q_5d hsq hφq_ma hψch_ma hcb_q hφq_X (by rw [hψch_tgt]; exact hy)
          (by linarith [hxp_m1, hxp_xq_gap]) hAq_cb hev_ψ
      · push Not at h_p h_q
        have hopenM : IsOpen (U_ch ∩ {z : Euc5 | z k ∈ Set.Ioo (x_p - 2 * ε_x) (x_q + 2 * ε_x)}) :=
          hUch_open.inter (isOpen_Ioo.preimage (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous)
        have hev_ψ : ∀ᶠ z in 𝓝 y, z ∈ ψ_ch.target ∧ ψ_ch.symm z =
            Φ (mobiusTime T_big (z k))
              (φ_p.symm (insertCoord k (expScale4 k (T_big / 2 - mobiusTime T_big (z k)) (dropCoord k z), s_p))) :=
          Filter.eventually_of_mem (hopenM.mem_nhds ⟨hy, ⟨by linarith, by linarith⟩⟩) fun z hz =>
            ⟨by rw [hψch_tgt]; exact hz.1, by rw [hψch_symm z hz.1, hψ_eq_mid z (hUch_sub hz.1) hz.2]⟩
        rw [hXeq]
        exact mobius_chartVec_piece_Mid_5d hΦ0 hΦ_add hΦ_curve hψch_ma (by rw [hψch_tgt]; exact hy)
          ⟨by linarith [hxp_m1], by linarith [hxq_p1]⟩ hev_ψ

end Part3BMobiusChart

end Poincare4DModern.Outer
