import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.SmoothFlow
import Submission.P4D.Poincare4DModern.DiffTop.GradientFlowAndTrajectoryTubes5D
import Submission.P4D.Poincare4DModern.Outer.GlobalMorseGradientFlow5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `C^∞` Dependence of Smooth ODE Flows, Smooth Manifold Vector Fields & Global Gradient-Like Flows

This module provides the full `C^∞` differential-topological engine for ODE flows on `Euc n` and
on arbitrary smooth `n`-manifolds `M`, needed for Milnor Theorem 4.1 / 4.7–4.8 trajectory tubes
and controlled 5D Morse handlebody theory:

1. **Part 1 — `C^∞` Spatial & Joint Dependence of Compactly Supported Autonomous ODE Flows in `Euc n`**:
   - `SmoothCompactVF n`: autonomous `C^∞` compactly supported vector fields `V : Euc n → Euc n`.
   - `SmoothCompactVF.augVF`: compactly supported augmented tangent vector field on `Euc (n + n)`
     simultaneously solving the variational equation `β'(t) = DV(Φ(t, x)) · β(t)` and driving the
     higher-derivative bootstrap!
   - `SmoothCompactVF.hasFDerivAt_flow`: exact Fréchet differentiability of `x ↦ V.flow t x` via
     Grönwall's lemma (`norm_le_gronwallBound_of_norm_deriv_right_le`).
   - **`SmoothCompactVF.contDiff_flow`**: full `ContDiff ℝ ∞ (V.flow t)` for EVERY `n, V, t` by
     induction on `k : ℕ` using `augVF` and `contDiff_succ_iff_fderiv`!
   - **`SmoothCompactVF.contDiff_flow_joint`**: full joint `ContDiff ℝ ∞ (fun p : ℝ × Euc n =>
     V.flow p.1 p.2)` via the time-rescaled compactly supported vector field on `Euc (1 + n)`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Filter Function
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — `C^∞` Spatial & Joint Dependence of Autonomous ODE Flows in `Euc n` -/

section SmoothCompactVFSection

/-- An autonomous `C^∞` vector field `V : Euc n → Euc n` vanishing outside a compact set `supp`. -/
structure SmoothCompactVF (n : ℕ) where
  V : Euc n → Euc n
  supp : Set (Euc n)
  isCompact_supp : IsCompact supp
  contDiff_V : ContDiff ℝ ∞ V
  vanish_outside : ∀ x ∉ supp, V x = 0

namespace SmoothCompactVF

variable {n : ℕ} (V : SmoothCompactVF n)

/-- Global Lipschitz constant of `V.V` obtained from compact support and `C^1` smoothness. -/
def lipConst : ℝ≥0 :=
  (exists_lipschitzWith_of_contDiff_vanish_outside (V.contDiff_V.of_le (by simp))
    V.isCompact_supp V.vanish_outside).choose

lemma lipschitzWith : LipschitzWith V.lipConst V.V :=
  (exists_lipschitzWith_of_contDiff_vanish_outside (V.contDiff_V.of_le (by simp))
    V.isCompact_supp V.vanish_outside).choose_spec

/-- Global norm bound of `V.V` obtained from compact support and continuity. -/
def normBound : ℝ≥0 :=
  Real.toNNReal (max ((V.isCompact_supp.exists_bound_of_continuousOn
    V.contDiff_V.continuous.continuousOn).choose) 0)

lemma norm_le (x : Euc n) : ‖V.V x‖ ≤ V.normBound := by
  have hspec := (V.isCompact_supp.exists_bound_of_continuousOn
    V.contDiff_V.continuous.continuousOn).choose_spec
  unfold normBound
  rw [Real.coe_toNNReal _ (le_max_right _ _)]
  by_cases hx : x ∈ V.supp
  · exact (hspec x hx).trans (le_max_left _ _)
  · rw [V.vanish_outside x hx, norm_zero]
    exact le_max_right _ _

/-- Global operator-norm bound `‖fderiv ℝ V.V x‖ ≤ V.lipConst` for every `x : Euc n`. -/
lemma norm_fderiv_le (x : Euc n) : ‖fderiv ℝ V.V x‖ ≤ V.lipConst := by
  have hdiff : DifferentiableAt ℝ V.V x := V.contDiff_V.differentiable (by simp) x
  refine ContinuousLinearMap.opNorm_le_bound _ V.lipConst.coe_nonneg fun v => ?_
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • (V.V (x + t • v) - V.V x)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ V.V x v)) := by
    have hderiv : HasDerivAt (fun t : ℝ => V.V (x + t • v)) (fderiv ℝ V.V x v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hdiff' : HasFDerivAt V.V (fderiv ℝ V.V x) (x + (0 : ℝ) • v) := by
        simpa using hdiff.hasFDerivAt
      exact hdiff'.comp_hasDerivAt 0 h1
    simpa [slope_def_field, zero_smul, add_zero] using hderiv.tendsto_slope_zero
  have hnorm_lim : Tendsto (fun t : ℝ => ‖t⁻¹ • (V.V (x + t • v) - V.V x)‖) (𝓝[≠] 0)
      (𝓝 ‖fderiv ℝ V.V x v‖) := hlim.norm
  have hle : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t⁻¹ • (V.V (x + t • v) - V.V x)‖ ≤ V.lipConst * ‖v‖ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    have hlip := V.lipschitzWith.dist_le_mul (x + t • v) x
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
    calc |t|⁻¹ * ‖V.V (x + t • v) - V.V x‖
        ≤ |t|⁻¹ * (V.lipConst * (|t| * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg t))
      _ = V.lipConst * ‖v‖ := by
          have htpos : |t| ≠ 0 := abs_ne_zero.mpr ht
          field_simp [htpos]
  exact le_of_tendsto hnorm_lim hle

lemma fderiv_eq_zero_of_not_mem {x : Euc n} (hx : x ∉ V.supp) : fderiv ℝ V.V x = 0 := by
  have hev : V.V =ᶠ[𝓝 x] fun _ => (0 : Euc n) :=
    Filter.eventually_of_mem (V.isCompact_supp.isClosed.isOpen_compl.mem_nhds hx) fun y hy =>
      V.vanish_outside y hy
  exact ((hasFDerivAt_const (0 : Euc n) x).congr_of_eventuallyEq hev).fderiv

/-- Convert `V : SmoothCompactVF n` into a time-independent `CompactVectorField n`. -/
def toCompactVectorField : CompactVectorField n where
  V := fun _ x => V.V x
  K := V.lipConst
  M := V.normBound
  supp := V.supp
  isCompact_supp := V.isCompact_supp
  continuous_time := fun _ => continuous_const
  lipschitz_space := fun _ => V.lipschitzWith
  norm_le := fun _ x => V.norm_le x
  vanish_outside := fun _ x hx => V.vanish_outside x hx

/-- The unique global autonomous flow `Φ_V(t, x)` starting at `x` at time `0`. -/
def flow (t : ℝ) (x : Euc n) : Euc n :=
  V.toCompactVectorField.globalFlow 0 t x

@[simp] lemma flow_zero (x : Euc n) : V.flow 0 x = x :=
  V.toCompactVectorField.globalFlow_self 0 x

lemma flow_hasDerivAt (t : ℝ) (x : Euc n) :
    HasDerivAt (fun τ => V.flow τ x) (V.V (V.flow t x)) t :=
  V.toCompactVectorField.globalFlow_hasDerivAt 0 t x

lemma flow_unique {x : Euc n} {γ : ℝ → Euc n}
    (h0 : γ 0 = x) (hderiv : ∀ t, HasDerivAt γ (V.V (γ t)) t) :
    γ = fun t => V.flow t x :=
  V.toCompactVectorField.globalFlow_unique h0 hderiv

lemma flow_add (s t : ℝ) (x : Euc n) : V.flow s (V.flow t x) = V.flow (s + t) x := by
  have hfun : (fun τ => V.flow (τ + t) x) = fun τ => V.flow τ (V.flow t x) := by
    refine V.flow_unique (by simp) fun τ => ?_
    have hlin : HasDerivAt (fun u : ℝ => u + t) 1 τ := by
      simpa using (hasDerivAt_id τ).add_const t
    have h1 := (V.flow_hasDerivAt (τ + t) x).scomp τ hlin
    simpa [Function.comp_def] using h1
  exact (congrFun hfun s).symm

lemma flow_neg_cancel (t : ℝ) (x : Euc n) : V.flow (-t) (V.flow t x) = x := by
  rw [V.flow_add, neg_add_cancel, V.flow_zero]

lemma flow_cancel_neg (t : ℝ) (x : Euc n) : V.flow t (V.flow (-t) x) = x := by
  rw [V.flow_add, add_neg_cancel, V.flow_zero]

lemma flow_norm_sub_le (t : ℝ) (x y : Euc n) :
    ‖V.flow t x - V.flow t y‖ ≤ Real.exp (V.lipConst * |t|) * ‖x - y‖ := by
  simpa [flow, toCompactVectorField] using V.toCompactVectorField.globalFlow_norm_sub_le 0 t x y

lemma flow_continuous (t : ℝ) : Continuous (V.flow t) := by
  have h := V.toCompactVectorField.globalFlow_continuous_triple
  exact h.comp ((continuous_const : Continuous fun _ : Euc n => ((0 : ℝ), t)).prodMk continuous_id)

lemma flow_eq_self_of_not_mem (t : ℝ) {x : Euc n} (hx : x ∉ V.supp) : V.flow t x = x := by
  have hfun : (fun _ : ℝ => x) = fun τ => V.flow τ x :=
    V.flow_unique rfl fun τ => by
      rw [V.vanish_outside x hx]
      exact hasDerivAt_const τ x
  exact (congrFun hfun t).symm

/-! ### Isometric Product Identification `Euc m × Euc k ≃ₗᵢ[ℝ] Euc (m + k)` -/

/-- Canonical continuous linear equivalence splitting `Euc (m + k)` into `Euc m × Euc k`. -/
def eucSplit (m k : ℕ) : Euc (m + k) ≃L[ℝ] Euc m × Euc k :=
  ({ toFun := fun z =>
      (WithLp.toLp 2 fun i : Fin m => z (Fin.castAdd k i),
       WithLp.toLp 2 fun j : Fin k => z (Fin.natAdd m j))
     invFun := fun p => WithLp.toLp 2 (Fin.addCases (fun i => p.1 i) (fun j => p.2 j))
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     left_inv := fun z => by
       ext r
       refine Fin.addCases (fun i => ?_) (fun j => ?_) r <;> simp
     right_inv := fun p => by
       apply Prod.ext
       · ext i; simp
       · ext j; simp } : Euc (m + k) ≃ₗ[ℝ] Euc m × Euc k).toContinuousLinearEquiv

@[simp] lemma eucSplit_symm_fst (m k : ℕ) (x : Euc m) (y : Euc k) :
    (eucSplit m k ((eucSplit m k).symm (x, y))).1 = x := by
  rw [(eucSplit m k).apply_symm_apply]

@[simp] lemma eucSplit_symm_snd (m k : ℕ) (x : Euc m) (y : Euc k) :
    (eucSplit m k ((eucSplit m k).symm (x, y))).2 = y := by
  rw [(eucSplit m k).apply_symm_apply]

/-- Compactly supported `C^∞` augmented variational vector field on `Euc (n + n)`:
`(x, w) ↦ (χ_R(w) • V(x), χ_R(w) • (fderiv ℝ V x) w)` with `χ_R ≡ 1` on `closedBall 0 R`
and `χ_R ≡ 0` outside `closedBall 0 (R + 1)`. -/
def augVF (R : ℝ) (hR : 0 < R) : SmoothCompactVF (n + n) :=
  let χ : ContDiffBump (0 : Euc n) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR
      rIn_lt_rOut := by linarith }
  let pairMap : Euc n × Euc n → Euc n × Euc n := fun p =>
    (χ p.2 • V.V p.1, χ p.2 • fderiv ℝ V.V p.1 p.2)
  { V := fun z => (eucSplit n n).symm (pairMap (eucSplit n n z))
    supp := (eucSplit n n).symm '' (V.supp ×ˢ Metric.closedBall (0 : Euc n) (R + 1))
    isCompact_supp := (V.isCompact_supp.prod (isCompact_closedBall 0 (R + 1))).image
      (eucSplit n n).symm.continuous
    contDiff_V := by
      have hχ : ContDiff ℝ ∞ (fun p : Euc n × Euc n => χ p.2) :=
        χ.contDiff.comp contDiff_snd
      have h1 : ContDiff ℝ ∞ (fun p : Euc n × Euc n => χ p.2 • V.V p.1) :=
        hχ.smul (V.contDiff_V.comp contDiff_fst)
      have hfd : ContDiff ℝ ∞ (fun p : Euc n × Euc n => fderiv ℝ V.V p.1 p.2) := by
        have hder : ContDiff ℝ ∞ (fun p : Euc n × Euc n => fderiv ℝ V.V p.1) :=
          (V.contDiff_V.fderiv_right (by simp)).comp contDiff_fst
        exact hder.clm_apply contDiff_snd
      have h2 : ContDiff ℝ ∞ (fun p : Euc n × Euc n => χ p.2 • fderiv ℝ V.V p.1 p.2) :=
        hχ.smul hfd
      exact (eucSplit n n).symm.contDiff.comp ((h1.prodMk h2).comp (eucSplit n n).contDiff)
    vanish_outside := fun z hz => by
      let p := eucSplit n n z
      have hp_not : p ∉ V.supp ×ˢ Metric.closedBall (0 : Euc n) (R + 1) := by
        intro hp
        apply hz
        exact ⟨p, hp, (eucSplit n n).symm_apply_apply z⟩
      have hpair0 : pairMap p = (0, 0) := by
        rw [Set.mem_prod, not_and_or] at hp_not
        rcases hp_not with hx | hw
        · simp [pairMap, V.vanish_outside p.1 hx, V.fderiv_eq_zero_of_not_mem hx]
        · have hdist : R + 1 ≤ dist p.2 0 := by
            rw [Metric.mem_closedBall, not_le] at hw
            exact hw.le
          have hχ0 : χ p.2 = 0 := χ.zero_of_le_dist hdist
          simp [pairMap, hχ0]
      change (eucSplit n n).symm (pairMap p) = 0
      rw [hpair0]
      exact map_zero (eucSplit n n).symm }

/-- Along `(augVF V R hR).flow`, as long as `‖v‖ ≤ 1` and `|t| ≤ T` with `exp (K * T) < R`, the
first component equals `V.flow t x` and the second component solves the exact variational equation
`β'(t) = fderiv ℝ V.V (V.flow t x) (β t)` with `β 0 = v`! -/
lemma augVF_flow_spec {T R : ℝ} (hT : 0 ≤ T) (hR : Real.exp (V.lipConst * T) < R)
    (x v : Euc n) (hv : ‖v‖ ≤ 1) :
    let hR_pos : 0 < R := lt_trans (Real.exp_pos _) hR
    let α : ℝ → Euc n := fun τ => (eucSplit n n ((V.augVF R hR_pos).flow τ ((eucSplit n n).symm (x, v)))).1
    let β : ℝ → Euc n := fun τ => (eucSplit n n ((V.augVF R hR_pos).flow τ ((eucSplit n n).symm (x, v)))).2
    (∀ τ ∈ Set.Icc (-T) T, ‖β τ‖ ≤ Real.exp (V.lipConst * |τ|)) ∧
    (∀ τ ∈ Set.Ioo (-T) T, α τ = V.flow τ x) ∧
    (∀ τ ∈ Set.Ioo (-T) T, HasDerivAt β (fderiv ℝ V.V (V.flow τ x) (β τ)) τ) ∧
    β 0 = v := by
  have hR_pos : 0 < R := lt_trans (Real.exp_pos _) hR
  let W := V.augVF R hR_pos
  let χ : ContDiffBump (0 : Euc n) :=
    { rIn := R, rOut := R + 1, rIn_pos := hR_pos, rIn_lt_rOut := by linarith }
  let z₀ : Euc (n + n) := (eucSplit n n).symm (x, v)
  let α : ℝ → Euc n := fun τ => (eucSplit n n (W.flow τ z₀)).1
  let β : ℝ → Euc n := fun τ => (eucSplit n n (W.flow τ z₀)).2
  have hα0 : α 0 = x := by simp [α, z₀]
  have hβ0 : β 0 = v := by simp [β, z₀]
  have hα_deriv : ∀ τ : ℝ, HasDerivAt α (χ (β τ) • V.V (α τ)) τ := fun τ => by
    have h1 := ((ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp
      (eucSplit n n : Euc (n + n) →L[ℝ] Euc n × Euc n)).hasFDerivAt.comp_hasDerivAt τ
      (W.flow_hasDerivAt τ z₀)
    have hval : ((ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp
        (eucSplit n n : Euc (n + n) →L[ℝ] Euc n × Euc n)) (W.V (W.flow τ z₀)) =
        χ (β τ) • V.V (α τ) := by
      change (eucSplit n n (W.V (W.flow τ z₀))).1 = χ (β τ) • V.V (α τ)
      simp only [W, augVF, eucSplit_symm_fst, α, β, χ]
    rw [hval] at h1
    exact h1
  have hβ_deriv : ∀ τ : ℝ, HasDerivAt β (χ (β τ) • fderiv ℝ V.V (α τ) (β τ)) τ := fun τ => by
    have h1 := ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
      (eucSplit n n : Euc (n + n) →L[ℝ] Euc n × Euc n)).hasFDerivAt.comp_hasDerivAt τ
      (W.flow_hasDerivAt τ z₀)
    have hval : ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
        (eucSplit n n : Euc (n + n) →L[ℝ] Euc n × Euc n)) (W.V (W.flow τ z₀)) =
        χ (β τ) • fderiv ℝ V.V (α τ) (β τ) := by
      change (eucSplit n n (W.V (W.flow τ z₀))).2 = χ (β τ) • fderiv ℝ V.V (α τ) (β τ)
      simp only [W, augVF, eucSplit_symm_snd, α, β, χ]
    rw [hval] at h1
    exact h1
  have hβ_bound_deriv : ∀ τ : ℝ, ‖χ (β τ) • fderiv ℝ V.V (α τ) (β τ)‖ ≤ (V.lipConst : ℝ) * ‖β τ‖ + 0 := by
    intro τ
    rw [add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
    calc χ (β τ) * ‖fderiv ℝ V.V (α τ) (β τ)‖
        ≤ 1 * (‖fderiv ℝ V.V (α τ)‖ * ‖β τ‖) :=
          mul_le_mul χ.le_one (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
      _ ≤ (V.lipConst : ℝ) * ‖β τ‖ := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (V.norm_fderiv_le (α τ)) (norm_nonneg _)
  have hgron_le : ∀ s : ℝ, 0 ≤ s → gronwallBound 1 V.lipConst 0 s ≤ Real.exp (V.lipConst * s) := by
    intro s hs
    unfold gronwallBound
    split_ifs with hK
    · rw [hK]; simp
    · simp
  have hβ_norm : ∀ τ ∈ Set.Icc (-T) T, ‖β τ‖ ≤ Real.exp (V.lipConst * |τ|) := by
    intro τ hτ
    rcases le_total 0 τ with h0τ | hτ0
    · have hgb := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := β) (f' := fun s => χ (β s) • fderiv ℝ V.V (α s) (β s))
        (δ := 1) (K := V.lipConst) (ε := 0) (a := 0) (b := τ)
        (HasDerivAt.continuousOn fun s _ => hβ_deriv s)
        (fun s _ => (hβ_deriv s).hasDerivWithinAt)
        (by rw [hβ0]; exact hv)
        (fun s _ => hβ_bound_deriv s)
        τ ⟨h0τ, le_rfl⟩
      rw [sub_zero] at hgb
      rw [abs_of_nonneg h0τ]
      exact hgb.trans (hgron_le τ h0τ)
    · let β_rev : ℝ → Euc n := fun s => β (-s)
      have hβr_deriv : ∀ s : ℝ, HasDerivAt β_rev (-(χ (β (-s)) • fderiv ℝ V.V (α (-s)) (β (-s)))) s :=
        fun s => by
          have h1 := (hβ_deriv (-s)).scomp s (hasDerivAt_neg s)
          simpa [β_rev, Function.comp_def, neg_one_smul] using h1
      have hgb := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := β_rev) (f' := fun s => -(χ (β (-s)) • fderiv ℝ V.V (α (-s)) (β (-s))))
        (δ := 1) (K := V.lipConst) (ε := 0) (a := 0) (b := -τ)
        (HasDerivAt.continuousOn fun s _ => hβr_deriv s)
        (fun s _ => (hβr_deriv s).hasDerivWithinAt)
        (by simp [β_rev, hβ0, hv])
        (fun s _ => by rw [norm_neg]; exact hβ_bound_deriv (-s))
        (-τ) ⟨neg_nonneg.mpr hτ0, le_rfl⟩
      rw [sub_zero] at hgb
      simp only [β_rev, neg_neg] at hgb
      rw [abs_of_nonpos hτ0]
      exact hgb.trans (hgron_le (-τ) (neg_nonneg.mpr hτ0))
  have hχ_one : ∀ τ ∈ Set.Icc (-T) T, χ (β τ) = 1 := by
    intro τ hτ
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    have habs : |τ| ≤ T := abs_le.mpr hτ
    have hexp : Real.exp (V.lipConst * |τ|) ≤ Real.exp (V.lipConst * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs V.lipConst.coe_nonneg)
    exact (hβ_norm τ hτ).trans (hexp.trans hR.le)
  have hα_eq : ∀ τ ∈ Set.Ioo (-T) T, α τ = V.flow τ x := by
    intro τ hτ
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-T) T := by
      have hT_pos : 0 < T := by
        rcases eq_or_lt_of_le hT with rfl | hpos
        · exfalso; linarith [hτ.1, hτ.2]
        · exact hpos
      exact ⟨by linarith, hT_pos⟩
    exact ODE_solution_unique_of_mem_Ioo
      (v := fun _ z => V.V z) (s := fun _ => Set.univ) (K := V.lipConst)
      (fun _ _ => V.lipschitzWith.lipschitzOnWith)
      h0_mem
      (fun s hs => ⟨by
        have h1 := hα_deriv s
        rwa [hχ_one s (Ioo_subset_Icc_self hs), one_smul] at h1, trivial⟩)
      (fun s _ => ⟨V.flow_hasDerivAt s x, trivial⟩)
      (by rw [hα0, V.flow_zero])
      hτ
  refine ⟨hβ_norm, hα_eq, fun τ hτ => ?_, hβ0⟩
  have h1 := hβ_deriv τ
  rwa [hχ_one τ (Ioo_subset_Icc_self hτ), one_smul, hα_eq τ hτ] at h1

/-- Reconstruct a continuous linear map `Euc n →L[ℝ] Euc n` from its values on the standard basis. -/
def clmFromBasis (n : ℕ) : (Fin n → Euc n) →L[ℝ] (Euc n →L[ℝ] Euc n) :=
  (LinearMap.mk
    (AddHom.mk
      (fun cols : Fin n → Euc n =>
        ∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j : Euc n →L[ℝ] ℝ).smulRight (cols j))
      (fun cols₁ cols₂ => by
        apply ContinuousLinearMap.ext; intro u
        simp only [add_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
          Pi.add_apply, smul_add, Finset.sum_add_distrib]))
    (fun c cols => by
      apply ContinuousLinearMap.ext; intro u
      simp only [smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
        Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm])).toContinuousLinearMap

lemma clmFromBasis_apply (n : ℕ) (cols : Fin n → Euc n) (u : Euc n) :
    clmFromBasis n cols u = ∑ j : Fin n, u j • cols j := by
  change (∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j : Euc n →L[ℝ] ℝ).smulRight (cols j)) u = _
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

lemma clmFromBasis_eq_self (n : ℕ) (L : Euc n →L[ℝ] Euc n) :
    clmFromBasis n (fun j => L (EuclideanSpace.single j (1 : ℝ))) = L := by
  apply ContinuousLinearMap.ext; intro u
  rw [clmFromBasis_apply]
  have hu : u = ∑ j : Fin n, u j • EuclideanSpace.single j (1 : ℝ) := euc_eq_sum_single u
  conv_rhs => rw [hu]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]

/-- **Exact Fréchet Differentiability of `V.flow t` (`HasFDerivAt`)**:
For EVERY `t : ℝ` and EVERY `x : Euc n`, the spatial derivative `fderiv ℝ (V.flow t) x` exists and
its `j`-th basis column is literally `(eucSplit n n ((V.augVF R hR).flow t (x, e_j))).2`! -/
theorem hasFDerivAt_flow (t : ℝ) (x : Euc n) {T R : ℝ}
    (ht : |t| < T) (hR : Real.exp (V.lipConst * T) < R) :
    let hR_pos : 0 < R := lt_trans (Real.exp_pos _) hR
    let cols : Fin n → Euc n := fun j =>
      (eucSplit n n ((V.augVF R hR_pos).flow t
        ((eucSplit n n).symm (x, EuclideanSpace.single j (1 : ℝ))))).2
    HasFDerivAt (V.flow t) (clmFromBasis n cols) x := by
  have hT_pos : 0 < T := lt_of_le_of_lt (abs_nonneg t) ht
  have hR_pos : 0 < R := lt_trans (Real.exp_pos _) hR
  let colCurve : Fin n → ℝ → Euc n := fun j τ =>
    (eucSplit n n ((V.augVF R hR_pos).flow τ
      ((eucSplit n n).symm (x, EuclideanSpace.single j (1 : ℝ))))).2
  have he_norm : ∀ j : Fin n, ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := fun j => by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
  have hcol_spec : ∀ j : Fin n,
      (∀ τ ∈ Set.Ioo (-T) T, HasDerivAt (colCurve j) (fderiv ℝ V.V (V.flow τ x) (colCurve j τ)) τ) ∧
      colCurve j 0 = EuclideanSpace.single j (1 : ℝ) := fun j => by
    have hs := V.augVF_flow_spec hT_pos.le hR x (EuclideanSpace.single j (1 : ℝ)) (he_norm j)
    exact ⟨hs.2.2.1, hs.2.2.2⟩
  let A : ℝ → Euc n →L[ℝ] Euc n := fun τ => clmFromBasis n (fun j => colCurve j τ)
  have hA0 : ∀ h : Euc n, A 0 h = h := fun h => by
    rw [clmFromBasis_apply]
    conv_rhs => rw [euc_eq_sum_single h]
    refine Finset.sum_congr rfl fun j _ => by rw [(hcol_spec j).2]
  have hA_deriv : ∀ (h : Euc n) (τ : ℝ), τ ∈ Set.Ioo (-T) T →
      HasDerivAt (fun s => A s h) (fderiv ℝ V.V (V.flow τ x) (A τ h)) τ := fun h τ hτ => by
    have hsum : (fun s => A s h) = fun s => ∑ j : Fin n, h j • colCurve j s :=
      funext fun s => clmFromBasis_apply n (fun j => colCurve j s) h
    rw [hsum]
    have hd : HasDerivAt (fun s => ∑ j : Fin n, h j • colCurve j s)
        (∑ j : Fin n, h j • fderiv ℝ V.V (V.flow τ x) (colCurve j τ)) τ :=
      HasDerivAt.fun_sum fun j _ => ((hcol_spec j).1 τ hτ).const_smul (h j)
    convert hd using 1
    rw [clmFromBasis_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul]
  -- Uniform continuity of `fderiv ℝ V.V` on `Euc n` (compactly supported continuous map!).
  have hfd_uc : UniformContinuous (fderiv ℝ V.V) := by
    have hcont : Continuous (fderiv ℝ V.V) :=
      (V.contDiff_V.fderiv_right (m := (0 : WithTop ℕ∞)) (by simp)).continuous
    have hsupp_zero : ∀ z ∉ V.supp, fderiv ℝ V.V z = 0 := fun _ hz => V.fderiv_eq_zero_of_not_mem hz
    -- Uniform continuity of any compactly supported continuous map on `Euc n`.
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := V.isCompact_supp.isBounded.subset_closedBall (0 : Euc n)
    let K1 : Set (Euc n) := Metric.closedBall (0 : Euc n) (max R₀ 0 + 1)
    have hK1_cpt : IsCompact K1 := isCompact_closedBall _ _
    have huc_on : UniformContinuousOn (fderiv ℝ V.V) K1 :=
      hK1_cpt.uniformContinuousOn_of_continuous hcont.continuousOn
    obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_on ε hε
    refine ⟨min (1 / 2) δ₁, lt_min (by norm_num) hδ₁, fun u v huv => ?_⟩
    have hsupp_R : ∀ z ∈ V.supp, ‖z‖ ≤ max R₀ 0 := fun z hz => by
      have h1 : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hz
      exact h1.trans (le_max_left _ _)
    by_cases hu : u ∈ V.supp
    · have huK1 : u ∈ K1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [hsupp_R u hu]
      have hvK1 : v ∈ K1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hd : ‖v - u‖ < 1 / 2 := by
          rw [← dist_eq_norm, dist_comm]
          exact lt_of_lt_of_le huv (min_le_left _ _)
        calc ‖v‖ = ‖(v - u) + u‖ := by abel_nf
          _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
          _ ≤ max R₀ 0 + 1 := by linarith [hsupp_R u hu]
      exact hδ₁_uc u huK1 v hvK1 (lt_of_lt_of_le huv (min_le_right _ _))
    · by_cases hv : v ∈ V.supp
      · have hvK1 : v ∈ K1 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          linarith [hsupp_R v hv]
        have huK1 : u ∈ K1 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hd : ‖u - v‖ < 1 / 2 := by
            rw [← dist_eq_norm]
            exact lt_of_lt_of_le huv (min_le_left _ _)
          calc ‖u‖ = ‖(u - v) + v‖ := by abel_nf
            _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
            _ ≤ max R₀ 0 + 1 := by linarith [hsupp_R v hv]
        exact hδ₁_uc u huK1 v hvK1 (lt_of_lt_of_le huv (min_le_right _ _))
      · rw [hsupp_zero u hu, hsupp_zero v hv, dist_self]
        exact hε
  -- Prove `HasFDerivAt (V.flow t) (A t) x` via `hasFDerivAt_iff_isLittleO` + Grönwall!
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- Constant `C_exp := Real.exp (V.lipConst * T) * (T + 1) * Real.exp (V.lipConst * T) + 1`.
  let E : ℝ := Real.exp (V.lipConst * T)
  have hE_pos : 0 < E := Real.exp_pos _
  let η : ℝ := c / (E * (T + 1) * E + 1)
  have hη_pos : 0 < η := div_pos hc (by positivity)
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hfd_uc η hη_pos
  have hball_mem : Metric.ball (0 : Euc n) (δ / E) ∈ 𝓝 (0 : Euc n) :=
    Metric.ball_mem_nhds 0 (div_pos hδ_pos hE_pos)
  filter_upwards [hball_mem] with h hh
  have hh_lt : ‖h‖ < δ / E := by simpa [Metric.mem_ball, dist_zero_right] using hh
  -- Remainder `rem τ := V.flow τ (x + h) - V.flow τ x - A τ h`.
  let rem : ℝ → Euc n := fun τ => V.flow τ (x + h) - V.flow τ x - A τ h
  let rem' : ℝ → Euc n := fun τ =>
    V.V (V.flow τ (x + h)) - V.V (V.flow τ x) - fderiv ℝ V.V (V.flow τ x) (A τ h)
  have hrem0 : rem 0 = 0 := by simp [rem, hA0]
  have hrem_deriv : ∀ τ ∈ Set.Ioo (-T) T, HasDerivAt rem (rem' τ) τ := fun τ hτ =>
    ((V.flow_hasDerivAt τ (x + h)).sub (V.flow_hasDerivAt τ x)).sub (hA_deriv h τ hτ)
  have hrem_est : ∀ τ ∈ Set.Ioo (-T) T,
      ‖rem' τ‖ ≤ (V.lipConst : ℝ) * ‖rem τ‖ + (η * E * ‖h‖) := by
    intro τ hτ
    let y₁ := V.flow τ (x + h)
    let y₀ := V.flow τ x
    have hy_diff : ‖y₁ - y₀‖ ≤ E * ‖h‖ := by
      have h1 := V.flow_norm_sub_le τ (x + h) x
      rw [add_sub_cancel_left] at h1
      have habs : |τ| ≤ T := (abs_lt.mpr hτ).le
      have hexp : Real.exp (V.lipConst * |τ|) ≤ E :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs V.lipConst.coe_nonneg)
      exact h1.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg h))
    have hy_lt_δ : ‖y₁ - y₀‖ < δ := by
      have h1 : E * ‖h‖ < E * (δ / E) := mul_lt_mul_of_pos_left hh_lt hE_pos
      rw [mul_div_cancel₀ δ hE_pos.ne'] at h1
      exact lt_of_le_of_lt hy_diff h1
    -- MVT on `g z := V.V z - fderiv ℝ V.V y₀ z` on the closed segment `segment ℝ y₀ y₁`!
    let g : Euc n → Euc n := fun z => V.V z - fderiv ℝ V.V y₀ z
    have hg_diff : ∀ z ∈ segment ℝ y₀ y₁, DifferentiableAt ℝ g z := fun z _ =>
      (V.contDiff_V.differentiable (by simp) z).sub (fderiv ℝ V.V y₀).differentiableAt
    have hg_fd : ∀ z ∈ segment ℝ y₀ y₁, ‖fderiv ℝ g z‖ ≤ η := fun z hz => by
      have hfd_eq : fderiv ℝ g z = fderiv ℝ V.V z - fderiv ℝ V.V y₀ :=
        ((V.contDiff_V.differentiable (by simp) z).hasFDerivAt.sub
          (fderiv ℝ V.V y₀).hasFDerivAt).fderiv
      rw [hfd_eq, ← dist_eq_norm]
      apply (hδ_uc _).le
      rw [dist_eq_norm]
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hsub : a • y₀ + b • y₁ - y₀ = b • (y₁ - y₀) := by
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq, sub_smul, one_smul, smul_sub]
        abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      calc b * ‖y₁ - y₀‖ ≤ 1 * ‖y₁ - y₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = ‖y₁ - y₀‖ := one_mul _
        _ < δ := hy_lt_δ
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_fd (convex_segment y₀ y₁)
      (left_mem_segment ℝ y₀ y₁) (right_mem_segment ℝ y₀ y₁)
    have hsplit : rem' τ = fderiv ℝ V.V y₀ (rem τ) + (g y₁ - g y₀) := by
      dsimp [rem', rem, g, y₁, y₀]
      rw [map_sub, map_sub]
      abel
    rw [hsplit]
    calc ‖fderiv ℝ V.V y₀ (rem τ) + (g y₁ - g y₀)‖
        ≤ ‖fderiv ℝ V.V y₀ (rem τ)‖ + ‖g y₁ - g y₀‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ V.V y₀‖ * ‖rem τ‖ + η * ‖y₁ - y₀‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) hmvt
      _ ≤ (V.lipConst : ℝ) * ‖rem τ‖ + η * (E * ‖h‖) :=
          add_le_add (mul_le_mul_of_nonneg_right (V.norm_fderiv_le y₀) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hy_diff hη_pos.le)
      _ = (V.lipConst : ℝ) * ‖rem τ‖ + η * E * ‖h‖ := by ring
  -- Bound `gronwallBound 0 K (η * E * ‖h‖) |t| ≤ c * ‖h‖`!
  have hgron_bound : gronwallBound 0 V.lipConst (η * E * ‖h‖) |t| ≤ c * ‖h‖ := by
    have ht_le : |t| ≤ T := ht.le
    have hK0 : (0 : ℝ) ≤ V.lipConst := V.lipConst.coe_nonneg
    have hε0 : 0 ≤ η * E * ‖h‖ := by positivity
    have hgb_le : gronwallBound 0 V.lipConst (η * E * ‖h‖) |t| ≤ (η * E * ‖h‖) * T * E := by
      unfold gronwallBound
      split_ifs with hK
      · rw [zero_add]
        have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
        calc η * E * ‖h‖ * |t| ≤ η * E * ‖h‖ * T := mul_le_mul_of_nonneg_left ht_le hε0
          _ ≤ η * E * ‖h‖ * T * E := le_mul_of_one_le_right (by positivity) hE1
      · rw [zero_mul, zero_add]
        have hK_pos : (0 : ℝ) < V.lipConst := lt_of_le_of_ne hK0 (Ne.symm hK)
        -- Use `exp(u) - 1 ≤ u * exp(u)` for `u = K * |t| ≥ 0`!
        have hexp_ineq : Real.exp (V.lipConst * |t|) - 1 ≤ (V.lipConst * |t|) * Real.exp (V.lipConst * |t|) := by
          have h1 := Real.add_one_le_exp (-(V.lipConst * |t|))
          have h2 : (1 - V.lipConst * |t|) * Real.exp (V.lipConst * |t|) ≤ 1 := by
            have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (V.lipConst * |t|)).le
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
            linarith
          linarith
        have hdiv : (Real.exp (V.lipConst * |t|) - 1) / (V.lipConst : ℝ) ≤ |t| * Real.exp (V.lipConst * |t|) := by
          rw [div_le_iff₀ hK_pos]
          linarith
        have hmul_le : η * E * ‖h‖ / (V.lipConst : ℝ) * (Real.exp (V.lipConst * |t|) - 1) ≤
            (η * E * ‖h‖) * (|t| * Real.exp (V.lipConst * |t|)) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hdiv hε0
        have hprod_le : |t| * Real.exp (V.lipConst * |t|) ≤ T * E :=
          mul_le_mul ht_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le hK0))
            (Real.exp_pos _).le hT_pos.le
        calc η * E * ‖h‖ / (V.lipConst : ℝ) * (Real.exp (V.lipConst * |t|) - 1)
            ≤ (η * E * ‖h‖) * (|t| * Real.exp (V.lipConst * |t|)) := hmul_le
          _ ≤ (η * E * ‖h‖) * (T * E) := mul_le_mul_of_nonneg_left hprod_le hε0
          _ = (η * E * ‖h‖) * T * E := by ring
    have hfinal : (η * E * ‖h‖) * T * E ≤ c * ‖h‖ := by
      have hden_pos : 0 < E * (T + 1) * E + 1 := by positivity
      have hcoeff : η * (E * T * E) ≤ c := by
        dsimp [η]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        have h1 : E * T * E ≤ E * (T + 1) * E + 1 := by nlinarith
        exact mul_le_mul_of_nonneg_left h1 hc.le
      calc (η * E * ‖h‖) * T * E = (η * (E * T * E)) * ‖h‖ := by ring
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg h)
    exact hgb_le.trans hfinal
  -- Apply Grönwall on `[0, t]` (if `t ≥ 0`) or `[0, -t]` (if `t ≤ 0`)!
  rcases le_total 0 t with ht0 | ht0
  · have hsub_Ioo : Set.Icc 0 t ⊆ Set.Ioo (-T) T := fun s hs =>
      ⟨by linarith [hs.1, hT_pos], lt_of_le_of_lt hs.2 (by rwa [abs_of_nonneg ht0] at ht)⟩
    have hgb := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := rem) (f' := rem') (δ := 0) (K := V.lipConst) (ε := η * E * ‖h‖) (a := 0) (b := t)
      (HasDerivAt.continuousOn fun s hs => hrem_deriv s (hsub_Ioo hs))
      (fun s hs => (hrem_deriv s (hsub_Ioo (Ico_subset_Icc_self hs))).hasDerivWithinAt)
      (by rw [hrem0, norm_zero])
      (fun s hs => hrem_est s (hsub_Ioo (Ico_subset_Icc_self hs)))
      t ⟨ht0, le_rfl⟩
    rw [sub_zero] at hgb
    rw [abs_of_nonneg ht0] at hgron_bound
    exact hgb.trans hgron_bound
  · let rem_rev : ℝ → Euc n := fun s => rem (-s)
    let rem_rev' : ℝ → Euc n := fun s => -(rem' (-s))
    have hsub_Ioo : Set.Icc 0 (-t) ⊆ Set.Ioo (-T) T := fun s hs =>
      ⟨by linarith [hs.1, hT_pos], lt_of_le_of_lt hs.2 (by rwa [abs_of_nonpos ht0] at ht)⟩
    have hneg_Ioo : ∀ s ∈ Set.Icc 0 (-t), -s ∈ Set.Ioo (-T) T := fun s hs => by
      have h1 := hsub_Ioo hs
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    have hrr_deriv : ∀ s ∈ Set.Icc 0 (-t), HasDerivAt rem_rev (rem_rev' s) s := fun s hs => by
      have h1 := (hrem_deriv (-s) (hneg_Ioo s hs)).scomp s (hasDerivAt_neg s)
      simpa [rem_rev, rem_rev', Function.comp_def, neg_one_smul] using h1
    have hgb := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := rem_rev) (f' := rem_rev') (δ := 0) (K := V.lipConst) (ε := η * E * ‖h‖) (a := 0) (b := -t)
      (HasDerivAt.continuousOn hrr_deriv)
      (fun s hs => (hrr_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [rem_rev, hrem0])
      (fun s hs => by
        rw [show ‖rem_rev' s‖ = ‖rem' (-s)‖ from norm_neg _]
        exact hrem_est (-s) (hneg_Ioo s (Ico_subset_Icc_self hs)))
      (-t) ⟨neg_nonneg.mpr ht0, le_rfl⟩
    rw [sub_zero] at hgb
    simp only [rem_rev, neg_neg] at hgb
    rw [abs_of_nonpos ht0] at hgron_bound
    exact hgb.trans hgron_bound

/-- **Spatial `C^k` Smoothness of Autonomous Compactly Supported ODE Flows (All `k : ℕ`)**:
Inductive bootstrap using `augVF V R` and `contDiff_succ_iff_fderiv`! -/
theorem contDiff_flow_nat (k : ℕ) :
    ∀ {n : ℕ} (V : SmoothCompactVF n) (t : ℝ), ContDiff ℝ (k : WithTop ℕ∞) (V.flow t) := by
  induction k with
  | zero =>
    intro n V t
    exact contDiff_zero.mpr (V.flow_continuous t)
  | succ k ih =>
    intro n V t
    let T : ℝ := |t| + 1
    have ht : |t| < T := by dsimp [T]; linarith
    let R : ℝ := Real.exp (V.lipConst * T) + 1
    have hR : Real.exp (V.lipConst * T) < R := by dsimp [R]; linarith
    have hR_pos : 0 < R := lt_trans (Real.exp_pos _) hR
    have hfd_eq : ∀ x : Euc n,
        HasFDerivAt (V.flow t)
          (clmFromBasis n fun j =>
            (eucSplit n n ((V.augVF R hR_pos).flow t
              ((eucSplit n n).symm (x, EuclideanSpace.single j (1 : ℝ))))).2) x :=
      fun x => V.hasFDerivAt_flow t x ht hR
    have hdiff : Differentiable ℝ (V.flow t) := fun x => (hfd_eq x).differentiableAt
    have hfderiv_fun : fderiv ℝ (V.flow t) = fun x : Euc n =>
        clmFromBasis n fun j =>
          (eucSplit n n ((V.augVF R hR_pos).flow t
            ((eucSplit n n).symm (x, EuclideanSpace.single j (1 : ℝ))))).2 :=
      funext fun x => (hfd_eq x).fderiv
    have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = ((k : WithTop ℕ∞) + 1) := by norm_cast
    rw [hcast, contDiff_succ_iff_fderiv]
    refine ⟨hdiff, fun htop => by simp at htop, ?_⟩
    rw [hfderiv_fun]
    have hW_cd : ContDiff ℝ (k : WithTop ℕ∞) ((V.augVF R hR_pos).flow t) :=
      ih (V.augVF R hR_pos) t
    refine (clmFromBasis n).contDiff.of_le le_top |>.comp (contDiff_pi.mpr fun j => ?_)
    have hin : ContDiff ℝ (k : WithTop ℕ∞)
        (fun x : Euc n => (eucSplit n n).symm (x, EuclideanSpace.single j (1 : ℝ))) :=
      ((eucSplit n n).symm.contDiff.of_le le_top).comp (contDiff_id.prodMk contDiff_const)
    exact (contDiff_snd.comp ((eucSplit n n).contDiff.of_le le_top)).comp (hW_cd.comp hin)

/-- **Full Spatial `C^∞` Dependence of Autonomous Compactly Supported ODE Flows in `Euc n`**! -/
theorem contDiff_flow (t : ℝ) : ContDiff ℝ ∞ (V.flow t) :=
  contDiff_infty.mpr fun k => contDiff_flow_nat k V t

/-- **Full Joint `C^∞` Dependence `(t, x) ↦ V.flow t x` on `ℝ × Euc n`**:
Constructed via the time-rescaled compactly supported `SmoothCompactVF (1 + n)`
`(τ, x) ↦ (0, χ_T(τ) * τ • V(x))` evaluated at unit time `s = 1`! -/
theorem contDiff_flow_joint : ContDiff ℝ ∞ (fun p : ℝ × Euc n => V.flow p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t₀, x₀⟩
  let T : ℝ := |t₀| + 1
  have hT_pos : 0 < T := by positivity
  let χ : ContDiffBump (0 : ℝ) :=
    { rIn := T, rOut := T + 1, rIn_pos := hT_pos, rIn_lt_rOut := by linarith }
  let toEuc1 : ℝ ≃L[ℝ] Euc 1 :=
    ({ toFun := fun r => WithLp.toLp 2 fun _ : Fin 1 => r
       invFun := fun v => v 0
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => rfl
       right_inv := fun v => by ext i; fin_cases i; rfl } : ℝ ≃ₗ[ℝ] Euc 1).toContinuousLinearEquiv
  let pairU : Euc 1 × Euc n → Euc 1 × Euc n := fun q =>
    (0, (χ (q.1 0) * q.1 0) • V.V q.2)
  let U : SmoothCompactVF (1 + n) :=
    { V := fun z => (eucSplit 1 n).symm (pairU (eucSplit 1 n z))
      supp := (eucSplit 1 n).symm ''
        ((toEuc1 '' Metric.closedBall (0 : ℝ) (T + 1)) ×ˢ V.supp)
      isCompact_supp :=
        (((isCompact_closedBall (0 : ℝ) (T + 1)).image toEuc1.continuous).prod V.isCompact_supp).image
          (eucSplit 1 n).symm.continuous
      contDiff_V := by
        have hq0 : ContDiff ℝ ∞ (fun q : Euc 1 × Euc n => q.1 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst
        have h2 : ContDiff ℝ ∞ (fun q : Euc 1 × Euc n => (χ (q.1 0) * q.1 0) • V.V q.2) :=
          ((χ.contDiff.comp hq0).mul hq0).smul (V.contDiff_V.comp contDiff_snd)
        exact (eucSplit 1 n).symm.contDiff.comp ((contDiff_const.prodMk h2).comp (eucSplit 1 n).contDiff)
      vanish_outside := fun z hz => by
        let q := eucSplit 1 n z
        have hq_not : q ∉ (toEuc1 '' Metric.closedBall (0 : ℝ) (T + 1)) ×ˢ V.supp := fun hq =>
          hz ⟨q, hq, (eucSplit 1 n).symm_apply_apply z⟩
        have hp0 : pairU q = (0, 0) := by
          rw [Set.mem_prod, not_and_or] at hq_not
          rcases hq_not with h1 | h2
          · have hnot_cb : q.1 0 ∉ Metric.closedBall (0 : ℝ) (T + 1) := by
              intro hcb
              apply h1
              refine ⟨q.1 0, hcb, ?_⟩
              ext i; fin_cases i; rfl
            rw [Metric.mem_closedBall, not_le] at hnot_cb
            simp [pairU, χ.zero_of_le_dist hnot_cb.le]
          · simp [pairU, V.vanish_outside q.2 h2]
        change (eucSplit 1 n).symm (pairU q) = 0
        rw [hp0]
        exact map_zero (eucSplit 1 n).symm }
  let Φ_U : ℝ × Euc n → Euc n := fun p =>
    (eucSplit 1 n (U.flow 1 ((eucSplit 1 n).symm (toEuc1 p.1, p.2)))).2
  have hΦ_U_cd : ContDiff ℝ ∞ Φ_U := by
    have hin : ContDiff ℝ ∞ (fun p : ℝ × Euc n => (eucSplit 1 n).symm (toEuc1 p.1, p.2)) :=
      (eucSplit 1 n).symm.contDiff.comp ((toEuc1.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    exact (contDiff_snd.comp (eucSplit 1 n).contDiff).comp ((U.contDiff_flow 1).comp hin)
  have hopen : IsOpen (Set.Ioo (-T) T ×ˢ (Set.univ : Set (Euc n))) :=
    isOpen_Ioo.prod isOpen_univ
  have hmem : (t₀, x₀) ∈ Set.Ioo (-T) T ×ˢ (Set.univ : Set (Euc n)) :=
    ⟨abs_lt.mp (by dsimp [T]; linarith), trivial⟩
  have hev : (fun p : ℝ × Euc n => V.flow p.1 p.2) =ᶠ[𝓝 (t₀, x₀)] Φ_U := by
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have hχp : χ p.1 = 1 := by
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact (abs_lt.mpr hp.1).le
    let γ : ℝ → Euc (1 + n) := fun s => (eucSplit 1 n).symm (toEuc1 p.1, V.flow (s * p.1) p.2)
    have hγ_eq : γ = fun s => U.flow s ((eucSplit 1 n).symm (toEuc1 p.1, p.2)) := by
      refine U.flow_unique (by simp [γ]) fun s => ?_
      have hmul : HasDerivAt (fun τ : ℝ => τ * p.1) p.1 s := by
        simpa using (hasDerivAt_id s).mul_const p.1
      have h1 : HasDerivAt (fun τ => V.flow (τ * p.1) p.2) (p.1 • V.V (V.flow (s * p.1) p.2)) s := by
        have hcomp := (V.flow_hasDerivAt (s * p.1) p.2).scomp s hmul
        simpa [Function.comp_def] using hcomp
      have h2 : HasDerivAt (fun τ => (toEuc1 p.1, V.flow (τ * p.1) p.2))
          ((0 : Euc 1), p.1 • V.V (V.flow (s * p.1) p.2)) s :=
        (hasDerivAt_const s (toEuc1 p.1)).prodMk h1
      have h3 := (eucSplit 1 n).symm.hasFDerivAt.comp_hasDerivAt s h2
      have hval : ((eucSplit 1 n).symm : Euc 1 × Euc n →L[ℝ] Euc (1 + n))
          ((0 : Euc 1), p.1 • V.V (V.flow (s * p.1) p.2)) = U.V (γ s) := by
        change (eucSplit 1 n).symm ((0 : Euc 1), p.1 • V.V (V.flow (s * p.1) p.2)) =
          (eucSplit 1 n).symm (pairU (eucSplit 1 n (γ s)))
        congr 1
        have hq : eucSplit 1 n (γ s) = (toEuc1 p.1, V.flow (s * p.1) p.2) :=
          (eucSplit 1 n).apply_symm_apply _
        rw [hq]
        change ((0 : Euc 1), p.1 • V.V (V.flow (s * p.1) p.2)) =
          ((0 : Euc 1), (χ p.1 * p.1) • V.V (V.flow (s * p.1) p.2))
        rw [hχp, one_mul]
      rw [hval] at h3
      exact h3
    have h1 := congrFun hγ_eq 1
    dsimp only [γ] at h1
    change V.flow p.1 p.2 = (eucSplit 1 n (U.flow 1 ((eucSplit 1 n).symm (toEuc1 p.1, p.2)))).2
    rw [← h1, eucSplit_symm_snd, one_mul]
  exact hΦ_U_cd.contDiffAt.congr_of_eventuallyEq hev

end SmoothCompactVF

end SmoothCompactVFSection

/-! ## Part 2 — Smooth Manifold Vector Fields & Global `C^∞` Compact-Support Flows -/

section SmoothManifoldFlows

/-- Coordinate representation of a tangent vector field `X` in an `OpenPartialHomeomorph` chart `e`:
sends `y ∈ e.target` to `de_{e⁻¹(y)}(X(e⁻¹(y))) ∈ Euc n`. -/
def chartVec {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (e : OpenPartialHomeomorph M (Euc n))
    (X : ∀ x : M, TangentSpace (𝓘(ℝ, Euc n)) x) (y : Euc n) : Euc n :=
  tangentSpaceCastModel (𝓘(ℝ, Euc n)) (e (e.symm y))
    (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e (e.symm y) (X (e.symm y)))

/-- A `C^∞` vector field on a smooth `n`-manifold `M`: a section of the tangent bundle whose
coordinate representation `chartVec e X` is `C^∞` on `e.target` for every chart `e` in the
maximal `C^∞` atlas. -/
structure SmoothVectorField (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓘(ℝ, Euc n)) ∞ M] where
  toFun : ∀ x : M, TangentSpace (𝓘(ℝ, Euc n)) x
  smooth_chartVec : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M,
    ContDiffOn ℝ ∞ (chartVec e toFun) e.target

namespace SmoothVectorField

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓘(ℝ, Euc n)) ∞ M]

/-- Directional / Lie derivative `X(f)(x) = df_x(X_x)` of a scalar function `f : M → ℝ` along `X`. -/
def lieDeriv (X : SmoothVectorField n M) (f : M → ℝ) (x : M) : ℝ :=
  mfderivReal n f x (X.toFun x)

omit [IsManifold (𝓘(ℝ, Euc n)) ∞ M] in
lemma chartVec_eq_raw (e : OpenPartialHomeomorph M (Euc n))
    (X : ∀ x : M, TangentSpace (𝓘(ℝ, Euc n)) x) (y : Euc n) :
    chartVec e X y = mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e (e.symm y) (X (e.symm y)) := rfl

omit [IsManifold (𝓘(ℝ, Euc n)) ∞ M] in
private lemma mfderiv_euc_congr_eventuallyEq {k : ℕ} {f g : M → Euc k} {x : M}
    (h : f =ᶠ[𝓝 x] g) (v : TangentSpace (𝓘(ℝ, Euc n)) x) :
    mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc k)) f x v =
      mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc k)) g x v := by
  have h1 := h.mfderiv_eq (I := 𝓘(ℝ, Euc n)) (I' := 𝓘(ℝ, Euc k))
  exact congrArg (fun L => L v) h1

omit [IsManifold (𝓘(ℝ, Euc n)) ∞ M] in
private lemma mfderiv_real_congr_eventuallyEq {f g : M → ℝ} {x : M}
    (h : f =ᶠ[𝓝 x] g) (v : TangentSpace (𝓘(ℝ, Euc n)) x) :
    mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f x v =
      mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) g x v := by
  have h1 := h.mfderiv_eq (I := 𝓘(ℝ, Euc n)) (I' := 𝓘(ℝ, ℝ))
  exact congrArg (fun L => L v) h1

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

omit [IsManifold (𝓘(ℝ, Euc n)) ∞ M] in
/-- **Chart-Change Law for `chartVec`**:
For any two charts `e₁, e₂` in the maximal atlas and any `y ∈ e₁.target` with `e₁.symm y ∈ e₂.source`,
`chartVec e₂ X (e₂ (e₁.symm y)) = fderiv ℝ (e₂ ∘ e₁.symm) y (chartVec e₁ X y)`! -/
theorem chartVec_change (X : ∀ x : M, TangentSpace (𝓘(ℝ, Euc n)) x)
    {e₁ e₂ : OpenPartialHomeomorph M (Euc n)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    {y : Euc n} (hy₁ : y ∈ e₁.target) (hy₂ : e₁.symm y ∈ e₂.source) :
    chartVec e₂ X (e₂ (e₁.symm y)) = fderiv ℝ (e₂ ∘ e₁.symm) y (chartVec e₁ X y) := by
  let x : M := e₁.symm y
  have hx₁ : x ∈ e₁.source := e₁.map_target hy₁
  have he₁x : e₁ x = y := e₁.right_inv hy₁
  have he₂_left : e₂.symm (e₂ x) = x := e₂.left_inv hy₂
  have hcomp_ev : e₂ =ᶠ[𝓝 x] (e₂ ∘ e₁.symm) ∘ e₁ := by
    filter_upwards [e₁.open_source.mem_nhds hx₁] with z hz
    simp only [Function.comp_apply, e₁.left_inv hz]
  have he₁_diff : MDifferentiableAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e₁ x :=
    ((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds hx₁)).mdifferentiableAt
      (by simp)
  have he₂₁_diff : MDifferentiableAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) (e₂ ∘ e₁.symm) (e₁ x) := by
    rw [he₁x]
    have h1 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e₁.symm y :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_target.mem_nhds hy₁)
    have h2 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e₂ x :=
      (contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_source.mem_nhds hy₂)
    exact (h2.comp y h1).mdifferentiableAt (by simp)
  have hcast : ∀ {z₁ z₂ : M} (h : z₁ = z₂),
      (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e₂ z₁ (X z₁) : Euc n) =
        (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e₂ z₂ (X z₂) : Euc n) := by
    intro z₁ z₂ h; subst h; rfl
  change (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e₂ (e₂.symm (e₂ x)) (X (e₂.symm (e₂ x))) : Euc n) = _
  rw [hcast he₂_left, mfderiv_euc_congr_eventuallyEq hcomp_ev (X x)]
  have hcomp := mfderiv_comp x he₂₁_diff he₁_diff
  have hval : (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ((e₂ ∘ e₁.symm) ∘ e₁) x (X x) : Euc n) =
      (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) (e₂ ∘ e₁.symm) (e₁ x)
        (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e₁ x (X x)) : Euc n) :=
    congrArg (fun L => L (X x)) hcomp
  rw [hval, mfderiv_model_eq_fderiv, he₁x]
  rfl

/-- Coordinate formula for the Lie derivative:
`lieDeriv X f (e.symm y) = fderiv ℝ (f ∘ e.symm) y (chartVec e X y)`. -/
theorem lieDeriv_chart (X : SmoothVectorField n M) {f : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {e : OpenPartialHomeomorph M (Euc n)}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    {y : Euc n} (hy : y ∈ e.target) :
    X.lieDeriv f (e.symm y) = fderiv ℝ (f ∘ e.symm) y (chartVec e X.toFun y) := by
  let x : M := e.symm y
  have hx : x ∈ e.source := e.map_target hy
  have hex : e x = y := e.right_inv hy
  have hcomp_ev : f =ᶠ[𝓝 x] (f ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    simp only [Function.comp_apply, e.left_inv hz]
  have he_diff : MDifferentiableAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e x :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hfe_diff : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e x) := by
    rw [hex]
    have h1 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e.symm y :=
      (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hy)
    exact ((hf x).comp y h1).mdifferentiableAt (by simp)
  change (mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f x (X.toFun x) : ℝ) = _
  rw [mfderiv_real_congr_eventuallyEq hcomp_ev (X.toFun x)]
  have hcomp := mfderiv_comp x hfe_diff he_diff
  have hval : (mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ((f ∘ e.symm) ∘ e) x (X.toFun x) : ℝ) =
      (mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e x)
        (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e x (X.toFun x)) : ℝ) :=
    congrArg (fun L => L (X.toFun x)) hcomp
  rw [hval, mfderiv_model_eq_fderiv, hex]
  rfl

/-- The Lie derivative of a `C^∞` function along a `C^∞` vector field is `C^∞`! -/
theorem contMDiff_lieDeriv (X : SmoothVectorField n M) {f : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (X.lieDeriv f) := by
  intro x
  let e := chartAt (Euc n) x
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ e.source := mem_chart_source (Euc n) x
  have hex : e x ∈ e.target := e.map_source hx
  have hfe_sm : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    contDiffOn_comp_chart_symm le_rfl he hf
  have hfd_sm : ContDiffOn ℝ ∞ (fderiv ℝ (f ∘ e.symm)) e.target :=
    hfe_sm.fderiv_of_isOpen e.open_target (by simp)
  have hprod_sm : ContDiffOn ℝ ∞ (fun y : Euc n => fderiv ℝ (f ∘ e.symm) y (chartVec e X.toFun y)) e.target :=
    hfd_sm.clm_apply (X.smooth_chartVec e he)
  have hcomp_sm : ContMDiffAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞
      (fun z : M => fderiv ℝ (f ∘ e.symm) (e z) (chartVec e X.toFun (e z))) x :=
    (hprod_sm.contDiffAt (e.open_target.mem_nhds hex)).contMDiffAt.comp x
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx))
  refine hcomp_sm.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  have hz_tgt : e z ∈ e.target := e.map_source hz
  have h1 := X.lieDeriv_chart hf he hz_tgt
  rwa [e.left_inv hz] at h1

/-- Zero smooth vector field. -/
def zero : SmoothVectorField n M where
  toFun := fun _ => 0
  smooth_chartVec := fun e _ => by
    have h0 : chartVec e (fun _ : M => (0 : TangentSpace (𝓘(ℝ, Euc n)) _)) = fun _ => 0 := by
      funext y
      exact map_zero (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e (e.symm y))
    rw [h0]
    exact contDiffOn_const

/-- Scalar multiplication of a smooth vector field by a `C^∞` scalar function `ρ : M → ℝ`. -/
def smul (ρ : M → ℝ) (hρ : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ)
    (X : SmoothVectorField n M) : SmoothVectorField n M where
  toFun := fun x => ρ x • X.toFun x
  smooth_chartVec := fun e he => by
    have hEq : chartVec e (fun x => ρ x • X.toFun x) =
        fun y => ρ (e.symm y) • chartVec e X.toFun y := by
      funext y
      change mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e (e.symm y) (ρ (e.symm y) • X.toFun (e.symm y)) = _
      rw [map_smul]
      rfl
    rw [hEq]
    exact (contDiffOn_comp_chart_symm le_rfl he hρ).smul (X.smooth_chartVec e he)

/-- Pointwise sum of two smooth vector fields. -/
def add (X Y : SmoothVectorField n M) : SmoothVectorField n M where
  toFun := fun x => X.toFun x + Y.toFun x
  smooth_chartVec := fun e he => by
    have hEq : chartVec e (fun x => X.toFun x + Y.toFun x) =
        fun y => chartVec e X.toFun y + chartVec e Y.toFun y := by
      funext y
      change mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e (e.symm y) (X.toFun (e.symm y) + Y.toFun (e.symm y)) = _
      rw [map_add]
      rfl
    rw [hEq]
    exact (X.smooth_chartVec e he).add (Y.smooth_chartVec e he)

/-- Pointwise negation of a smooth vector field. -/
def neg (X : SmoothVectorField n M) : SmoothVectorField n M :=
  smul (fun _ => (-1 : ℝ)) contMDiff_const X

lemma lieDeriv_smul (ρ : M → ℝ) (hρ : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ)
    (X : SmoothVectorField n M) (f : M → ℝ) (x : M) :
    (smul ρ hρ X).lieDeriv f x = ρ x * X.lieDeriv f x := by
  unfold lieDeriv smul
  dsimp only
  rw [map_smul, smul_eq_mul]

lemma lieDeriv_add (X Y : SmoothVectorField n M) (f : M → ℝ) (x : M) :
    (add X Y).lieDeriv f x = X.lieDeriv f x + Y.lieDeriv f x := by
  unfold lieDeriv add
  dsimp only
  rw [map_add]

/-- Pushforward of a `C^∞` Euclidean vector field `v : Euc n → Euc n` along a `C^∞` chart `e`
multiplied by a `C^∞` cutoff `χ : M → ℝ` vanishing outside a closed subset `K_supp ⊆ e.source`! -/
def pushforwardChart [T2Space M]
    (e : OpenPartialHomeomorph M (Euc n))
    (he_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e e.source)
    (hes_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e.symm e.target)
    (v : Euc n → Euc n) (hv_sm : ContDiff ℝ ∞ v)
    (χ : M → ℝ) (hχ_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ χ)
    (K_supp : Set M) (hK_closed : IsClosed K_supp) (hK_sub : K_supp ⊆ e.source)
    (hχ_van : ∀ x ∉ K_supp, χ x = 0) :
    SmoothVectorField n M := by
  classical
  let raw : ∀ x : M, TangentSpace (𝓘(ℝ, Euc n)) x := fun x =>
    if hx : x ∈ e.source then
      χ x • (e.left_inv hx ▸
        (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e.symm (e x) (v (e x)) :
          TangentSpace (𝓘(ℝ, Euc n)) (e.symm (e x))))
    else 0
  have hraw_out : ∀ x ∉ K_supp, raw x = 0 := fun x hx => by
    unfold raw
    split_ifs with hxe
    · rw [hχ_van x hx, zero_smul]
    · rfl
  have hraw_chart : ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M,
      ContDiffOn ℝ ∞ (chartVec e' raw) e'.target := by
    intro e' he' y hy
    refine ContDiffAt.contDiffWithinAt ?_
    let x : M := e'.symm y
    have hx' : x ∈ e'.source := e'.map_target hy
    by_cases hxK : x ∈ K_supp
    · have hxe : x ∈ e.source := hK_sub hxK
      let U : Set (Euc n) := e'.target ∩ (e'.symm ⁻¹' e.source)
      have hU_open : IsOpen U :=
        e'.continuousOn_symm.isOpen_inter_preimage e'.open_target e.open_source
      have hyU : y ∈ U := ⟨hy, hxe⟩
      have htrans_sm : ContDiffOn ℝ ∞ (e' ∘ e.symm) (e '' (e.source ∩ e'.source)) := by
        refine ContMDiffOn.contDiffOn ?_
        exact (contMDiffOn_of_mem_maximalAtlas he').comp
          (hes_sm.mono fun z hz => by
            rcases hz with ⟨w, hw, rfl⟩; exact e.map_source hw.1)
          (fun z hz => by
            rcases hz with ⟨w, hw, rfl⟩
            change e.symm (e w) ∈ e'.source
            rw [e.left_inv hw.1]
            exact hw.2)
      have he_e'_sm : ContDiffOn ℝ ∞ (e ∘ e'.symm) U := by
        refine ContMDiffOn.contDiffOn ?_
        exact he_sm.comp ((contMDiffOn_symm_of_mem_maximalAtlas he').mono inter_subset_left)
          (fun _ hz => hz.2)
      let g : Euc n → Euc n := fun z =>
        χ (e'.symm z) • fderiv ℝ (e' ∘ e.symm) (e (e'.symm z)) (v (e (e'.symm z)))
      have hg_sm : ContDiffAt ℝ ∞ g y := by
        have h1 : ContDiffAt ℝ ∞ (χ ∘ e'.symm) y :=
          (contDiffOn_comp_chart_symm le_rfl he' hχ_sm).contDiffAt (e'.open_target.mem_nhds hy)
        have h2 : ContDiffAt ℝ ∞ (e ∘ e'.symm) y :=
          he_e'_sm.contDiffAt (hU_open.mem_nhds hyU)
        have hopen_img : IsOpen (e '' (e.source ∩ e'.source)) :=
          e.isOpen_image_of_subset_source (e.open_source.inter e'.open_source) inter_subset_left
        have h3 : ContDiffAt ℝ ∞ (fderiv ℝ (e' ∘ e.symm)) (e (e'.symm y)) :=
          (htrans_sm.fderiv_of_isOpen hopen_img (by simp)).contDiffAt
            (hopen_img.mem_nhds ⟨x, ⟨hxe, hx'⟩, rfl⟩)
        have h4 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (e' ∘ e.symm) (e (e'.symm z))) y :=
          h3.comp y h2
        have h5 : ContDiffAt ℝ ∞ (fun z => v (e (e'.symm z))) y :=
          hv_sm.contDiffAt.comp y h2
        exact h1.smul (h4.clm_apply h5)
      refine hg_sm.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hyU] with z hz
      have hze : e'.symm z ∈ e.source := hz.2
      have hz' : e'.symm z ∈ e'.source := e'.map_target hz.1
      have hleft : e.symm (e (e'.symm z)) = e'.symm z := e.left_inv hze
      have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc n)) w₁),
          mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e' w₂ (h ▸ u) =
            mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e' w₁ u := by
        intro w₁ w₂ h; subst h; intro u; rfl
      change mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e' (e'.symm z) (raw (e'.symm z)) = g z
      simp only [raw, hze, ↓reduceDIte, map_smul]
      rw [hcast hleft]
      have hes_diff : MDifferentiableAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e.symm (e (e'.symm z)) :=
        (hes_sm.contMDiffAt (e.open_target.mem_nhds (e.map_source hze))).mdifferentiableAt (by simp)
      have he'_diff : MDifferentiableAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e' (e.symm (e (e'.symm z))) := by
        rw [hleft]
        exact ((contMDiffOn_of_mem_maximalAtlas he').contMDiffAt (e'.open_source.mem_nhds hz')).mdifferentiableAt
          (by simp)
      have hcomp := mfderiv_comp (e (e'.symm z)) he'_diff hes_diff
      have hmf_eq : (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e' (e.symm (e (e'.symm z)))
          (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e.symm (e (e'.symm z)) (v (e (e'.symm z)))) : Euc n) =
          fderiv ℝ (e' ∘ e.symm) (e (e'.symm z)) (v (e (e'.symm z))) := by
        have h1 : (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) (e' ∘ e.symm) (e (e'.symm z))
            (v (e (e'.symm z))) : Euc n) =
            (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e' (e.symm (e (e'.symm z)))
              (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e.symm (e (e'.symm z)) (v (e (e'.symm z)))) : Euc n) :=
          congrArg (fun L => L (v (e (e'.symm z)))) hcomp
        rw [← h1, mfderiv_model_eq_fderiv]
        rfl
      rw [hmf_eq]
      rfl
    · have hU_open : IsOpen (e'.target ∩ e'.symm ⁻¹' K_suppᶜ) :=
        e'.continuousOn_symm.isOpen_inter_preimage e'.open_target hK_closed.isOpen_compl
      have hyU : y ∈ e'.target ∩ e'.symm ⁻¹' K_suppᶜ := ⟨hy, hxK⟩
      refine contDiffAt_const (c := (0 : Euc n)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hyU] with z hz
      change mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e' (e'.symm z) (raw (e'.symm z)) = 0
      rw [hraw_out (e'.symm z) hz.2, map_zero]
  exact ⟨raw, hraw_chart⟩

/-! ### Manifold Integral Curves, Uniqueness & Global `C^∞` Compact-Support Flow -/

/-- A curve `γ : ℝ → M` is an integral curve of `X : SmoothVectorField n M` on an open interval
`I : Set ℝ` if it is continuous on `I` and satisfies `d/dt (e (γ t)) = chartVec e X (e (γ t))`
in every chart `e` of the maximal atlas whenever `γ t ∈ e.source`. -/
def IsIntegralCurve (X : SmoothVectorField n M) (γ : ℝ → M) (I : Set ℝ) : Prop :=
  ContinuousOn γ I ∧
  ∀ t ∈ I, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M,
    γ t ∈ e.source → HasDerivAt (fun τ => e (γ τ)) (chartVec e X.toFun (e (γ t))) t

/-- Checking the ODE at `t` in ANY ONE chart `e₁` around `γ t` implies it in EVERY chart `e₂`
around `γ t`! -/
lemma hasDerivAt_chart_of_chart (X : SmoothVectorField n M) {γ : ℝ → M} {t : ℝ}
    {e₁ e₂ : OpenPartialHomeomorph M (Euc n)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (hγ_cont : ContinuousAt γ t) (h1 : γ t ∈ e₁.source) (h2 : γ t ∈ e₂.source)
    (hd₁ : HasDerivAt (fun τ => e₁ (γ τ)) (chartVec e₁ X.toFun (e₁ (γ t))) t) :
    HasDerivAt (fun τ => e₂ (γ τ)) (chartVec e₂ X.toFun (e₂ (γ t))) t := by
  have hy₁ : e₁ (γ t) ∈ e₁.target := e₁.map_source h1
  have hy₂ : e₁.symm (e₁ (γ t)) ∈ e₂.source := by rwa [e₁.left_inv h1]
  have htrans_sm : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ (e₂ ∘ e₁.symm) (e₁ (γ t)) :=
    ((contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_source.mem_nhds hy₂)).comp _
      ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_target.mem_nhds hy₁))
  have htrans_fd : HasFDerivAt (e₂ ∘ e₁.symm) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ (γ t))) (e₁ (γ t)) :=
    (htrans_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hcomp := htrans_fd.comp_hasDerivAt t hd₁
  have hch := chartVec_change X.toFun he₁ he₂ hy₁ hy₂
  rw [e₁.left_inv h1] at hch
  rw [← hch] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hγ_cont.eventually (e₁.open_source.mem_nhds h1)] with τ hτ
  simp only [Function.comp_apply, e₁.left_inv hτ]

/-- **Chain Rule Along Integral Curves**:
For ANY `C^∞` scalar function `f : M → ℝ` and any integral curve `γ` of `X` on an open set `I`,
`d/dt (f (γ t)) = X.lieDeriv f (γ t)` for every `t ∈ I`! -/
theorem IsIntegralCurve.hasDerivAt_comp {X : SmoothVectorField n M} {γ : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (hγ : X.IsIntegralCurve γ I) {f : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun τ => f (γ τ)) (X.lieDeriv f (γ t)) t := by
  let e := chartAt (Euc n) (γ t)
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M := IsManifold.chart_mem_maximalAtlas (γ t)
  have hx : γ t ∈ e.source := mem_chart_source (Euc n) (γ t)
  have hy : e (γ t) ∈ e.target := e.map_source hx
  have hfe_fd : HasFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e (γ t))) (e (γ t)) :=
    ((contDiffOn_comp_chart_symm le_rfl he hf).contDiffAt
      (e.open_target.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
  have hd := hγ.2 t ht e he hx
  have hcomp := hfe_fd.comp_hasDerivAt t hd
  have hlie := X.lieDeriv_chart hf he hy
  rw [e.left_inv hx] at hlie
  rw [← hlie] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(hγ.1.continuousAt (hI.mem_nhds ht)).eventually (e.open_source.mem_nhds hx)] with τ hτ
  simp only [Function.comp_apply, e.left_inv hτ]

/-- Local cutoff of `chartVec e X` inside a closed ball `closedBall c r₂ ⊆ e.target` into a
`SmoothCompactVF n` agreeing identically with `chartVec e X` on `closedBall c r₁` (`0 < r₁ < r₂`). -/
def localChartVF (X : SmoothVectorField n M)
    {e : OpenPartialHomeomorph M (Euc n)}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (c : Euc n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hcb : Metric.closedBall c r₂ ⊆ e.target) :
    SmoothCompactVF n := by
  classical
  let b : ContDiffBump c :=
    { rIn := r₁, rOut := r₂, rIn_pos := hr₁, rIn_lt_rOut := hr₁₂ }
  exact
    { V := fun y => if y ∈ e.target then b y • chartVec e X.toFun y else 0
      supp := Metric.closedBall c r₂
      isCompact_supp := isCompact_closedBall c r₂
      contDiff_V := by
        rw [contDiff_iff_contDiffAt]
        intro y
        by_cases hy : y ∈ Metric.closedBall c r₂
        · have hyt : y ∈ e.target := hcb hy
          have hsm : ContDiffAt ℝ ∞ (fun z => b z • chartVec e X.toFun z) y :=
            b.contDiff.contDiffAt.smul ((X.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hyt))
          refine hsm.congr_of_eventuallyEq ?_
          filter_upwards [e.open_target.mem_nhds hyt] with z hz
          simp [hz]
        · refine contDiffAt_const (c := (0 : Euc n)) |>.congr_of_eventuallyEq ?_
          filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hy] with z hz
          have hdist : r₂ ≤ dist z c := by
            rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hz; exact hz.le
          simp [b.zero_of_le_dist hdist]
      vanish_outside := fun y hy => by
        have hdist : r₂ ≤ dist y c := by
          rw [Metric.mem_closedBall, not_le] at hy; exact hy.le
        simp [b.zero_of_le_dist hdist] }

lemma localChartVF_eq_on_ball (X : SmoothVectorField n M)
    {e : OpenPartialHomeomorph M (Euc n)}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (c : Euc n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hcb : Metric.closedBall c r₂ ⊆ e.target)
    {y : Euc n} (hy : y ∈ Metric.closedBall c r₁) :
    (X.localChartVF he c hr₁ hr₁₂ hcb).V y = chartVec e X.toFun y := by
  classical
  have hy2 : y ∈ Metric.closedBall c r₂ := Metric.closedBall_subset_closedBall hr₁₂.le hy
  have hyt : y ∈ e.target := hcb hy2
  let b : ContDiffBump c := { rIn := r₁, rOut := r₂, rIn_pos := hr₁, rIn_lt_rOut := hr₁₂ }
  change (if y ∈ e.target then b y • chartVec e X.toFun y else 0) = chartVec e X.toFun y
  simp [hyt, b.one_of_mem_closedBall hy]

/-- **Uniqueness of Manifold Integral Curves on Any Open Interval `Ioo a b`**! -/
theorem integralCurve_unique_of_Ioo [T2Space M]
    (X : SmoothVectorField n M) {γ₁ γ₂ : ℝ → M} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (h₁ : X.IsIntegralCurve γ₁ (Set.Ioo a b))
    (h₂ : X.IsIntegralCurve γ₂ (Set.Ioo a b))
    (heq : γ₁ t₀ = γ₂ t₀) :
    ∀ t ∈ Set.Ioo a b, γ₁ t = γ₂ t := by
  let S : Set ℝ := {t ∈ Set.Ioo a b | γ₁ t = γ₂ t}
  have hS_ne : S.Nonempty := ⟨t₀, ht₀, heq⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ⟨htI, hteq⟩
    let x : M := γ₁ t
    let e := chartAt (Euc n) x
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M := IsManifold.chart_mem_maximalAtlas x
    have hx : x ∈ e.source := mem_chart_source (Euc n) x
    have hy : e x ∈ e.target := e.map_source hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (e x) hy
    have hcb : Metric.closedBall (e x) (r / 2) ⊆ e.target :=
      (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
    let Vloc := X.localChartVF he (e x) (by positivity : 0 < r / 4) (by linarith) hcb
    let B : Set M := e.source ∩ e ⁻¹' Metric.ball (e x) (r / 4)
    have hB_open : IsOpen B := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hxB : x ∈ B := ⟨hx, Metric.mem_ball_self (by positivity)⟩
    have h1_ev : ∀ᶠ τ in 𝓝 t, τ ∈ Set.Ioo a b ∧ γ₁ τ ∈ B :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds htI)
        ((h₁.1.continuousAt (isOpen_Ioo.mem_nhds htI)).eventually (hB_open.mem_nhds hxB))
    have h2_ev : ∀ᶠ τ in 𝓝 t, γ₂ τ ∈ B :=
      (h₂.1.continuousAt (isOpen_Ioo.mem_nhds htI)).eventually (hB_open.mem_nhds (hteq ▸ hxB))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (h1_ev.and h2_ev)
    refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)) ?_
    intro s hs
    have hs_ball : ∀ τ ∈ Set.Ioo (t - δ) (t + δ), (τ ∈ Set.Ioo a b ∧ γ₁ τ ∈ B) ∧ γ₂ τ ∈ B := fun τ hτ =>
      hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have ht_in : t ∈ Set.Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
    have hode : e (γ₁ s) = e (γ₂ s) :=
      ODE_solution_unique_of_mem_Ioo
        (v := fun _ z => Vloc.V z) (s := fun _ => Set.univ) (K := Vloc.lipConst)
        (fun _ _ => Vloc.lipschitzWith.lipschitzOnWith)
        ht_in
        (fun τ hτ => by
          have hτB := (hs_ball τ hτ).1
          have hd := h₁.2 τ hτB.1 e he hτB.2.1
          have hVeq : Vloc.V (e (γ₁ τ)) = chartVec e X.toFun (e (γ₁ τ)) :=
            X.localChartVF_eq_on_ball he (e x) (by positivity) (by linarith) hcb
              (Metric.ball_subset_closedBall hτB.2.2)
          exact ⟨hVeq.symm ▸ hd, trivial⟩)
        (fun τ hτ => by
          have hτI := (hs_ball τ hτ).1.1
          have hτB := (hs_ball τ hτ).2
          have hd := h₂.2 τ hτI e he hτB.1
          have hVeq : Vloc.V (e (γ₂ τ)) = chartVec e X.toFun (e (γ₂ τ)) :=
            X.localChartVF_eq_on_ball he (e x) (by positivity) (by linarith) hcb
              (Metric.ball_subset_closedBall hτB.2)
          exact ⟨hVeq.symm ▸ hd, trivial⟩)
        (by rw [hteq])
        hs
    exact ⟨(hs_ball s hs).1.1, e.injOn (hs_ball s hs).1.2.1 (hs_ball s hs).2.1 hode⟩
  have hS_closed_in : IsClosed {t : Set.Ioo a b | γ₁ t.1 = γ₂ t.1} :=
    isClosed_eq h₁.1.domRestrict h₂.1.domRestrict
  have hS_open_in : IsOpen {t : Set.Ioo a b | γ₁ t.1 = γ₂ t.1} := by
    have hEq : {t : Set.Ioo a b | γ₁ t.1 = γ₂ t.1} = Subtype.val ⁻¹' S := by
      ext ⟨t, ht⟩; exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
    rw [hEq]
    exact hS_open.preimage continuous_subtype_val
  have hconn : IsConnected (Set.Ioo a b) := ⟨⟨t₀, ht₀⟩, isPreconnected_Ioo⟩
  have : ConnectedSpace (Set.Ioo a b) := isConnected_iff_connectedSpace.mp hconn
  have hclopen : IsClopen {t : Set.Ioo a b | γ₁ t.1 = γ₂ t.1} := ⟨hS_closed_in, hS_open_in⟩
  have huniv : {t : Set.Ioo a b | γ₁ t.1 = γ₂ t.1} = Set.univ :=
    hclopen.eq_univ ⟨⟨t₀, ht₀⟩, heq⟩
  intro t ht
  have hmem : (⟨t, ht⟩ : Set.Ioo a b) ∈ ({s : Set.Ioo a b | γ₁ s.1 = γ₂ s.1} : Set (Set.Ioo a b)) := by
    rw [huniv]; trivial
  exact hmem

/-- **Global `C^∞` 1-Parameter Diffeomorphism Flow of Any Compactly Supported `SmoothVectorField`**:
Given ANY `X : SmoothVectorField n M` vanishing outside a compact set `K ⊆ M` on a Hausdorff smooth
`n`-manifold `M`, constructs the unique global `C^∞` flow `Φ : ℝ → M → M` with:
1. `Φ 0 x = x` and exact cocycle `Φ s (Φ t x) = Φ (s + t) x`,
2. `∀ t, ∀ x ∉ K, Φ t x = x`,
3. **Joint `C^∞` smoothness**: `ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) (𝓘(ℝ, Euc n)) ∞ (Function.uncurry Φ)`,
4. Every orbit `τ ↦ Φ τ x` is a global integral curve of `X`, AND
5. Exact chain rule: `HasDerivAt (fun τ => f (Φ τ x)) (X.lieDeriv f (Φ t x)) t` for every `C^∞` `f : M → ℝ`! -/
theorem exists_global_smooth_flow_compact_support [T2Space M]
    (X : SmoothVectorField n M) {K : Set M} (hK : IsCompact K)
    (hvan : ∀ x ∉ K, X.toFun x = 0) :
    ∃ Φ : ℝ → M → M,
      (∀ x : M, Φ 0 x = x) ∧
      (∀ s t : ℝ, ∀ x : M, Φ s (Φ t x) = Φ (s + t) x) ∧
      (∀ t : ℝ, ∀ x ∉ K, Φ t x = x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) (𝓘(ℝ, Euc n)) ∞ (Function.uncurry Φ) ∧
      (∀ x : M, X.IsIntegralCurve (fun t => Φ t x) Set.univ) ∧
      (∀ (f : M → ℝ), ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f →
        ∀ t x, HasDerivAt (fun τ => f (Φ τ x)) (X.lieDeriv f (Φ t x)) t) := by
  classical
  -- Step 1: Cover compact `K` by finitely many chart balls `U_i = e_i⁻¹(ball c_i r_i)` with
  -- `closedBall c_i (3 * r_i) ⊆ e_i.target`, producing local `SmoothCompactVF n`s `V_i`.
  have hloc : ∀ x ∈ K, ∃ (e : OpenPartialHomeomorph M (Euc n)) (_ : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
      (r : ℝ) (_ : 0 < r),
      x ∈ e.source ∧ Metric.closedBall (e x) (3 * r) ⊆ e.target := by
    intro x _
    let e := chartAt (Euc n) x
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc n)) (n := ∞) x
    have hx := mem_chart_source (Euc n) x
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
    exact ⟨e, he, R / 4, by positivity, hx,
      (Metric.closedBall_subset_ball (by linarith)).trans hR_sub⟩
  choose e_pt he_pt r_pt hr_pt hx_pt hcb_pt using fun x : K => hloc x.1 x.2
  let openU : K → Set M := fun x =>
    (e_pt x).source ∩ (e_pt x) ⁻¹' Metric.ball ((e_pt x) x.1) (r_pt x)
  have hopenU : ∀ x : K, IsOpen (openU x) := fun x =>
    (e_pt x).continuousOn.isOpen_inter_preimage (e_pt x).open_source Metric.isOpen_ball
  have hcovK : K ⊆ ⋃ x : K, openU x := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx_pt ⟨x, hx⟩, Metric.mem_ball_self (hr_pt ⟨x, hx⟩)⟩
  obtain ⟨S_fin, hS_cov⟩ := hK.elim_finite_subcover openU hopenU hcovK
  let V_pt : K → SmoothCompactVF n := fun x =>
    X.localChartVF (he_pt x) ((e_pt x) x.1)
      (by linarith [hr_pt x] : 0 < 2 * r_pt x) (by linarith [hr_pt x]) (hcb_pt x)
  -- Uniform positive step size `τ₀ > 0` keeping every flow starting in `ball c_x r_x` inside `ball c_x (2 * r_x)`.
  let τ_pt : K → ℝ := fun x => r_pt x / (2 * ((V_pt x).normBound : ℝ) + 2)
  have hτ_pt_pos : ∀ x : K, 0 < τ_pt x := fun x => by
    have h1 := hr_pt x
    have h2 : (0 : ℝ) ≤ (V_pt x).normBound := (V_pt x).normBound.coe_nonneg
    positivity
  let τ₀ : ℝ := if hne : S_fin.Nonempty then min 1 (S_fin.inf' hne τ_pt) else 1
  have hτ₀_pos : 0 < τ₀ := by
    dsimp only [τ₀]
    split_ifs with hne
    · exact lt_min zero_lt_one ((Finset.lt_inf'_iff hne).mpr fun x _ => hτ_pt_pos x)
    · exact zero_lt_one
  have hτ₀_le : ∀ x ∈ S_fin, τ₀ ≤ τ_pt x := fun x hx => by
    have hne : S_fin.Nonempty := ⟨x, hx⟩
    simp only [τ₀, hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le τ_pt hx)
  -- Local integral curve helper for any `x ∈ openU a` (`a ∈ S_fin`) on `Ioo (-τ₀) τ₀`!
  have hchart_stay : ∀ a ∈ S_fin, ∀ y ∈ Metric.ball ((e_pt a) a.1) (r_pt a),
      ∀ t ∈ Set.Ioo (-τ₀) τ₀,
        (V_pt a).flow t y ∈ Metric.ball ((e_pt a) a.1) (2 * r_pt a) := by
    intro a ha y hy t ht
    have ht_abs : |t| < τ₀ := abs_lt.mpr ht
    have hstep := (V_pt a).toCompactVectorField.globalFlow_norm_sub_time_le 0 0 t y
    rw [sub_zero] at hstep
    change ‖(V_pt a).flow t y - (V_pt a).flow 0 y‖ ≤ (V_pt a).normBound * |t| at hstep
    rw [(V_pt a).flow_zero] at hstep
    have hle1 : ((V_pt a).normBound : ℝ) * |t| < r_pt a := by
      have h1 : |t| < τ_pt a := lt_of_lt_of_le ht_abs (hτ₀_le a ha)
      have hnb : (0 : ℝ) ≤ (V_pt a).normBound := (V_pt a).normBound.coe_nonneg
      calc ((V_pt a).normBound : ℝ) * |t|
          ≤ ((V_pt a).normBound : ℝ) * τ_pt a := mul_le_mul_of_nonneg_left h1.le hnb
        _ = r_pt a * ((V_pt a).normBound / (2 * ((V_pt a).normBound : ℝ) + 2)) := by
            dsimp [τ_pt]; ring
        _ < r_pt a * 1 := by
            apply mul_lt_mul_of_pos_left _ (hr_pt a)
            rw [div_lt_one (by positivity)]; linarith
        _ = r_pt a := mul_one _
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    calc ‖(V_pt a).flow t y - (e_pt a) a.1‖
        = ‖((V_pt a).flow t y - y) + (y - (e_pt a) a.1)‖ := by abel_nf
      _ ≤ ‖(V_pt a).flow t y - y‖ + ‖y - (e_pt a) a.1‖ := norm_add_le _ _
      _ < r_pt a + r_pt a := add_lt_add (lt_of_le_of_lt hstep hle1) hy
      _ = 2 * r_pt a := by ring
  have hchart_curve : ∀ a ∈ S_fin, ∀ x ∈ openU a,
      X.IsIntegralCurve (fun t => (e_pt a).symm ((V_pt a).flow t ((e_pt a) x))) (Set.Ioo (-τ₀) τ₀) := by
    intro a ha x hx
    have hstay : ∀ t ∈ Set.Ioo (-τ₀) τ₀, (V_pt a).flow t ((e_pt a) x) ∈ (e_pt a).target := fun t ht =>
      hcb_pt a (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [hr_pt a])) (hchart_stay a ha _ hx.2 t ht))
    have hcont : ContinuousOn (fun t => (e_pt a).symm ((V_pt a).flow t ((e_pt a) x))) (Set.Ioo (-τ₀) τ₀) :=
      (e_pt a).continuousOn_symm.comp
        (((V_pt a).contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
        hstay
    refine ⟨hcont, fun t ht e he hmem => ?_⟩
    have hball : (V_pt a).flow t ((e_pt a) x) ∈ Metric.ball ((e_pt a) a.1) (2 * r_pt a) :=
      hchart_stay a ha _ hx.2 t ht
    have hsrc : (e_pt a).symm ((V_pt a).flow t ((e_pt a) x)) ∈ (e_pt a).source :=
      (e_pt a).map_target (hstay t ht)
    have hd_a : HasDerivAt (fun τ => (e_pt a) ((e_pt a).symm ((V_pt a).flow τ ((e_pt a) x))))
        (chartVec (e_pt a) X.toFun ((e_pt a) ((e_pt a).symm ((V_pt a).flow t ((e_pt a) x))))) t := by
      have hev : (fun τ => (e_pt a) ((e_pt a).symm ((V_pt a).flow τ ((e_pt a) x)))) =ᶠ[𝓝 t]
          fun τ => (V_pt a).flow τ ((e_pt a) x) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        exact (e_pt a).right_inv (hstay τ hτ)
      have h1 := ((V_pt a).flow_hasDerivAt t ((e_pt a) x)).congr_of_eventuallyEq hev
      rw [(e_pt a).right_inv (hstay t ht)]
      have hVeq : (V_pt a).V ((V_pt a).flow t ((e_pt a) x)) =
          chartVec (e_pt a) X.toFun ((V_pt a).flow t ((e_pt a) x)) :=
        X.localChartVF_eq_on_ball (he_pt a) ((e_pt a) a.1)
          (by linarith [hr_pt a]) (by linarith [hr_pt a]) (hcb_pt a) (Metric.ball_subset_closedBall hball)
      rwa [hVeq] at h1
    exact X.hasDerivAt_chart_of_chart (he_pt a) he (hcont.continuousAt (isOpen_Ioo.mem_nhds ht))
      hsrc hmem hd_a
  -- Step 2: Uniform local integral curve on `Ioo (-τ₀) τ₀` for EVERY `x : M`!
  have hex_local : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ X.IsIntegralCurve γ (Set.Ioo (-τ₀) τ₀) := by
    intro x
    by_cases hxK : x ∈ K
    · obtain ⟨a, haS, hxa⟩ := Set.mem_iUnion₂.mp (hS_cov hxK)
      refine ⟨fun t => (e_pt a).symm ((V_pt a).flow t ((e_pt a) x)), ?_, hchart_curve a haS x hxa⟩
      dsimp only
      rw [(V_pt a).flow_zero, (e_pt a).left_inv hxa.1]
    · refine ⟨fun _ => x, rfl, continuousOn_const, fun t _ e _ hmem => ?_⟩
      have hzero : chartVec e X.toFun (e x) = 0 := by
        change mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e (e.symm (e x)) (X.toFun (e.symm (e x))) = 0
        rw [e.left_inv hmem, hvan x hxK, map_zero]
      rw [hzero]
      exact hasDerivAt_const t (e x)
  let step : ℝ → M → M := fun t x => (hex_local x).choose t
  have hstep_zero : ∀ x : M, step 0 x = x := fun x => (hex_local x).choose_spec.1
  have hstep_curve : ∀ x : M, X.IsIntegralCurve (fun t => step t x) (Set.Ioo (-τ₀) τ₀) :=
    fun x => (hex_local x).choose_spec.2
  have hstep_eq_chart : ∀ a ∈ S_fin, ∀ x ∈ openU a, ∀ t ∈ Set.Ioo (-τ₀) τ₀,
      step t x = (e_pt a).symm ((V_pt a).flow t ((e_pt a) x)) := by
    intro a ha x hx t ht
    exact X.integralCurve_unique_of_Ioo ⟨by linarith, hτ₀_pos⟩ (hstep_curve x)
      (hchart_curve a ha x hx) (by rw [hstep_zero, (V_pt a).flow_zero, (e_pt a).left_inv hx.1]) t ht
  have hstep_eq_out : ∀ x ∉ K, ∀ t ∈ Set.Ioo (-τ₀) τ₀, step t x = x := by
    intro x hx t ht
    have hconst : X.IsIntegralCurve (fun _ => x) (Set.Ioo (-τ₀) τ₀) :=
      ⟨continuousOn_const, fun τ _ e _ hmem => by
        have hzero : chartVec e X.toFun (e x) = 0 := by
          change mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e (e.symm (e x)) (X.toFun (e.symm (e x))) = 0
          rw [e.left_inv hmem, hvan x hx, map_zero]
        rw [hzero]; exact hasDerivAt_const τ (e x)⟩
    exact X.integralCurve_unique_of_Ioo ⟨by linarith, hτ₀_pos⟩ (hstep_curve x) hconst
      (hstep_zero x) t ht
  -- Joint `C^∞` smoothness of `step` on `Ioo (-τ₀) τ₀ ×ˢ Set.univ`!
  have hstep_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) (𝓘(ℝ, Euc n)) ∞
      (Function.uncurry step) (Set.Ioo (-τ₀) τ₀ ×ˢ (Set.univ : Set M)) := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hxK : x ∈ K
    · obtain ⟨a, haS, hxa⟩ := Set.mem_iUnion₂.mp (hS_cov hxK)
      let f_loc : ℝ × M → M := fun p => (e_pt a).symm ((V_pt a).flow p.1 ((e_pt a) p.2))
      have hf_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) (𝓘(ℝ, Euc n)) ∞ f_loc (t, x) := by
        have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) ∞
            (fun p : ℝ × M => (p.1, (e_pt a) p.2)) (t, x) :=
          contMDiffAt_fst.prodMk
            (((contMDiffOn_of_mem_maximalAtlas (he_pt a)).contMDiffAt
              ((e_pt a).open_source.mem_nhds hxa.1)).comp (t, x) contMDiffAt_snd)
        have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) (𝓘(ℝ, Euc n)) ∞
            (fun q : ℝ × Euc n => (V_pt a).flow q.1 q.2) (t, (e_pt a) x) := by
          rw [contMDiffAt_iff]
          refine ⟨(V_pt a).contDiff_flow_joint.continuous.continuousAt, ?_⟩
          simpa [extChartAt, modelWithCornersSelf_prod] using
            (V_pt a).contDiff_flow_joint.contDiffAt (x := (t, (e_pt a) x)) |>.contDiffWithinAt
        have h3 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ (e_pt a).symm ((V_pt a).flow t ((e_pt a) x)) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (he_pt a)).contMDiffAt
            ((e_pt a).open_target.mem_nhds
              (hcb_pt a (Metric.ball_subset_closedBall.trans
                (Metric.closedBall_subset_closedBall (by linarith [hr_pt a]))
                (hchart_stay a haS _ hxa.2 t ht))))
        exact h3.comp (t, x) (h2.comp (t, x) h1)
      refine hf_sm.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioo.prod (hopenU a)).mem_nhds ⟨ht, hxa⟩] with p hp
      exact hstep_eq_chart a haS p.2 hp.2 p.1 hp.1
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioo.prod hK.isClosed.isOpen_compl).mem_nhds ⟨ht, hxK⟩] with p hp
      exact hstep_eq_out p.2 hp.2 p.1 hp.1
  -- Step 3: Local additivity `step s (step t x) = step (s + t) x` whenever `s, t, s + t ∈ Ioo (-τ₀) τ₀`!
  have hstep_add : ∀ {s t : ℝ}, s ∈ Set.Ioo (-τ₀) τ₀ → t ∈ Set.Ioo (-τ₀) τ₀ →
      s + t ∈ Set.Ioo (-τ₀) τ₀ → ∀ x : M, step s (step t x) = step (s + t) x := by
    intro s t hs ht hst x
    let lo : ℝ := max (-τ₀) (-τ₀ - t)
    let hi : ℝ := min τ₀ (τ₀ - t)
    have h0_mem : (0 : ℝ) ∈ Set.Ioo lo hi :=
      ⟨max_lt (by linarith) (by linarith [ht.1]), lt_min hτ₀_pos (by linarith [ht.2])⟩
    have hs_mem : s ∈ Set.Ioo lo hi :=
      ⟨max_lt hs.1 (by linarith [hst.1]), lt_min hs.2 (by linarith [hst.2])⟩
    have hsub1 : Set.Ioo lo hi ⊆ Set.Ioo (-τ₀) τ₀ := fun u hu =>
      ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
    have hsub2 : ∀ u ∈ Set.Ioo lo hi, u + t ∈ Set.Ioo (-τ₀) τ₀ := fun u hu =>
      ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hu.1],
       by linarith [lt_of_lt_of_le hu.2 (min_le_right _ _)]⟩
    have hc1 : X.IsIntegralCurve (fun u => step u (step t x)) (Set.Ioo lo hi) :=
      ⟨(hstep_curve (step t x)).1.mono hsub1, fun u hu e he hm => (hstep_curve (step t x)).2 u (hsub1 hu) e he hm⟩
    have hc2 : X.IsIntegralCurve (fun u => step (u + t) x) (Set.Ioo lo hi) := by
      refine ⟨(hstep_curve x).1.comp (continuous_id.add continuous_const).continuousOn hsub2,
        fun u hu e he hm => ?_⟩
      have hlin : HasDerivAt (fun w : ℝ => w + t) 1 u := by simpa using (hasDerivAt_id u).add_const t
      have h1 := ((hstep_curve x).2 (u + t) (hsub2 u hu) e he hm).scomp u hlin
      simpa [Function.comp_def] using h1
    exact X.integralCurve_unique_of_Ioo h0_mem hc1 hc2 (by simp [hstep_zero]) s hs_mem
  -- Step 4: Global flow `Φ t x := (step (t / N t))^[N t] x` with `N t := ⌈|t| / (τ₀ / 2)⌉₊ + 1`!
  let nStep : ℝ → ℕ := fun t => ⌈|t| / (τ₀ / 2)⌉₊ + 1
  have hdiv_lt : ∀ (t : ℝ) (m : ℕ), 0 < m → |t| < m * (τ₀ / 2) → t / (m : ℝ) ∈ Set.Ioo (-τ₀) τ₀ := by
    intro t m hm hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have habs : |t / (m : ℝ)| < τ₀ / 2 := by
      rw [abs_div, abs_of_pos hm_pos, div_lt_iff₀ hm_pos]
      linarith
    rw [abs_lt] at habs
    exact ⟨by linarith, by linarith⟩
  have hnStep_lt : ∀ t : ℝ, |t| < (nStep t : ℝ) * (τ₀ / 2) := by
    intro t
    have hceil : |t| / (τ₀ / 2) ≤ (⌈|t| / (τ₀ / 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : |t| ≤ (⌈|t| / (τ₀ / 2)⌉₊ : ℝ) * (τ₀ / 2) := (div_le_iff₀ (half_pos hτ₀_pos)).mp hceil
    have hcast : (nStep t : ℝ) = (⌈|t| / (τ₀ / 2)⌉₊ : ℝ) + 1 := by simp [nStep]
    rw [hcast]
    nlinarith [half_pos hτ₀_pos]
  -- Subdivision invariance: `(step (t / (a * b)))^[a * b] x = (step (t / a))^[a] x` whenever `|t| < a * (τ₀ / 2)`!
  have hiter_subdiv : ∀ (t : ℝ) (a b : ℕ), 0 < a → 0 < b → |t| < a * (τ₀ / 2) →
      ∀ x : M, (step (t / ((a * b : ℕ) : ℝ)))^[a * b] x = (step (t / (a : ℝ)))^[a] x := by
    intro t a b ha hb hlt
    -- First show `(step (h / b))^[b] z = step h z` for any `|h| < τ₀ / 2` and `b ≥ 1`!
    have hsingle : ∀ (h : ℝ), |h| < τ₀ / 2 → ∀ (k : ℕ), k ≤ b →
        ∀ z : M, (step (h / (b : ℝ)))^[k] z = step ((k : ℝ) * (h / (b : ℝ))) z := by
      intro h hh k
      induction k with
      | zero => intro _ z; simp [hstep_zero]
      | succ k ih =>
        intro hk z
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
        have hstep_mem : h / (b : ℝ) ∈ Set.Ioo (-τ₀) τ₀ := by
          have h1 : |h / (b : ℝ)| ≤ |h| := by
            rw [abs_div, abs_of_pos hb_pos]
            exact div_le_self (abs_nonneg h) (by exact_mod_cast hb)
          exact abs_lt.mp (lt_of_le_of_lt h1 (lt_trans hh (half_lt_self hτ₀_pos)))
        have hk_mem : (k : ℝ) * (h / (b : ℝ)) ∈ Set.Ioo (-τ₀) τ₀ := by
          have hk_le : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hk)
          have h1 : |(k : ℝ) * (h / (b : ℝ))| ≤ |h| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_div, abs_of_pos hb_pos]
            calc (k : ℝ) * (|h| / (b : ℝ)) = |h| * ((k : ℝ) / (b : ℝ)) := by ring
              _ ≤ |h| * 1 :=
                  mul_le_mul_of_nonneg_left ((div_le_one hb_pos).mpr hk_le) (abs_nonneg h)
              _ = |h| := mul_one _
          have h2 : |(k : ℝ) * (h / (b : ℝ))| < τ₀ := lt_of_le_of_lt h1 (lt_trans hh (half_lt_self hτ₀_pos))
          exact abs_lt.mp h2
        have hsucc_mem : (h / (b : ℝ)) + (k : ℝ) * (h / (b : ℝ)) ∈ Set.Ioo (-τ₀) τ₀ := by
          have heq : (h / (b : ℝ)) + (k : ℝ) * (h / (b : ℝ)) = ((k + 1 : ℕ) : ℝ) * (h / (b : ℝ)) := by
            push_cast; ring
          rw [heq]
          have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hk
          have h1 : |((k + 1 : ℕ) : ℝ) * (h / (b : ℝ))| ≤ |h| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_of_pos hb_pos]
            calc ((k + 1 : ℕ) : ℝ) * (|h| / (b : ℝ)) = |h| * (((k + 1 : ℕ) : ℝ) / (b : ℝ)) := by ring
              _ ≤ |h| * 1 :=
                  mul_le_mul_of_nonneg_left ((div_le_one hb_pos).mpr hk1_le) (abs_nonneg h)
              _ = |h| := mul_one _
          exact abs_lt.mp (lt_of_le_of_lt h1 (lt_trans hh (half_lt_self hτ₀_pos)))
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk) z,
          hstep_add hstep_mem hk_mem hsucc_mem z]
        congr 1; push_cast; ring
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hta_lt : |t / (a : ℝ)| < τ₀ / 2 := by
      rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]; linarith
    have hfun_eq : (step (t / ((a * b : ℕ) : ℝ)))^[b] = step (t / (a : ℝ)) := by
      funext z
      have hdiv : t / ((a * b : ℕ) : ℝ) = (t / (a : ℝ)) / (b : ℝ) := by
        push_cast; rw [div_div]
      rw [hdiv, hsingle (t / (a : ℝ)) hta_lt b le_rfl z, mul_div_cancel₀ _ hb_pos.ne']
    intro x
    have hexp : (step (t / ((a * b : ℕ) : ℝ)))^[a * b] x =
        ((step (t / ((a * b : ℕ) : ℝ)))^[b])^[a] x := by
      rw [← Function.iterate_mul, mul_comm b a]
    rw [hexp, hfun_eq]
  have hiter_indep : ∀ (t : ℝ) (m₁ m₂ : ℕ), 0 < m₁ → 0 < m₂ →
      |t| < m₁ * (τ₀ / 2) → |t| < m₂ * (τ₀ / 2) →
      ∀ x : M, (step (t / (m₁ : ℝ)))^[m₁] x = (step (t / (m₂ : ℝ)))^[m₂] x := by
    intro t m₁ m₂ hm₁ hm₂ h1 h2 x
    have hmul1 := hiter_subdiv t m₁ m₂ hm₁ hm₂ h1 x
    have hmul2 := hiter_subdiv t m₂ m₁ hm₂ hm₁ h2 x
    rw [← hmul1, ← hmul2, mul_comm m₁ m₂]
  let Φ : ℝ → M → M := fun t x => (step (t / (nStep t : ℝ)))^[nStep t] x
  have hΦ_eq_iter : ∀ (t : ℝ) (m : ℕ), 0 < m → |t| < m * (τ₀ / 2) →
      ∀ x : M, Φ t x = (step (t / (m : ℝ)))^[m] x := fun t m hm hlt x =>
    hiter_indep t (nStep t) m (Nat.succ_pos _) hm (hnStep_lt t) hlt x
  have hΦ_eq_step : ∀ {t : ℝ}, |t| < τ₀ / 2 → ∀ x : M, Φ t x = step t x := by
    intro t ht x
    rw [hΦ_eq_iter t 1 zero_lt_one (by simpa using ht) x]
    simp
  have hΦ0 : ∀ x : M, Φ 0 x = x := fun x => by
    rw [hΦ_eq_step (by simp [half_pos hτ₀_pos]), hstep_zero]
  have hΦ_out : ∀ t : ℝ, ∀ x ∉ K, Φ t x = x := by
    intro t x hx
    have hmem : t / (nStep t : ℝ) ∈ Set.Ioo (-τ₀) τ₀ :=
      hdiv_lt t (nStep t) (Nat.succ_pos _) (hnStep_lt t)
    dsimp only [Φ]
    have hrec : ∀ k : ℕ, (step (t / (nStep t : ℝ)))^[k] x = x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hstep_eq_out x hx _ hmem]
    exact hrec (nStep t)
  -- Joint `C^∞` smoothness of `Φ`: locally near `(t₀, x₀)`, fix `m := nStep (|t₀| + 1)`!
  have hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) (𝓘(ℝ, Euc n)) ∞ (Function.uncurry Φ) := by
    rintro ⟨t₀, x₀⟩
    let m : ℕ := nStep (|t₀| + 1)
    have hm_pos : 0 < m := Nat.succ_pos _
    have hm_lt : |t₀| + 1 < m * (τ₀ / 2) := by
      have h1 := hnStep_lt (|t₀| + 1)
      rwa [abs_of_pos (by positivity : 0 < |t₀| + 1)] at h1
    let iterFun : ℕ → ℝ × M → ℝ × M := fun k =>
      (fun p : ℝ × M => (p.1, step (p.1 / (m : ℝ)) p.2))^[k]
    have hiter_sm : ∀ k : ℕ, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n)))
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) ∞ (iterFun k)
        (Set.Ioo (t₀ - 1) (t₀ + 1) ×ˢ (Set.univ : Set M)) := by
      intro k
      induction k with
      | zero => exact contMDiffOn_id
      | succ k ih =>
        have hstep_one : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n)))
            (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) ∞
            (fun p : ℝ × M => (p.1, step (p.1 / (m : ℝ)) p.2))
            (Set.Ioo (t₀ - 1) (t₀ + 1) ×ˢ (Set.univ : Set M)) := by
          refine contMDiffOn_fst.prodMk ?_
          have harg : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) ∞
              (fun p : ℝ × M => (p.1 / (m : ℝ), p.2))
              (Set.Ioo (t₀ - 1) (t₀ + 1) ×ˢ (Set.univ : Set M)) :=
            (contMDiffOn_fst.div_const (m : ℝ)).prodMk contMDiffOn_snd
          refine hstep_sm.comp harg fun p hp => ⟨?_, trivial⟩
          have hp_abs : |p.1| < |t₀| + 1 := by
            have h1 := hp.1
            rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, neg_abs_le t₀, le_abs_self t₀]
          exact hdiv_lt p.1 m hm_pos (lt_trans hp_abs hm_lt)
        have hmaps : Set.MapsTo (iterFun k) (Set.Ioo (t₀ - 1) (t₀ + 1) ×ˢ (Set.univ : Set M))
            (Set.Ioo (t₀ - 1) (t₀ + 1) ×ˢ (Set.univ : Set M)) := by
          have hfst : ∀ j : ℕ, ∀ p : ℝ × M, (iterFun j p).1 = p.1 := by
            intro j
            induction j with
            | zero => intro p; rfl
            | succ j ihj => intro p; rw [show iterFun (j + 1) p = _ from Function.iterate_succ_apply' _ j p]; exact ihj p
          intro p hp
          exact ⟨by rw [hfst k p]; exact hp.1, trivial⟩
        have heq_succ : iterFun (k + 1) = (fun p : ℝ × M => (p.1, step (p.1 / (m : ℝ)) p.2)) ∘ iterFun k := by
          funext p; exact Function.iterate_succ_apply' _ k p
        rw [heq_succ]
        exact hstep_one.comp ih hmaps
    have hsnd_eq : ∀ (k : ℕ) (t : ℝ) (x : M), (iterFun k (t, x)).2 = (step (t / (m : ℝ)))^[k] x := by
      intro k t x
      induction k with
      | zero => rfl
      | succ k ih =>
        have hfst : ∀ j : ℕ, (iterFun j (t, x)).1 = t := by
          intro j
          induction j with
          | zero => rfl
          | succ j ihj =>
            rw [show iterFun (j + 1) (t, x) = (fun p : ℝ × M => (p.1, step (p.1 / (m : ℝ)) p.2)) (iterFun j (t, x))
              from Function.iterate_succ_apply' _ j (t, x)]
            exact ihj
        rw [show iterFun (k + 1) (t, x) = (fun p : ℝ × M => (p.1, step (p.1 / (m : ℝ)) p.2)) (iterFun k (t, x))
          from Function.iterate_succ_apply' _ k (t, x)]
        dsimp only
        rw [hfst k, ih, Function.iterate_succ_apply']
    have hsm_at : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) (𝓘(ℝ, Euc n)) ∞
        (fun p : ℝ × M => (iterFun m p).2) (t₀, x₀) :=
      contMDiffAt_snd.comp (t₀, x₀)
        ((hiter_sm m).contMDiffAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, trivial⟩))
    refine hsm_at.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (t₀, x₀) ∈ Set.Ioo (t₀ - 1) (t₀ + 1) ×ˢ (Set.univ : Set M) from ⟨⟨by linarith, by linarith⟩, trivial⟩)]
      with p hp
    have hp_abs : |p.1| < |t₀| + 1 := by
      have h1 := hp.1
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, neg_abs_le t₀, le_abs_self t₀]
    change Φ p.1 p.2 = (iterFun m (p.1, p.2)).2
    rw [hsnd_eq m p.1 p.2, hΦ_eq_iter p.1 m hm_pos (lt_trans hp_abs hm_lt) p.2]
  -- Step 5: Exact global cocycle `Φ s (Φ t x) = Φ (s + t) x` via commuting small steps!
  have hΦ_add : ∀ s t : ℝ, ∀ x : M, Φ s (Φ t x) = Φ (s + t) x := by
    intro s t x
    let m : ℕ := nStep (|s| + |t| + 1)
    have hm_pos : 0 < m := Nat.succ_pos _
    have hm_bound : |s| + |t| + 1 < m * (τ₀ / 2) := by
      have h1 := hnStep_lt (|s| + |t| + 1)
      rwa [abs_of_pos (by positivity : 0 < |s| + |t| + 1)] at h1
    have hs_lt : |s| < m * (τ₀ / 2) := by linarith [abs_nonneg t]
    have ht_lt : |t| < m * (τ₀ / 2) := by linarith [abs_nonneg s]
    have hst_lt : |s + t| < m * (τ₀ / 2) := lt_of_le_of_lt (abs_add_le s t) (by linarith)
    let a : ℝ := s / (m : ℝ)
    let b : ℝ := t / (m : ℝ)
    have ha_mem : a ∈ Set.Ioo (-τ₀) τ₀ := hdiv_lt s m hm_pos hs_lt
    have hb_mem : b ∈ Set.Ioo (-τ₀) τ₀ := hdiv_lt t m hm_pos ht_lt
    have hab_mem : a + b ∈ Set.Ioo (-τ₀) τ₀ := by
      have heq : a + b = (s + t) / (m : ℝ) := (add_div s t (m : ℝ)).symm
      rw [heq]; exact hdiv_lt (s + t) m hm_pos hst_lt
    have hcomm : Function.Commute (step a) (step b) := fun z => by
      rw [hstep_add ha_mem hb_mem hab_mem z, add_comm a b,
        hstep_add hb_mem ha_mem (by rwa [add_comm] at hab_mem) z]
    rw [hΦ_eq_iter s m hm_pos hs_lt, hΦ_eq_iter t m hm_pos ht_lt, hΦ_eq_iter (s + t) m hm_pos hst_lt]
    change (step a)^[m] ((step b)^[m] x) = (step ((s + t) / (m : ℝ)))^[m] x
    have hcomp_iter : ∀ k : ℕ, ∀ z : M, (step a)^[k] ((step b)^[k] z) = (step (a + b))^[k] z := by
      intro k
      induction k with
      | zero => intro z; rfl
      | succ k ih =>
        intro z
        have hstep_comm : ∀ w : M, (step a)^[k] (step b w) = step b ((step a)^[k] w) := fun w =>
          hcomm.iterate_left k w
        rw [Function.iterate_succ_apply' (step a) k, Function.iterate_succ_apply' (step b) k,
          hstep_comm, hstep_add ha_mem hb_mem hab_mem, ih z,
          ← Function.iterate_succ_apply' (step (a + b)) k]
    have heq : (s + t) / (m : ℝ) = a + b := add_div s t (m : ℝ)
    rw [heq]
    exact hcomp_iter m x
  -- Step 6: Global integral curve & chain rule!
  have hΦ_curve : ∀ x : M, X.IsIntegralCurve (fun t => Φ t x) Set.univ := by
    intro x
    refine ⟨(hΦ_sm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn,
      fun t _ e he hmem => ?_⟩
    have hev : (fun τ => e (Φ τ x)) =ᶠ[𝓝 t] fun τ => e (step (τ - t) (Φ t x)) := by
      have hopen : IsOpen (Set.Ioo (t - τ₀ / 2) (t + τ₀ / 2)) := isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨by linarith [half_pos hτ₀_pos], by linarith [half_pos hτ₀_pos]⟩]
        with τ hτ
      have habs : |τ - t| < τ₀ / 2 := abs_lt.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rw [← hΦ_eq_step habs, hΦ_add, sub_add_cancel]
    have hd0 : HasDerivAt (fun u => e (step u (Φ t x))) (chartVec e X.toFun (e (Φ t x))) 0 := by
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (-τ₀) τ₀ := ⟨by linarith, hτ₀_pos⟩
      have h1 := (hstep_curve (Φ t x)).2 0 h0_mem e he (by dsimp only; rwa [hstep_zero])
      dsimp only at h1
      rwa [hstep_zero] at h1
    let shift : ℝ → ℝ := fun τ => τ - t
    have hd0' : HasDerivAt (fun u => e (step u (Φ t x))) (chartVec e X.toFun (e (Φ t x))) (shift t) := by
      simpa [shift] using hd0
    have hlin : HasDerivAt shift 1 t := by simpa [shift] using (hasDerivAt_id t).sub_const t
    have hcomp := hd0'.hasFDerivAt.comp_hasDerivAt (f := shift) t hlin
    have hcomp' : HasDerivAt (fun τ => e (step (τ - t) (Φ t x))) (chartVec e X.toFun (e (Φ t x))) t := by
      simpa [Function.comp_def, shift] using hcomp
    exact hcomp'.congr_of_eventuallyEq hev
  exact ⟨Φ, hΦ0, hΦ_add, hΦ_out, hΦ_sm, hΦ_curve,
    fun f hf t x => (hΦ_curve x).hasDerivAt_comp isOpen_univ hf (Set.mem_univ t)⟩

end SmoothVectorField

end SmoothManifoldFlows

/-! ## Part 3 — Regular Cobordism `C^∞` Trajectory-Invariant Bump Propagation -/

section RegularCobordismPropagation

/-- **Unconditional Regular Cobordism `C^∞` Trajectory-Invariant Bump Propagation**:
Given a `C^∞` function `f : M → ℝ`, a compactly supported `SmoothVectorField n M` `X` with global
`C^∞` flow `Φ`, an open region `W ⊆ M` on which `X.lieDeriv f = 1` identically, `a < b`, `η > 0`,
a compact support `A₀ ⊆ M` whose trajectory tube `T := {Φ t z | t ∈ Icc (-η) (b - a + η), z ∈ A₀}`
lies inside `W`, and ANY `C^∞` function `ρ₀ : M → [0, 1]` vanishing outside `A₀`, constructs a
**GLOBALLY `C^∞` function `ρ : M → [0, 1]`** supported in the **compact tube `T`** such that:
1. `ρ x = ρ₀ x` for EVERY `x` with `f x = a`,
2. `∀ x ∉ T, ρ x = 0`, AND
3. **FOR EVERY `x ∈ T` with `f x ∈ Ioo a b`, `X.lieDeriv ρ x = 0` IDENTICALLY**! -/
theorem regular_cobordism_smooth_flow_propagation
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    (X : SmoothVectorField n M)
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x : M, Φ 0 x = x)
    (hΦ_add : ∀ s t : ℝ, ∀ x : M, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc n))) (𝓘(ℝ, Euc n)) ∞ (Function.uncurry Φ))
    (hΦ_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ τ x)) (X.lieDeriv g (Φ t x)) t)
    {W : Set M} (hW_open : IsOpen W)
    (hXf : ∀ x ∈ W, X.lieDeriv f x = 1)
    {a b η : ℝ} (hab : a < b) (hη : 0 < η)
    {A₀ : Set M} (hA₀_cpt : IsCompact A₀)
    (hTube_sub : (Function.uncurry Φ) '' (Set.Icc (-η) (b - a + η) ×ˢ A₀) ⊆ W)
    {ρ₀ : M → ℝ} (hρ₀_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ₀)
    (hρ₀_Icc : ∀ x, ρ₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hρ₀_van : ∀ x ∉ A₀, ρ₀ x = 0) :
    let T : Set M := (Function.uncurry Φ) '' (Set.Icc (-η) (b - a + η) ×ˢ A₀)
    ∃ ρ : M → ℝ,
      IsCompact T ∧
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∉ T, ρ x = 0) ∧
      (∀ x : M, f x = a → ρ x = ρ₀ x) ∧
      (∀ x ∈ T, f x ∈ Set.Ioo a b → X.lieDeriv ρ x = 0) := by
  intro T
  have hT_cpt : IsCompact T := (isCompact_Icc.prod hA₀_cpt).image hΦ_sm.continuous
  let mid : ℝ := (a + b) / 2
  let χ : ContDiffBump mid :=
    { rIn := (b - a) / 2
      rOut := (b - a) / 2 + η
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hχ_one : ∀ t ∈ Set.Icc a b, χ t = 1 := fun t ht => by
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -((b - a) / 2) ≤ t - (a + b) / 2 ∧ t - (a + b) / 2 ≤ (b - a) / 2
    constructor <;> linarith [ht.1, ht.2]
  have hχ_zero : ∀ t, t ∉ Set.Icc (a - η) (b + η) → χ t = 0 := fun t ht => by
    apply χ.zero_of_le_dist
    rw [Real.dist_eq]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    change (b - a) / 2 + η ≤ |t - (a + b) / 2|
    rcases ht with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  let ρ : M → ℝ := fun x => χ (f x) * ρ₀ (Φ (a - f x) x)
  have hρ_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ :=
    (χ.contDiff.contMDiff.comp hf).mul
      (hρ₀_sm.comp (hΦ_sm.comp ((contMDiff_const.sub hf).prodMk contMDiff_id)))
  have hρ_Icc : ∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg χ.nonneg (hρ₀_Icc _).1,
     (mul_le_mul_of_nonneg_right χ.le_one (hρ₀_Icc _).1).trans (by simpa using (hρ₀_Icc _).2)⟩
  have hρ_van : ∀ x ∉ T, ρ x = 0 := by
    intro x hxT
    by_cases hfx : f x ∈ Set.Icc (a - η) (b + η)
    · have hz_not : Φ (a - f x) x ∉ A₀ := by
        intro hzA
        apply hxT
        refine ⟨(f x - a, Φ (a - f x) x), ⟨⟨by linarith [hfx.1], by linarith [hfx.2]⟩, hzA⟩, ?_⟩
        change Φ (f x - a) (Φ (a - f x) x) = x
        rw [hΦ_add, show (f x - a) + (a - f x) = 0 by ring, hΦ0]
      simp [ρ, hρ₀_van _ hz_not]
    · simp [ρ, hχ_zero (f x) hfx]
  have hρ_base : ∀ x : M, f x = a → ρ x = ρ₀ x := fun x hfx => by
    simp [ρ, hfx, hχ_one a ⟨le_rfl, hab.le⟩, hΦ0]
  have hρ_inv : ∀ x ∈ T, f x ∈ Set.Ioo a b → X.lieDeriv ρ x = 0 := by
    intro x hxT hfx
    have hxW : x ∈ W := hTube_sub hxT
    have hflow_cont : Continuous (fun τ : ℝ => Φ τ x) :=
      hΦ_sm.continuous.comp (continuous_id.prodMk continuous_const)
    have hW_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), Φ τ x ∈ W :=
      hflow_cont.continuousAt.eventually (by dsimp only; rw [hΦ0]; exact hW_open.mem_nhds hxW)
    have hf_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), f (Φ τ x) ∈ Set.Ioo a b :=
      (hf.continuous.comp hflow_cont).continuousAt.eventually
        (by dsimp only [Function.comp_apply]; rw [hΦ0]; exact isOpen_Ioo.mem_nhds hfx)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hW_ev.and hf_ev)
    -- On `Ioo (-δ) δ`, `d/dτ (f (Φ τ x) - τ) = 1 - 1 = 0`, so `f (Φ τ x) = f x + τ`!
    have hf_lin : ∀ τ ∈ Set.Ioo (-δ) δ, f (Φ τ x) = f x + τ := by
      intro τ hτ
      let g : ℝ → ℝ := fun s => f (Φ s x) - s
      have hg_deriv : ∀ s ∈ Set.Ioo (-δ) δ, HasDerivAt g 0 s := fun s hs => by
        have hsW : Φ s x ∈ W := (hδ_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hs)).1
        have h1 := (hΦ_deriv f hf s x).sub (hasDerivAt_id s)
        rw [hXf (Φ s x) hsW, sub_self] at h1
        exact h1
      have hg_const := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-δ) δ)
        (fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [fderivWithin_of_isOpen isOpen_Ioo hs, (hg_deriv s hs).hasFDerivAt.fderiv]
          ext; simp)
        hτ ⟨by linarith, hδ_pos⟩
      dsimp only [g] at hg_const
      rw [hΦ0, sub_zero] at hg_const
      linarith
    have hρ_ev : (fun τ => ρ (Φ τ x)) =ᶠ[𝓝 (0 : ℝ)] fun _ => ρ x := by
      filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδ_pos] with τ hτ
      have hτ_ball : τ ∈ Metric.ball (0 : ℝ) δ := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hτ
      have hfxτ : f (Φ τ x) ∈ Set.Ioo a b := (hδ_sub hτ_ball).2
      have hlin := hf_lin τ hτ
      dsimp only [ρ]
      rw [hχ_one (f (Φ τ x)) (Ioo_subset_Icc_self hfxτ),
        hχ_one (f x) (Ioo_subset_Icc_self hfx), one_mul, one_mul, hlin, hΦ_add]
      congr 2; ring
    have hd_zero : HasDerivAt (fun τ => ρ (Φ τ x)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (ρ x)).congr_of_eventuallyEq hρ_ev
    have hd_lie : HasDerivAt (fun τ => ρ (Φ τ x)) (X.lieDeriv ρ x) 0 := by
      have h1 := hΦ_deriv ρ hρ_sm 0 x
      rwa [hΦ0] at h1
    exact hd_lie.unique hd_zero
  exact ⟨ρ, hT_cpt, hρ_sm, hρ_Icc, hρ_van, hρ_base, hρ_inv⟩

end RegularCobordismPropagation

end Poincare4DModern.DiffTop
