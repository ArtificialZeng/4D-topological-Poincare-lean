import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_SkeletonV2_4D
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Operator.Banach

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #56 — Phase-B2 Adversarial Attack Findings on `OAI_SwarmP1BDirect_SkeletonV2_4D`

Machine-checked (0 `sorry`, 0 warnings, rooted-gated) verification & obstruction suite attacking
all three rewritten propositions (`P1BDirectV2Step1..3`) of `OAI_SwarmP1BDirect_SkeletonV2_4D.lean`:

1. **Section 1 — Killer Seam Obstruction on `P1BDirectOneStoreyCappedTowerV2` (`Attack 2 / Route A`)**:
   - Constructs an explicit compactly supported smooth 2-shear diffeomorphism `v2PatchDiskShear`
     on `Euc4` (supported strictly inside `closedBall 0 (1/4) × closedBall 0 (1/4)`) mapping the
     entire 2-disk `{(v, 0) | ‖v‖ ≤ a}` onto `{(0, v) | ‖v‖ ≤ a}`.
   - Proves **`v2_attack2_dual_clear_admits_2disk_tangency`**: starting from ANY clean
     `C1 : P1BDirectOneStoreyCappedTowerV2 D H5`, post-composing `(C1.T6 k₀).Φ` inside
     `D.Q.product_patch k₀` yields a **100% valid `C1' : P1BDirectOneStoreyCappedTowerV2 D H5`**
     preserving ALL 10 fields (including ALL FOUR `T6_dual_*_clear` fields and `AllUncappedNonempty`)
     whose Stage 1 collides with `(D.Q.dual k₀).core` along a full 2-dimensional disk (uncountably
     many non-transverse points, refuting `hit_unique` and `hit_transverse` for Route A!).
2. **Section 2 — `AllUncappedNonempty` Audit (`Attack 2`)**:
   - Proves **`v2_attack2_allUncappedNonempty_stage1_both_outlets`** (Stage 1..5 have genus ≥ 1
     with both `.first` and `.second` outlets) AND **`v2_attack2_exists_sixLevel_empty_terminal`**
     (a valid `AllUncappedNonempty` 6-level tower can STILL have `IsEmpty T.Terminal` at Stage 6,
     modeling embedded Stage-5 caps).
3. **Section 3 — Exact Scale Budgets for V2 Step 1 & Step 3 (`Attacks 1 & 4`)**:
   - Proves **`v2_attack1_step1_height5_budget`**: ANY `k ≤ 10^8`-hop `< gropeHeightRaisingRadius δ_out`-chain
     (covering all 5 Lemma 17.5 iterations `2 → 7`: `21^5 = 4,084,101` and even `27^5 = 14,348,907`)
     fits strictly inside `chainControlRadius δ_out 16` for arbitrary non-constant `δ_out`.
   - Proves **`v2_attack4_naive_routeB_overflows_144`**: naive 4-stage external contraction of
     height-4 `E^c_±` (`R_1 = 9 → diam = 148` hops) strictly exceeds `p1bEpsInt / p1bEps1 = 144`
     on constant `ε ≡ 1`.
   - Proves **`v2_attack4_precontracted_routeB_in_budget`**: pre-contracting `E^1_±` (`4 → 1`)
     internally inside `H5.U k` before tubing into `cap7` reduces `R_1` to `3` and total diameter
     to `≤ 55` hops, fitting strictly inside `p1bEpsInt ε` for arbitrary non-constant `ε`.
4. **Section 4 — V2 Structural Invariants (`Attacks 1, 3, 5`)**:
   - Proves **`v2_attack1_h5_cap_dp_open`**, **`v2_attack3_t6_baseCarrier_pairwise_disjoint`**,
     and **`v2_attack3_cap7_locallyFinite`** (proving `cap7_lf` is automatic from `P.proper_r` +
     `H5.U_lf` + `C1.cap7_small`, so it is NOT a missing field on `P1BDirectOneStoreyCappedTowerV2`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Explicit 2-Shear Obstruction on `P1BDirectOneStoreyCappedTowerV2` -/

section Attack2DualObstruction

/-- Smooth radial cutoff on `Euc2`: `1` on `‖x‖ ≤ r₁`, `0` on `‖x‖ ≥ r₂`, values in `[0, 1]`. -/
private def v2RadialBump (r₁ r₂ : ℝ) (x : Euc2) : ℝ :=
  1 - Real.smoothTransition ((‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

private lemma v2RadialBump_contDiff (r₁ r₂ : ℝ) : ContDiff ℝ ∞ (v2RadialBump r₁ r₂) := by
  unfold v2RadialBump
  have hnsq : ContDiff ℝ ∞ (fun x : Euc2 => ‖x‖ ^ 2) :=
    contDiff_id.norm_sq ℝ
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _))

private lemma v2RadialBump_bounds {r₁ r₂ : ℝ} (x : Euc2) :
    0 ≤ v2RadialBump r₁ r₂ x ∧ v2RadialBump r₁ r₂ x ≤ 1 := by
  unfold v2RadialBump
  have h0 := Real.smoothTransition.nonneg ((‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))
  have h1 := Real.smoothTransition.le_one ((‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))
  exact ⟨by linarith, by linarith⟩

private lemma v2RadialBump_eq_one {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (hlt : r₁ < r₂) {x : Euc2}
    (hx : ‖x‖ ≤ r₁) : v2RadialBump r₁ r₂ x = 1 := by
  unfold v2RadialBump
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hnum : ‖x‖ ^ 2 - r₁ ^ 2 ≤ 0 := by nlinarith [norm_nonneg x]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero]

private lemma v2RadialBump_eq_zero {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (hlt : r₁ < r₂) {x : Euc2}
    (hx : r₂ ≤ ‖x‖) : v2RadialBump r₁ r₂ x = 0 := by
  unfold v2RadialBump
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hge : 1 ≤ (‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2) := by
    rw [one_le_div hden]; nlinarith [norm_nonneg x]
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

/-- Standard outer cutoff on `Euc2`: `1` on `‖x‖ ≤ 1/8`, `0` on `‖x‖ ≥ 1/4`. -/
private def v2OuterBump : Euc2 → ℝ := v2RadialBump (1 / 8) (1 / 4)

private lemma v2OuterBump_exists_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Euc2, ‖fderiv ℝ v2OuterBump x‖ ≤ C := by
  have hcd : ContDiff ℝ ∞ v2OuterBump := v2RadialBump_contDiff (1 / 8) (1 / 4)
  have hcont : Continuous (fun x : Euc2 => fderiv ℝ v2OuterBump x) :=
    hcd.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc2) (1 / 4)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 1 / 4
  · exact (hM x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
  · have hlt : (1 / 4 : ℝ) < ‖x‖ := lt_of_not_ge hx
    have hev : v2OuterBump =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hlt)] with y hy
      exact v2RadialBump_eq_zero (by norm_num) (by norm_num) hy.le
    rw [hev.fderiv_eq]
    simp only [fderiv_const_apply, norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)

/-- Perturbation `x ↦ x + f x` on a Banach space with `‖fderiv ℝ f x‖ ≤ 1/2` is globally bijective
with bijective Fréchet derivative everywhere. -/
private lemma v2_small_perturbation_bijective {f : Euc2 → Euc2}
    (hf : ContDiff ℝ ∞ f) (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ (1 / 2 : ℝ)) :
    Function.Bijective (fun x => x + f x) ∧
    ∀ x, Function.Bijective (fderiv ℝ (fun y => y + f y) x) := by
  have hlip : LipschitzWith (1 / 2 : NNReal) f := by
    have hOn : LipschitzOnWith (1 / 2 : NNReal) f univ :=
      Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => hf.differentiable (by simp) x)
        (fun x _ => by exact_mod_cast hb x) convex_univ
    exact lipschitzOnWith_univ.mp hOn
  constructor
  · refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have hsub : x - y = f y - f x := by
        rw [sub_eq_sub_iff_add_eq_add]
        simpa [add_comm] using hxy
      have hd : dist x y ≤ (1 / 2 : ℝ) * dist x y := by
        calc dist x y = ‖x - y‖ := dist_eq_norm x y
          _ = ‖f y - f x‖ := by rw [hsub]
          _ = dist (f y) (f x) := (dist_eq_norm _ _).symm
          _ ≤ (1 / 2 : ℝ) * dist y x := hlip.dist_le_mul y x
          _ = (1 / 2 : ℝ) * dist x y := by rw [dist_comm]
      have : dist x y = 0 := by linarith [dist_nonneg (x := x) (y := y)]
      exact dist_eq_zero.mp this
    · let T : Euc2 → Euc2 := fun x => y - f x
      have hT : ContractingWith (1 / 2 : NNReal) T := by
        refine ⟨by norm_num, ?_⟩
        refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
        have h1 : dist (T x₁) (T x₂) = dist (f x₁) (f x₂) := by
          simp only [T, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
        rw [h1]
        exact hlip.dist_le_mul x₁ x₂
      refine ⟨hT.fixedPoint T, ?_⟩
      have hfix : y - f (hT.fixedPoint T) = hT.fixedPoint T := hT.fixedPoint_isFixedPt
      calc hT.fixedPoint T + f (hT.fixedPoint T)
          = (y - f (hT.fixedPoint T)) + f (hT.fixedPoint T) := by rw [hfix]
        _ = y := sub_add_cancel _ _
  · intro x
    have hfd : fderiv ℝ (fun y => y + f y) x =
        ContinuousLinearMap.id ℝ Euc2 + fderiv ℝ f x := by
      have h1 : HasFDerivAt (fun y : Euc2 => y) (ContinuousLinearMap.id ℝ Euc2) x :=
        hasFDerivAt_id x
      have h2 : HasFDerivAt f (fderiv ℝ f x) x := (hf.differentiable (by simp) x).hasFDerivAt
      exact (h1.add h2).fderiv
    rw [hfd]
    have hlt : ‖-(fderiv ℝ f x)‖ < 1 := by
      rw [norm_neg]; exact (hb x).trans_lt (by norm_num)
    have hunit : IsUnit (1 - (-(fderiv ℝ f x))) :=
      isUnit_one_sub_of_norm_lt_one hlt
    rw [sub_neg_eq_add] at hunit
    obtain ⟨u, hu⟩ := hunit
    have hu' : (u : Euc2 →L[ℝ] Euc2) = ContinuousLinearMap.id ℝ Euc2 + fderiv ℝ f x := hu
    rw [← hu']
    refine ⟨fun v₁ v₂ h => ?_, fun w => ⟨(↑u⁻¹ : Euc2 →L[ℝ] Euc2) w, ?_⟩⟩
    · have := congrArg (↑u⁻¹ : Euc2 →L[ℝ] Euc2) h
      simpa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def] using this
    · change ((u : Euc2 →L[ℝ] Euc2) * (↑u⁻¹ : Euc2 →L[ℝ] Euc2)) w = w
      simp

/-- Explicit 2-shear smooth diffeomorphism on `Euc4`: supported in `closedBall 0 (1/4) × closedBall 0 (1/4)`,
mapping the entire 2-disk `{(v, 0) | ‖v‖ ≤ a}` onto `{(0, v) | ‖v‖ ≤ a}`! -/
theorem v2_exists_patch_disk_shear :
    ∃ (a : ℝ) (Ψ : Euc4 → Euc4),
      0 < a ∧ a ≤ 1 / 32 ∧
      ContDiff ℝ ∞ Ψ ∧
      Function.Bijective Ψ ∧
      (∀ z : Euc4, Function.Bijective (fderiv ℝ Ψ z)) ∧
      (∀ z : Euc4, (1 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ ∨ 1 / 4 ≤ ‖(euc4ToEuc2Prod z).2‖) → Ψ z = z) ∧
      (∀ v : Euc2, ‖v‖ ≤ a → Ψ (euc2ProdToEuc4 (v, 0)) = euc2ProdToEuc4 (0, v)) := by
  obtain ⟨C, hC_pos, hC⟩ := v2OuterBump_exists_deriv_bound
  let a : ℝ := min (1 / 32) (1 / (16 * C))
  have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
  have ha_le32 : a ≤ 1 / 32 := min_le_left _ _
  have ha_C : a * C ≤ 1 / 16 := by
    have h1 : a ≤ 1 / (16 * C) := min_le_right _ _
    have h2 : a * C ≤ (1 / (16 * C)) * C := mul_le_mul_of_nonneg_right h1 hC_pos.le
    have h3 : (1 / (16 * C)) * C = 1 / 16 := by field_simp [hC_pos.ne']
    linarith
  let g₁ : Euc2 → Euc2 := fun v => v2RadialBump a (2 * a) v • v
  let g₂ : Euc2 → Euc2 := fun u => v2RadialBump (3 * a) (6 * a) u • u
  have hg₁_cd : ContDiff ℝ ∞ g₁ := (v2RadialBump_contDiff a (2 * a)).smul contDiff_id
  have hg₂_cd : ContDiff ℝ ∞ g₂ := (v2RadialBump_contDiff (3 * a) (6 * a)).smul contDiff_id
  have hg₁_norm : ∀ v, ‖g₁ v‖ ≤ 2 * a := fun v => by
    by_cases hv : 2 * a ≤ ‖v‖
    · have hz : v2RadialBump a (2 * a) v = 0 :=
        v2RadialBump_eq_zero (r₁ := a) (r₂ := 2 * a) ha_pos.le (by linarith) hv
      simp only [g₁, hz, zero_smul, norm_zero]
      positivity
    · have hv' : ‖v‖ ≤ 2 * a := le_of_not_ge hv
      have hb := v2RadialBump_bounds (r₁ := a) (r₂ := 2 * a) v
      rw [show ‖g₁ v‖ = |v2RadialBump a (2 * a) v| * ‖v‖ from norm_smul _ _,
        abs_of_nonneg hb.1]
      nlinarith [norm_nonneg v]
  have hg₂_norm : ∀ u, ‖g₂ u‖ ≤ 6 * a := fun u => by
    by_cases hu : 6 * a ≤ ‖u‖
    · have hz : v2RadialBump (3 * a) (6 * a) u = 0 :=
        v2RadialBump_eq_zero (r₁ := 3 * a) (r₂ := 6 * a) (by linarith) (by linarith) hu
      simp only [g₂, hz, zero_smul, norm_zero]
      positivity
    · have hu' : ‖u‖ ≤ 6 * a := le_of_not_ge hu
      have hb := v2RadialBump_bounds (r₁ := 3 * a) (r₂ := 6 * a) u
      rw [show ‖g₂ u‖ = |v2RadialBump (3 * a) (6 * a) u| * ‖u‖ from norm_smul _ _,
        abs_of_nonneg hb.1]
      nlinarith [norm_nonneg u]
  let Ψ₁ : Euc2 × Euc2 → Euc2 × Euc2 := fun p => (p.1, p.2 + v2OuterBump p.2 • g₁ p.1)
  let Ψ₂ : Euc2 × Euc2 → Euc2 × Euc2 := fun p => (p.1 + -(v2OuterBump p.1 • g₂ p.2), p.2)
  have hΨ₁_cd : ContDiff ℝ ∞ Ψ₁ :=
    contDiff_fst.prodMk (contDiff_snd.add
      (((v2RadialBump_contDiff (1 / 8) (1 / 4)).comp contDiff_snd).smul (hg₁_cd.comp contDiff_fst)))
  have hΨ₂_cd : ContDiff ℝ ∞ Ψ₂ :=
    (contDiff_fst.add
      ((((v2RadialBump_contDiff (1 / 8) (1 / 4)).comp contDiff_fst).smul (hg₂_cd.comp contDiff_snd)).neg)).prodMk
      contDiff_snd
  have hslice₁ : ∀ v : Euc2,
      Function.Bijective (fun u => u + v2OuterBump u • g₁ v) ∧
      ∀ u, Function.Bijective (fderiv ℝ (fun u' => u' + v2OuterBump u' • g₁ v) u) := fun v => by
    refine v2_small_perturbation_bijective
      ((v2RadialBump_contDiff (1 / 8) (1 / 4)).smul contDiff_const) fun u => ?_
    have hfd : fderiv ℝ (fun u' => v2OuterBump u' • g₁ v) u =
        (fderiv ℝ v2OuterBump u).smulRight (g₁ v) := by
      have h1 : HasFDerivAt v2OuterBump (fderiv ℝ v2OuterBump u) u :=
        ((v2RadialBump_contDiff (1 / 8) (1 / 4)).differentiable (by simp) u).hasFDerivAt
      exact (h1.smul_const (g₁ v)).fderiv
    rw [hfd, ContinuousLinearMap.norm_smulRight_apply]
    nlinarith [hC u, hg₁_norm v, norm_nonneg (fderiv ℝ v2OuterBump u), norm_nonneg (g₁ v)]
  have hslice₂ : ∀ u : Euc2,
      Function.Bijective (fun v => v + -(v2OuterBump v • g₂ u)) ∧
      ∀ v, Function.Bijective (fderiv ℝ (fun v' => v' + -(v2OuterBump v' • g₂ u)) v) := fun u => by
    refine v2_small_perturbation_bijective
      (((v2RadialBump_contDiff (1 / 8) (1 / 4)).smul contDiff_const).neg) fun v => ?_
    have hfd : fderiv ℝ (fun v' => -(v2OuterBump v' • g₂ u)) v =
        -((fderiv ℝ v2OuterBump v).smulRight (g₂ u)) := by
      have h1 : HasFDerivAt v2OuterBump (fderiv ℝ v2OuterBump v) v :=
        ((v2RadialBump_contDiff (1 / 8) (1 / 4)).differentiable (by simp) v).hasFDerivAt
      exact ((h1.smul_const (g₂ u)).neg).fderiv
    rw [hfd, norm_neg, ContinuousLinearMap.norm_smulRight_apply]
    nlinarith [hC v, hg₂_norm u, norm_nonneg (fderiv ℝ v2OuterBump v), norm_nonneg (g₂ u)]
  have hΨ₁_bij : Function.Bijective Ψ₁ := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · have h1 : p.1 = q.1 := by simpa [Ψ₁] using congrArg Prod.fst hpq
      have h2 : p.2 + v2OuterBump p.2 • g₁ p.1 = q.2 + v2OuterBump q.2 • g₁ q.1 := by
        simpa [Ψ₁] using congrArg Prod.snd hpq
      rw [h1] at h2
      exact Prod.ext h1 ((hslice₁ q.1).1.1 h2)
    · obtain ⟨u, hu⟩ := (hslice₁ q.1).1.2 q.2
      exact ⟨(q.1, u), Prod.ext rfl hu⟩
  have hΨ₂_bij : Function.Bijective Ψ₂ := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · have h2 : p.2 = q.2 := by simpa [Ψ₂] using congrArg Prod.snd hpq
      have h1 : p.1 + -(v2OuterBump p.1 • g₂ p.2) = q.1 + -(v2OuterBump q.1 • g₂ q.2) := by
        simpa [Ψ₂] using congrArg Prod.fst hpq
      rw [h2] at h1
      exact Prod.ext ((hslice₂ q.2).1.1 h1) h2
    · obtain ⟨v, hv⟩ := (hslice₂ q.2).1.2 q.1
      exact ⟨(v, q.2), Prod.ext hv rfl⟩
  have hΨ₁_fd : ∀ p, Function.Bijective (fderiv ℝ Ψ₁ p) := fun p => by
    have hcomp_fst : ∀ d : Euc2 × Euc2, (fderiv ℝ Ψ₁ p d).1 = d.1 := fun d => by
      have h1 : HasFDerivAt (Prod.fst ∘ Ψ₁) (ContinuousLinearMap.fst ℝ Euc2 Euc2) p :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := Euc2) (F := Euc2) (p := p)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
      have h2 : HasFDerivAt (Prod.fst ∘ Ψ₁)
          ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp (fderiv ℝ Ψ₁ p)) p :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := Euc2) (F := Euc2) (p := Ψ₁ p)).comp p
          (hΨ₁_cd.differentiable (by simp) p).hasFDerivAt
      exact congrArg (fun L : Euc2 × Euc2 →L[ℝ] Euc2 => L d) (h2.unique h1)
    have hcomp_snd : ∀ du : Euc2,
        (fderiv ℝ Ψ₁ p (0, du)).2 =
          fderiv ℝ (fun u' => u' + v2OuterBump u' • g₁ p.1) p.2 du := fun du => by
      let emb : Euc2 → Euc2 × Euc2 := fun u' => (p.1, u')
      have hemb : HasFDerivAt emb (ContinuousLinearMap.inr ℝ Euc2 Euc2) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have h1 : HasFDerivAt (Prod.snd ∘ Ψ₁ ∘ emb)
          ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp
            ((fderiv ℝ Ψ₁ p).comp (ContinuousLinearMap.inr ℝ Euc2 Euc2))) p.2 :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := Euc2) (F := Euc2) (p := Ψ₁ p)).comp p.2
          ((hΨ₁_cd.differentiable (by simp) p).hasFDerivAt.comp p.2 hemb)
      have h2 : HasFDerivAt (Prod.snd ∘ Ψ₁ ∘ emb)
          (fderiv ℝ (fun u' => u' + v2OuterBump u' • g₁ p.1) p.2) p.2 := by
        have hdiff : DifferentiableAt ℝ (fun u' => u' + v2OuterBump u' • g₁ p.1) p.2 :=
          (contDiff_id.add ((v2RadialBump_contDiff (1 / 8) (1 / 4)).smul contDiff_const)).differentiable (by simp) p.2
        exact hdiff.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      exact congrArg (fun L : Euc2 →L[ℝ] Euc2 => L du) (h1.unique h2)
    refine ⟨fun d₁ d₂ heq => ?_, fun w => ?_⟩
    · have h1 : d₁.1 = d₂.1 := by rw [← hcomp_fst d₁, ← hcomp_fst d₂, heq]
      have hzero : fderiv ℝ Ψ₁ p (0, d₁.2 - d₂.2) = 0 := by
        have hsub : (0, d₁.2 - d₂.2) = d₁ - d₂ := Prod.ext (by simp [h1]) rfl
        rw [hsub, map_sub, heq, sub_self]
      have h2 : d₁.2 - d₂.2 = 0 := (hslice₁ p.1).2 p.2 |>.1 <| by
        rw [← hcomp_snd (d₁.2 - d₂.2), hzero, map_zero]; rfl
      exact Prod.ext h1 (sub_eq_zero.mp h2)
    · obtain ⟨du, hdu⟩ := (hslice₁ p.1).2 p.2 |>.2 (w.2 - (fderiv ℝ Ψ₁ p (w.1, 0)).2)
      refine ⟨(w.1, du), Prod.ext (hcomp_fst _) ?_⟩
      have hsplit : (w.1, du) = (w.1, 0) + (0, du) := Prod.ext (by simp) (by simp)
      rw [hsplit, map_add]
      change (fderiv ℝ Ψ₁ p (w.1, 0)).2 + (fderiv ℝ Ψ₁ p (0, du)).2 = w.2
      rw [hcomp_snd du, hdu, add_sub_cancel]
  have hΨ₂_fd : ∀ p, Function.Bijective (fderiv ℝ Ψ₂ p) := fun p => by
    have hcomp_snd : ∀ d : Euc2 × Euc2, (fderiv ℝ Ψ₂ p d).2 = d.2 := fun d => by
      have h1 : HasFDerivAt (Prod.snd ∘ Ψ₂) (ContinuousLinearMap.snd ℝ Euc2 Euc2) p :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := Euc2) (F := Euc2) (p := p)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
      have h2 : HasFDerivAt (Prod.snd ∘ Ψ₂)
          ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp (fderiv ℝ Ψ₂ p)) p :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := Euc2) (F := Euc2) (p := Ψ₂ p)).comp p
          (hΨ₂_cd.differentiable (by simp) p).hasFDerivAt
      exact congrArg (fun L : Euc2 × Euc2 →L[ℝ] Euc2 => L d) (h2.unique h1)
    have hcomp_fst : ∀ dv : Euc2,
        (fderiv ℝ Ψ₂ p (dv, 0)).1 =
          fderiv ℝ (fun v' => v' + -(v2OuterBump v' • g₂ p.2)) p.1 dv := fun dv => by
      let emb : Euc2 → Euc2 × Euc2 := fun v' => (v', p.2)
      have hemb : HasFDerivAt emb (ContinuousLinearMap.inl ℝ Euc2 Euc2) p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
      have h1 : HasFDerivAt (Prod.fst ∘ Ψ₂ ∘ emb)
          ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp
            ((fderiv ℝ Ψ₂ p).comp (ContinuousLinearMap.inl ℝ Euc2 Euc2))) p.1 :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := Euc2) (F := Euc2) (p := Ψ₂ p)).comp p.1
          ((hΨ₂_cd.differentiable (by simp) p).hasFDerivAt.comp p.1 hemb)
      have h2 : HasFDerivAt (Prod.fst ∘ Ψ₂ ∘ emb)
          (fderiv ℝ (fun v' => v' + -(v2OuterBump v' • g₂ p.2)) p.1) p.1 := by
        have hdiff : DifferentiableAt ℝ (fun v' => v' + -(v2OuterBump v' • g₂ p.2)) p.1 :=
          (contDiff_id.add (((v2RadialBump_contDiff (1 / 8) (1 / 4)).smul contDiff_const).neg)).differentiable
            (by simp) p.1
        exact hdiff.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      exact congrArg (fun L : Euc2 →L[ℝ] Euc2 => L dv) (h1.unique h2)
    refine ⟨fun d₁ d₂ heq => ?_, fun w => ?_⟩
    · have h2 : d₁.2 = d₂.2 := by rw [← hcomp_snd d₁, ← hcomp_snd d₂, heq]
      have hzero : fderiv ℝ Ψ₂ p (d₁.1 - d₂.1, 0) = 0 := by
        have hsub : (d₁.1 - d₂.1, 0) = d₁ - d₂ := Prod.ext rfl (by simp [h2])
        rw [hsub, map_sub, heq, sub_self]
      have h1 : d₁.1 - d₂.1 = 0 := (hslice₂ p.2).2 p.1 |>.1 <| by
        rw [← hcomp_fst (d₁.1 - d₂.1), hzero, map_zero]; rfl
      exact Prod.ext (sub_eq_zero.mp h1) h2
    · obtain ⟨dv, hdv⟩ := (hslice₂ p.2).2 p.1 |>.2 (w.1 - (fderiv ℝ Ψ₂ p (0, w.2)).1)
      refine ⟨(dv, w.2), Prod.ext ?_ (hcomp_snd _)⟩
      have hsplit : (dv, w.2) = (dv, 0) + (0, w.2) := Prod.ext (by simp) (by simp)
      rw [hsplit, map_add]
      change (fderiv ℝ Ψ₂ p (dv, 0)).1 + (fderiv ℝ Ψ₂ p (0, w.2)).1 = w.1
      rw [hcomp_fst dv, hdv, sub_add_cancel]
  let Ψ : Euc4 → Euc4 := euc2ProdToEuc4 ∘ Ψ₂ ∘ Ψ₁ ∘ euc4ToEuc2Prod
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    contDiff_euc2ProdToEuc4.comp (hΨ₂_cd.comp (hΨ₁_cd.comp contDiff_euc4ToEuc2Prod))
  have hEuc_bij₁ : Function.Bijective euc4ToEuc2Prod :=
    ⟨fun x y h => by simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using congrArg euc2ProdToEuc4 h,
     fun p => ⟨euc2ProdToEuc4 p, euc4ToEuc2Prod_euc2ProdToEuc4 p⟩⟩
  have hEuc_bij₂ : Function.Bijective euc2ProdToEuc4 :=
    ⟨fun x y h => by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4ToEuc2Prod h,
     fun z => ⟨euc4ToEuc2Prod z, euc2ProdToEuc4_euc4ToEuc2Prod z⟩⟩
  have hEuc_fd₁ : ∀ z, Function.Bijective (fderiv ℝ euc4ToEuc2Prod z) := fun z => by
    have h1 := (contDiff_euc2ProdToEuc4.differentiable (by simp) (euc4ToEuc2Prod z)).hasFDerivAt.comp z
      (contDiff_euc4ToEuc2Prod.differentiable (by simp) z).hasFDerivAt
    have h2 : HasFDerivAt (euc2ProdToEuc4 ∘ euc4ToEuc2Prod) (ContinuousLinearMap.id ℝ Euc4) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall fun w => euc2ProdToEuc4_euc4ToEuc2Prod w)
    have h3 := (contDiff_euc4ToEuc2Prod.differentiable (by simp) (euc2ProdToEuc4 (euc4ToEuc2Prod z))).hasFDerivAt.comp
      (euc4ToEuc2Prod z) (contDiff_euc2ProdToEuc4.differentiable (by simp) (euc4ToEuc2Prod z)).hasFDerivAt
    have h4 : HasFDerivAt (euc4ToEuc2Prod ∘ euc2ProdToEuc4)
        (ContinuousLinearMap.id ℝ (Euc2 × Euc2)) (euc4ToEuc2Prod z) :=
      (hasFDerivAt_id (euc4ToEuc2Prod z)).congr_of_eventuallyEq
        (Eventually.of_forall fun w => euc4ToEuc2Prod_euc2ProdToEuc4 w)
    have hL := h1.unique h2
    have hR := h3.unique h4
    refine ⟨fun v₁ v₂ h => ?_, fun w => ⟨fderiv ℝ euc2ProdToEuc4 (euc4ToEuc2Prod z) w, ?_⟩⟩
    · have hv := congrArg (fderiv ℝ euc2ProdToEuc4 (euc4ToEuc2Prod z)) h
      simpa [← ContinuousLinearMap.comp_apply, hL] using hv
    · have hw := congrArg (fun L : Euc2 × Euc2 →L[ℝ] Euc2 × Euc2 => L w) hR
      simpa [ContinuousLinearMap.comp_apply, euc2ProdToEuc4_euc4ToEuc2Prod] using hw
  have hEuc_fd₂ : ∀ p, Function.Bijective (fderiv ℝ euc2ProdToEuc4 p) := fun p => by
    have h1 := (contDiff_euc4ToEuc2Prod.differentiable (by simp) (euc2ProdToEuc4 p)).hasFDerivAt.comp p
      (contDiff_euc2ProdToEuc4.differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt (euc4ToEuc2Prod ∘ euc2ProdToEuc4) (ContinuousLinearMap.id ℝ (Euc2 × Euc2)) p :=
      (hasFDerivAt_id p).congr_of_eventuallyEq (Eventually.of_forall fun w => euc4ToEuc2Prod_euc2ProdToEuc4 w)
    have h3 := (contDiff_euc2ProdToEuc4.differentiable (by simp) (euc4ToEuc2Prod (euc2ProdToEuc4 p))).hasFDerivAt.comp
      (euc2ProdToEuc4 p) (contDiff_euc4ToEuc2Prod.differentiable (by simp) (euc2ProdToEuc4 p)).hasFDerivAt
    have h4 : HasFDerivAt (euc2ProdToEuc4 ∘ euc4ToEuc2Prod)
        (ContinuousLinearMap.id ℝ Euc4) (euc2ProdToEuc4 p) :=
      (hasFDerivAt_id (euc2ProdToEuc4 p)).congr_of_eventuallyEq
        (Eventually.of_forall fun w => euc2ProdToEuc4_euc4ToEuc2Prod w)
    have hL := h1.unique h2
    have hR := h3.unique h4
    refine ⟨fun v₁ v₂ h => ?_, fun w => ⟨fderiv ℝ euc4ToEuc2Prod (euc2ProdToEuc4 p) w, ?_⟩⟩
    · have hv := congrArg (fderiv ℝ euc4ToEuc2Prod (euc2ProdToEuc4 p)) h
      simpa [← ContinuousLinearMap.comp_apply, hL] using hv
    · have hw := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hR
      simpa [ContinuousLinearMap.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4] using hw
  refine ⟨a, Ψ, ha_pos, ha_le32, hΨ_cd,
    hEuc_bij₂.comp (hΨ₂_bij.comp (hΨ₁_bij.comp hEuc_bij₁)), fun z => ?_, fun z hz => ?_, fun v hv => ?_⟩
  · have hcomp := ((contDiff_euc2ProdToEuc4.differentiable (by simp) _).hasFDerivAt.comp _
      ((hΨ₂_cd.differentiable (by simp) _).hasFDerivAt.comp _
        ((hΨ₁_cd.differentiable (by simp) _).hasFDerivAt.comp z
          (contDiff_euc4ToEuc2Prod.differentiable (by simp) z).hasFDerivAt))).fderiv
    change Function.Bijective (fderiv ℝ (euc2ProdToEuc4 ∘ Ψ₂ ∘ Ψ₁ ∘ euc4ToEuc2Prod) z)
    rw [hcomp]
    exact (hEuc_fd₂ _).comp ((hΨ₂_fd _).comp ((hΨ₁_fd _).comp (hEuc_fd₁ z)))
  · let p := euc4ToEuc2Prod z
    have hΨ₁_id : Ψ₁ p = p := by
      rcases hz with h1 | h2
      · have hz1 : v2RadialBump a (2 * a) p.1 = 0 :=
          v2RadialBump_eq_zero (r₁ := a) (r₂ := 2 * a) ha_pos.le (by linarith) (by linarith)
        have hg : g₁ p.1 = 0 := by simp only [g₁, hz1, zero_smul]
        simp [Ψ₁, hg]
      · have hη : v2OuterBump p.2 = 0 :=
          v2RadialBump_eq_zero (r₁ := 1 / 8) (r₂ := 1 / 4) (by norm_num) (by norm_num) h2
        simp [Ψ₁, hη]
    have hΨ₂_id : Ψ₂ p = p := by
      rcases hz with h1 | h2
      · have hη : v2OuterBump p.1 = 0 :=
          v2RadialBump_eq_zero (r₁ := 1 / 8) (r₂ := 1 / 4) (by norm_num) (by norm_num) h1
        simp [Ψ₂, hη]
      · have hz2 : v2RadialBump (3 * a) (6 * a) p.2 = 0 :=
          v2RadialBump_eq_zero (r₁ := 3 * a) (r₂ := 6 * a) (by linarith) (by linarith) (by linarith)
        have hg : g₂ p.2 = 0 := by simp only [g₂, hz2, zero_smul]
        simp [Ψ₂, hg]
    change euc2ProdToEuc4 (Ψ₂ (Ψ₁ p)) = z
    rw [hΨ₁_id, hΨ₂_id, euc2ProdToEuc4_euc4ToEuc2Prod]
  · change euc2ProdToEuc4 (Ψ₂ (Ψ₁ (euc4ToEuc2Prod (euc2ProdToEuc4 (v, 0))))) = euc2ProdToEuc4 (0, v)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hη0 : v2OuterBump 0 = 1 :=
      v2RadialBump_eq_one (r₁ := 1 / 8) (r₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    have hg1 : g₁ v = v := by
      have h1 : v2RadialBump a (2 * a) v = 1 :=
        v2RadialBump_eq_one (r₁ := a) (r₂ := 2 * a) ha_pos.le (by linarith) hv
      simp only [g₁, h1, one_smul]
    have hηv : v2OuterBump v = 1 :=
      v2RadialBump_eq_one (r₁ := 1 / 8) (r₂ := 1 / 4) (by norm_num) (by norm_num) (by linarith)
    have hg2 : g₂ v = v := by
      have h2 : v2RadialBump (3 * a) (6 * a) v = 1 :=
        v2RadialBump_eq_one (r₁ := 3 * a) (r₂ := 6 * a) (by linarith) (by linarith) (by linarith)
      simp only [g₂, h2, one_smul]
    simp [Ψ₁, Ψ₂, hη0, hg1, hηv, hg2]

/-- Canonical Stage-1 product-patch coordinate map around `D.Q.hitBase k₀`. -/
def v2DualPatchMap
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    (D : P1BDirectPreparedData ε P OG) (k₀ : OG.κ) (z : Euc4) : M :=
  (D.G_W k₀).stage1.baseMap
    (euc2ProdToEuc4 (D.Q.hitBase k₀ + D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1,
      (euc4ToEuc2Prod z).2))

/-- Compact inner sub-box `closedBall 0 (1/4) × closedBall 0 (1/4)` of `D.Q.product_patch k₀`. -/
def v2DualPatchBox
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    (D : P1BDirectPreparedData ε P OG) (k₀ : OG.κ) : Set M :=
  v2DualPatchMap D k₀ '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 / 4}

/-- **KILLER ATTACK 2 OBSTRUCTION ON `P1BDirectOneStoreyCappedTowerV2` (Route A Seam Defect)**:
For ANY `(D, H5, C1)` where `(C1.T6 k₀)` realizes the intended clean Stage-1 product patch around
`D.Q.hitBase k₀`, post-composing `(C1.T6 k₀).Φ` with our compactly supported smooth 2-shear
diffeomorphism inside `D.Q.product_patch k₀` produces a **100% valid `C1' : P1BDirectOneStoreyCappedTowerV2 D H5`**
satisfying ALL 10 fields (including ALL FOUR `T6_dual_*_clear` fields AND `AllUncappedNonempty`),
whose Stage 1 collides with `(D.Q.dual k₀).core` along a **full 2-dimensional closed disk**
(uncountably many non-transverse intersection points, refuting `hit_unique` and `hit_transverse`!). -/
theorem v2_attack2_dual_clear_admits_2disk_tangency
    {ε : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (k₀ : OG.κ)
    (hK_in_V : v2DualPatchBox D k₀ ⊆ (C1.T6 k₀).Φ '' (C1.T6 k₀).W)
    (hK_core : ∀ v : Euc2, ‖v‖ ≤ 1 / 4 →
      v2DualPatchMap D k₀ (euc2ProdToEuc4 (v, 0)) ∈ (C1.T6 k₀).Φ '' (C1.T6 k₀).tower.support)
    (hK_disj_L : Disjoint (v2DualPatchBox D k₀) ((C1.T6 k₀).Φ '' (C1.T6 k₀).L))
    (hK_disj_cap7 : ∀ l t, Disjoint (v2DualPatchBox D k₀) (range (C1.cap7 l t).disc.disc.framing)) :
    ∃ (C1' : P1BDirectOneStoreyCappedTowerV2 D H5) (a : ℝ) (_ : 0 < a) (ha1 : a ≤ 1 / 32),
      (∀ u : Euc2, (hu : ‖u‖ ≤ a) →
        (D.Q.dual k₀).core (D.Q.patch k₀ ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩) ∈
          (C1'.T6 k₀).Φ '' (C1'.T6 k₀).tower.support) ∧
      ((C1'.T6 k₀).Φ '' (C1'.T6 k₀).tower.support ∩ range (D.Q.dual k₀).core).Infinite := by
  classical
  let let_patch : Euc4 → M := v2DualPatchMap D k₀
  let K_box : Set M := v2DualPatchBox D k₀
  obtain ⟨a, Ψ, ha_pos, ha_le32, hΨ_cd, hΨ_bij, hΨ_fd, hΨ_id, hΨ_disk⟩ :=
    v2_exists_patch_disk_shear
  let S₁ := (D.G_W k₀).stage1
  let A_aff : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (D.Q.hitBase k₀ + D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1,
      (euc4ToEuc2Prod z).2)
  let A_inv : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 ((D.Q.patchRadius k₀)⁻¹ • ((euc4ToEuc2Prod w).1 - D.Q.hitBase k₀),
      (euc4ToEuc2Prod w).2)
  have hA_cd : ContDiff ℝ ∞ A_aff := by
    have h1 : ContDiff ℝ ∞ (fun z : Euc4 =>
        D.Q.hitBase k₀ + D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1) :=
      contDiff_const.add ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).const_smul (D.Q.patchRadius k₀))
    exact contDiff_euc2ProdToEuc4.comp (h1.prodMk (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
  have hAinv_cd : ContDiff ℝ ∞ A_inv := by
    have h1 : ContDiff ℝ ∞ (fun w : Euc4 =>
        (D.Q.patchRadius k₀)⁻¹ • ((euc4ToEuc2Prod w).1 - D.Q.hitBase k₀)) :=
      ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).sub contDiff_const).const_smul (D.Q.patchRadius k₀)⁻¹
    exact contDiff_euc2ProdToEuc4.comp (h1.prodMk (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
  have hA_left : LeftInverse A_inv A_aff := fun z => by
    simp only [A_inv, A_aff, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
      inv_smul_smul₀ (D.Q.patchRadius_pos k₀).ne']
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hA_right : RightInverse A_inv A_aff := fun w => by
    simp only [A_inv, A_aff, euc4ToEuc2Prod_euc2ProdToEuc4,
      smul_inv_smul₀ (D.Q.patchRadius_pos k₀).ne', add_sub_cancel]
    exact euc2ProdToEuc4_euc4ToEuc2Prod w
  have hA_fd : ∀ z, Function.Bijective (fderiv ℝ A_aff z) := fun z => by
    have h1 := (hAinv_cd.differentiable (by simp) (A_aff z)).hasFDerivAt.comp z
      (hA_cd.differentiable (by simp) z).hasFDerivAt
    have h2 : HasFDerivAt (A_inv ∘ A_aff) (ContinuousLinearMap.id ℝ Euc4) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall fun w => hA_left w)
    have h3 := (hA_cd.differentiable (by simp) (A_inv (A_aff z))).hasFDerivAt.comp (A_aff z)
      (hAinv_cd.differentiable (by simp) (A_aff z)).hasFDerivAt
    have h4 : HasFDerivAt (A_aff ∘ A_inv) (ContinuousLinearMap.id ℝ Euc4) (A_aff z) :=
      (hasFDerivAt_id (A_aff z)).congr_of_eventuallyEq (Eventually.of_forall fun w => hA_right w)
    have hL := h1.unique h2
    have hR := h3.unique h4
    refine ⟨fun v₁ v₂ h => ?_, fun w => ⟨fderiv ℝ A_inv (A_aff z) w, ?_⟩⟩
    · have hv := congrArg (fderiv ℝ A_inv (A_aff z)) h
      simpa [← ContinuousLinearMap.comp_apply, hL] using hv
    · have hw := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hR
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hw
      rw [hA_left z] at hw
      exact hw
  let Q_box : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 / 4}
  let B_dom : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 / 2}
  have hB_open : IsOpen B_dom :=
    (isOpen_lt (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
      (isOpen_lt (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const)
  have hQ_sub_B : Q_box ⊆ B_dom := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hQ_cpt : IsCompact Q_box := by
    have hprod : IsCompact (closedBall (0 : Euc2) (1 / 4) ×ˢ closedBall (0 : Euc2) (1 / 4)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have heq : Q_box = euc2ProdToEuc4 '' (closedBall (0 : Euc2) (1 / 4) ×ˢ closedBall (0 : Euc2) (1 / 4)) := by
      ext z; constructor
      · intro hz
        exact ⟨euc4ToEuc2Prod z, ⟨mem_closedBall_zero_iff.mpr hz.1, mem_closedBall_zero_iff.mpr hz.2⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
        rw [mem_closedBall_zero_iff] at h1 h2
        simpa [Q_box, euc4ToEuc2Prod_euc2ProdToEuc4] using And.intro h1 h2
    rw [heq]
    exact hprod.image contDiff_euc2ProdToEuc4.continuous
  have hA_punc : ∀ z ∈ B_dom, A_aff z ∈ handleToEuc4 '' puncturedDiscBase S₁.toThickened.genus S₁.genus_pos := by
    intro z hz
    have hv : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by linarith [hz.1]
    have hu : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by linarith [hz.2]
    have hrad : ‖D.Q.hitBase k₀ + D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1‖ ≤ 1 := by
      calc ‖D.Q.hitBase k₀ + D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1‖
          ≤ ‖D.Q.hitBase k₀‖ + ‖D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1‖ := norm_add_le _ _
        _ = ‖D.Q.hitBase k₀‖ + D.Q.patchRadius k₀ * ‖(euc4ToEuc2Prod z).1‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (D.Q.patchRadius_pos k₀)]
        _ ≤ ‖D.Q.hitBase k₀‖ + D.Q.patchRadius k₀ := by
            nlinarith [D.Q.patchRadius_pos k₀]
        _ ≤ 1 := (D.Q.hit_room k₀).le
    let p : StandardHandle :=
      (⟨D.Q.hitBase k₀ + D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hrad⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hu⟩)
    refine ⟨p, fun j => ?_, rfl⟩
    have htri := norm_sub_le (D.Q.hitBase k₀ - punctureCenter S₁.toThickened.genus j)
      (-(D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1))
    have hadd : (D.Q.hitBase k₀ + D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1) -
        punctureCenter S₁.toThickened.genus j =
        (D.Q.hitBase k₀ - punctureCenter S₁.toThickened.genus j) +
        D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1 := by abel
    have hrev : ‖D.Q.hitBase k₀ - punctureCenter S₁.toThickened.genus j‖ ≤
        ‖(D.Q.hitBase k₀ + D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1) -
          punctureCenter S₁.toThickened.genus j‖ + D.Q.patchRadius k₀ * ‖(euc4ToEuc2Prod z).1‖ := by
      have hsub := norm_add_le
        ((D.Q.hitBase k₀ + D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1) -
          punctureCenter S₁.toThickened.genus j)
        (-(D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1))
      have heq : ((D.Q.hitBase k₀ + D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1) -
          punctureCenter S₁.toThickened.genus j) + -(D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1) =
          D.Q.hitBase k₀ - punctureCenter S₁.toThickened.genus j := by abel
      rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (D.Q.patchRadius_pos k₀)] at hsub
      exact hsub
    have hpunc := D.Q.hit_avoids_punctures k₀ j
    nlinarith [D.Q.patchRadius_pos k₀]
  have hθ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ let_patch B_dom :=
    S₁.contMDiffOn_baseMap.comp hA_cd.contMDiff.contMDiffOn
      (fun z hz => S₁.base_subset_dom (hA_punc z hz))
  have hθ_inj : InjOn let_patch B_dom := fun z₁ hz₁ z₂ hz₂ heq =>
    hA_left.injective (S₁.injOn_base (hA_punc z₁ hz₁) (hA_punc z₂ hz₂) heq)
  have hθ_fd : ∀ z ∈ B_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (let_patch z) ∘ let_patch) z) := by
    intro z hz
    have he : ContDiffAt ℝ ∞ (chartAt Euc4 (S₁.baseMap (A_aff z)) ∘ S₁.baseMap) (A_aff z) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S₁.baseMap (A_aff z))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (A_aff z)
          (S₁.contMDiffOn_baseMap.contMDiffAt
            (S₁.isOpen_baseOpenDom.mem_nhds (S₁.base_subset_dom (hA_punc z hz)))))
    have hcomp := (he.differentiableAt (by simp)).hasFDerivAt.comp z (hA_cd.differentiable (by simp) z).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S₁.baseMap (A_aff z)) ∘ S₁.baseMap) ∘ A_aff) z)
    rw [hcomp.fderiv]
    exact (S₁.bij_fderiv_baseMap (A_aff z) (S₁.base_subset_dom (hA_punc z hz))).comp (hA_fd z)
  let B_open : Set M := let_patch '' B_dom
  have hB_openM : IsOpen B_open :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hB_open hθ_cd hθ_fd hB_open Subset.rfl
  have hK_cpt : IsCompact K_box :=
    hQ_cpt.image_of_continuousOn (hθ_cd.continuousOn.mono hQ_sub_B)
  have hK_sub_B : K_box ⊆ B_open := image_mono hQ_sub_B
  have hK_sub_dual : K_box ⊆ range (D.Q.dual k₀).framing := by
    rintro _ ⟨z, hz, rfl⟩
    let v : ClosedD2 := ⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (by linarith [hz.1])⟩
    let u : ClosedD2 := ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (by linarith [hz.2])⟩
    refine ⟨(D.Q.patch k₀ u, v), ?_⟩
    exact D.Q.product_patch k₀ u v
  have hK_sub_stage1 : K_box ⊆ S₁.toThickened.thickening := by
    rintro _ ⟨z, hz, rfl⟩
    rw [S₁.thickening_eq]
    exact Or.inl ⟨A_aff z, hA_punc z (hQ_sub_B hz), rfl⟩
  have hK_sub_body : K_box ⊆ (D.G_W k₀).toEmbeddedCappedGrope4D.bodyCarrier :=
    hK_sub_stage1.trans (subset_union_left.trans subset_union_left)
  -- `Ψ` preserves `Q_box` and `B_dom` (bijectively!).
  have hΨ_maps_Q : ∀ z, z ∈ Q_box ↔ Ψ z ∈ Q_box := fun z => by
    constructor
    · intro hz
      by_contra hnot
      have hne : 1 / 4 ≤ ‖(euc4ToEuc2Prod (Ψ z)).1‖ ∨ 1 / 4 ≤ ‖(euc4ToEuc2Prod (Ψ z)).2‖ := by
        by_contra hlt; push Not at hlt; exact hnot ⟨hlt.1.le, hlt.2.le⟩
      have hfix : Ψ (Ψ z) = Ψ z := hΨ_id (Ψ z) hne
      have hzz : Ψ z = z := hΨ_bij.1 hfix
      exact hnot (hzz.symm ▸ hz)
    · intro hΨz
      by_contra hnot
      have hne : 1 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ ∨ 1 / 4 ≤ ‖(euc4ToEuc2Prod z).2‖ := by
        by_contra hlt; push Not at hlt; exact hnot ⟨hlt.1.le, hlt.2.le⟩
      exact hnot (hΨ_id z hne ▸ hΨz)
  have hΨ_maps_B : ∀ z, z ∈ B_dom ↔ Ψ z ∈ B_dom := fun z => by
    by_cases hz : z ∈ Q_box
    · exact ⟨fun _ => hQ_sub_B ((hΨ_maps_Q z).mp hz), fun _ => hQ_sub_B hz⟩
    · have hne : 1 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ ∨ 1 / 4 ≤ ‖(euc4ToEuc2Prod z).2‖ := by
        by_contra hlt; push Not at hlt; exact hz ⟨hlt.1.le, hlt.2.le⟩
      rw [hΨ_id z hne]
  -- Define `Ψ_inv` and lift `Ψ`, `Ψ_inv` globally to `M`.
  let Ψ_inv : Euc4 → Euc4 := Function.surjInv hΨ_bij.2
  have hΨ_left : LeftInverse Ψ_inv Ψ := Function.leftInverse_surjInv hΨ_bij
  have hΨ_right : RightInverse Ψ_inv Ψ := Function.rightInverse_surjInv hΨ_bij.2
  have hΨinv_id : ∀ z, (1 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ ∨ 1 / 4 ≤ ‖(euc4ToEuc2Prod z).2‖) →
      Ψ_inv z = z := fun z hz => by
    have := hΨ_id z hz
    calc Ψ_inv z = Ψ_inv (Ψ z) := by rw [this]
      _ = z := hΨ_left z
  have hΨinv_maps_B : ∀ z, z ∈ B_dom ↔ Ψ_inv z ∈ B_dom := fun z => by
    conv_lhs => rw [← hΨ_right z]
    exact (hΨ_maps_B (Ψ_inv z)).symm
  let θ_inv : M → Euc4 := fun x =>
    if hx : x ∈ B_open then Classical.choose hx else 0
  have hθ_inv_mem : ∀ {x}, x ∈ B_open → θ_inv x ∈ B_dom := fun hx => by
    simp only [θ_inv, dite_eq_left, hx]; exact (Classical.choose_spec hx).1
  have hθ_inv_right : ∀ {x}, x ∈ B_open → let_patch (θ_inv x) = x := fun hx => by
    simp only [θ_inv, dite_eq_left, hx]; exact (Classical.choose_spec hx).2
  have hθ_inv_left : ∀ {z}, z ∈ B_dom → θ_inv (let_patch z) = z := fun {z} hz =>
    hθ_inj (hθ_inv_mem ⟨z, hz, rfl⟩) hz (hθ_inv_right ⟨z, hz, rfl⟩)
  -- Local smoothness and bijective derivative of `θ_inv` on `B_open`.
  have hθ_inv_loc : ∀ x ∈ B_open,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ θ_inv x ∧
      Function.Bijective (fderiv ℝ (θ_inv ∘ (chartAt Euc4 x).symm) (chartAt Euc4 x x)) := by
    intro x hx
    let z := θ_inv x
    have hz : z ∈ B_dom := hθ_inv_mem hx
    have hzx : let_patch z = x := hθ_inv_right hx
    let e := chartAt Euc4 x
    have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (let_patch z) := by
      rw [hzx]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := x)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 x))
    have hcd_eθ : ContDiffAt ℝ ∞ (e ∘ let_patch) z :=
      contMDiffAt_iff_contDiffAt.mp (he_at.comp z (hθ_cd.contMDiffAt (hB_open.mem_nhds hz)))
    have hfd_e : Function.Bijective (fderiv ℝ (e ∘ let_patch) z) := by
      dsimp only [e]; rw [← hzx]; exact hθ_fd z hz
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ let_patch) z).toLinearMap hfd_e).toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt (e ∘ let_patch) (L : Euc4 →L[ℝ] Euc4) z :=
      (hcd_eθ.hasStrictFDerivAt_fderiv (by simp)).congr_fderiv (by ext v; rfl)
    let φ := hstrict.toOpenPartialHomeomorph (e ∘ let_patch)
    have hcd_locInv : ContDiffAt ℝ ∞ φ.symm (e (let_patch z)) := by
      have hz_tgt : e (let_patch z) ∈ φ.target := φ.map_source hstrict.mem_toOpenPartialHomeomorph_source
      have hφz : φ.symm (e (let_patch z)) = z := φ.left_inv hstrict.mem_toOpenPartialHomeomorph_source
      have hfd_φ : HasFDerivAt (φ : Euc4 → Euc4) (L : Euc4 →L[ℝ] Euc4) (φ.symm (e (let_patch z))) := by
        rw [hφz]; exact hstrict.hasFDerivAt
      have hcd_φ : ContDiffAt ℝ ∞ (φ : Euc4 → Euc4) (φ.symm (e (let_patch z))) := by
        rw [hφz]; exact hcd_eθ
      exact φ.contDiffAt_symm hz_tgt hfd_φ hcd_φ
    have hfd_locInv : HasFDerivAt φ.symm (L.symm : Euc4 →L[ℝ] Euc4) (e x) := by
      rw [← hzx]; exact hstrict.to_localInverse.hasFDerivAt
    have hev_inv : (θ_inv ∘ e.symm) =ᶠ[𝓝 (e x)] φ.symm := by
      have hsrc : z ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
      have hmem_tgt : e x ∈ φ.target := by
        rw [← hzx]; exact φ.map_source hsrc
      have hcont_symm : ContinuousAt φ.symm (e x) := φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hmem_tgt)
      have hφ_z : φ.symm (e x) = z := by rw [← hzx]; exact φ.left_inv hsrc
      have h1 : ∀ᶠ y in 𝓝 (e x), φ.symm y ∈ B_dom :=
        hcont_symm.eventually (hB_open.mem_nhds (hφ_z.symm ▸ hz))
      have h2 : ∀ᶠ y in 𝓝 (e x), y ∈ φ.target := φ.open_target.mem_nhds hmem_tgt
      have h3 : ∀ᶠ y in 𝓝 (e x), y ∈ e.target := e.open_target.mem_nhds (mem_chart_target Euc4 x)
      have hcont_θ_at : ContinuousAt let_patch (φ.symm (e x)) := by
        rw [hφ_z]; exact hθ_cd.continuousOn.continuousAt (hB_open.mem_nhds hz)
      have h4 : ∀ᶠ y in 𝓝 (e x), let_patch (φ.symm y) ∈ e.source :=
        (hcont_θ_at.comp hcont_symm).eventually
          (e.open_source.mem_nhds (by change let_patch (φ.symm (e x)) ∈ e.source; rw [hφ_z, hzx]; exact mem_chart_source Euc4 x))
      filter_upwards [h1, h2, h3, h4] with y hyB hyT hyET hyS
      have hright : e (let_patch (φ.symm y)) = y := φ.right_inv hyT
      have hright' : e (let_patch (φ.symm y)) = e (e.symm y) := hright.trans (e.right_inv hyET).symm
      have hpt : let_patch (φ.symm y) = e.symm y :=
        e.injOn hyS (e.map_target hyET) hright'
      change θ_inv (e.symm y) = φ.symm y
      rw [← hpt, hθ_inv_left hyB]
    refine ⟨?_, ?_⟩
    · have hcd_comp : ContDiffAt ℝ ∞ (θ_inv ∘ e.symm) (e x) :=
        (hzx ▸ hcd_locInv).congr_of_eventuallyEq hev_inv
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (θ_inv ∘ e.symm) (e x) :=
        contMDiffAt_iff_contDiffAt.mpr hcd_comp
      have he_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e x :=
        (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := x)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 x))
      refine (hmd.comp x he_md).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds (mem_chart_source Euc4 x)] with y hy
      exact (congrArg θ_inv (e.left_inv hy)).symm
    · rw [hev_inv.fderiv_eq, hfd_locInv.fderiv]
      exact L.symm.bijective
  -- Global diffeomorphism `ψ_M : M → M` supported in `K_box`.
  let ψ_M : M → M := fun x => if x ∈ B_open then let_patch (Ψ (θ_inv x)) else x
  let ψ_inv : M → M := fun x => if x ∈ B_open then let_patch (Ψ_inv (θ_inv x)) else x
  have hψ_id : ∀ x, x ∉ K_box → ψ_M x = x := fun x hx => by
    by_cases hB : x ∈ B_open
    · simp only [ψ_M, hB, ↓reduceIte]
      have hnotQ : θ_inv x ∉ Q_box := fun hq => hx ⟨θ_inv x, hq, hθ_inv_right hB⟩
      have hne : 1 / 4 ≤ ‖(euc4ToEuc2Prod (θ_inv x)).1‖ ∨ 1 / 4 ≤ ‖(euc4ToEuc2Prod (θ_inv x)).2‖ := by
        by_contra hlt; push Not at hlt; exact hnotQ ⟨hlt.1.le, hlt.2.le⟩
      rw [hΨ_id _ hne, hθ_inv_right hB]
    · simp [ψ_M, hB]
  have hψinv_id : ∀ x, x ∉ K_box → ψ_inv x = x := fun x hx => by
    by_cases hB : x ∈ B_open
    · simp only [ψ_inv, hB, ↓reduceIte]
      have hnotQ : θ_inv x ∉ Q_box := fun hq => hx ⟨θ_inv x, hq, hθ_inv_right hB⟩
      have hne : 1 / 4 ≤ ‖(euc4ToEuc2Prod (θ_inv x)).1‖ ∨ 1 / 4 ≤ ‖(euc4ToEuc2Prod (θ_inv x)).2‖ := by
        by_contra hlt; push Not at hlt; exact hnotQ ⟨hlt.1.le, hlt.2.le⟩
      rw [hΨinv_id _ hne, hθ_inv_right hB]
    · simp [ψ_inv, hB]
  have hψ_left : LeftInverse ψ_inv ψ_M := fun x => by
    by_cases hB : x ∈ B_open
    · have hΨB : Ψ (θ_inv x) ∈ B_dom := (hΨ_maps_B _).mp (hθ_inv_mem hB)
      have himg : let_patch (Ψ (θ_inv x)) ∈ B_open := ⟨_, hΨB, rfl⟩
      simp only [ψ_M, ψ_inv, hB, himg, ↓reduceIte, hθ_inv_left hΨB]
      rw [hΨ_left, hθ_inv_right hB]
    · simp [ψ_M, ψ_inv, hB]
  have hψ_right : RightInverse ψ_inv ψ_M := fun x => by
    by_cases hB : x ∈ B_open
    · have hΨB : Ψ_inv (θ_inv x) ∈ B_dom := (hΨinv_maps_B _).mp (hθ_inv_mem hB)
      have himg : let_patch (Ψ_inv (θ_inv x)) ∈ B_open := ⟨_, hΨB, rfl⟩
      simp only [ψ_M, ψ_inv, hB, himg, ↓reduceIte, hθ_inv_left hΨB]
      rw [hΨ_right, hθ_inv_right hB]
    · simp [ψ_M, ψ_inv, hB]
  have hψ_maps_K : ∀ x, x ∈ K_box ↔ ψ_M x ∈ K_box := fun x => by
    by_cases hK : x ∈ K_box
    · rcases hK with ⟨z, hz, rfl⟩
      have hB : let_patch z ∈ B_open := ⟨z, hQ_sub_B hz, rfl⟩
      have hval : ψ_M (let_patch z) = let_patch (Ψ z) := by
        simp only [ψ_M, hB, ↓reduceIte, hθ_inv_left (hQ_sub_B hz)]
      rw [hval]
      exact ⟨fun _ => ⟨Ψ z, (hΨ_maps_Q z).mp hz, rfl⟩, fun _ => ⟨z, hz, rfl⟩⟩
    · rw [hψ_id x hK]
  have hψ_cont : Continuous ψ_M := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hB : x ∈ B_open
    · have h12 : ContinuousAt (fun y => Ψ (θ_inv y)) x :=
        (hΨ_cd.continuous.continuousAt (x := θ_inv x)).comp (hθ_inv_loc x hB).1.continuousAt
      have h1 : ContinuousAt (fun y => let_patch (Ψ (θ_inv y))) x :=
        ContinuousAt.comp (g := let_patch) (f := fun y => Ψ (θ_inv y))
          (hθ_cd.continuousOn.continuousAt (hB_open.mem_nhds ((hΨ_maps_B _).mp (hθ_inv_mem hB)))) h12
      refine h1.congr ?_
      filter_upwards [hB_openM.mem_nhds hB] with y hy
      simp [ψ_M, hy]
    · have hnotK : x ∉ K_box := fun hk => hB (hK_sub_B hk)
      refine continuousAt_id.congr ?_
      filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hnotK] with y hy
      exact (hψ_id y hy).symm
  have hΨinv_cont : Continuous Ψ_inv := by
    have hclosed : IsClosedMap Ψ := by
      intro F hF
      have hFsplit : F = (F ∩ Q_box) ∪ (F \ Q_box) := (inter_union_sdiff F Q_box).symm
      have himg : Ψ '' F = Ψ '' (F ∩ Q_box) ∪ (F \ Q_box) := by
        conv_lhs => rw [hFsplit, image_union]
        congr 1
        ext w; constructor
        · rintro ⟨z, ⟨hzF, hzQ⟩, rfl⟩
          have hne : 1 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ ∨ 1 / 4 ≤ ‖(euc4ToEuc2Prod z).2‖ := by
            by_contra hlt; push Not at hlt; exact hzQ ⟨hlt.1.le, hlt.2.le⟩
          rw [hΨ_id z hne]; exact ⟨hzF, hzQ⟩
        · rintro ⟨hwF, hwQ⟩
          have hne : 1 / 4 ≤ ‖(euc4ToEuc2Prod w).1‖ ∨ 1 / 4 ≤ ‖(euc4ToEuc2Prod w).2‖ := by
            by_contra hlt; push Not at hlt; exact hwQ ⟨hlt.1.le, hlt.2.le⟩
          exact ⟨w, ⟨hwF, hwQ⟩, hΨ_id w hne⟩
      have hc1 : IsClosed (Ψ '' (F ∩ Q_box)) :=
        ((hQ_cpt.inter_left hF).image hΨ_cd.continuous).isClosed
      have hcl : closure (F \ Q_box) ⊆ F := closure_minimal sdiff_subset hF
      have heq2 : Ψ '' F = Ψ '' (F ∩ Q_box) ∪ (closure (F \ Q_box) \ Q_box) ∪ (closure (F \ Q_box) ∩ Q_box) := by
        ext w; constructor
        · intro hw
          rw [himg] at hw
          rcases hw with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr ⟨subset_closure h2, h2.2⟩)
        · rintro ((h1 | h2) | h3)
          · exact himg ▸ Or.inl h1
          · exact himg ▸ Or.inr ⟨hcl h2.1, h2.2⟩
          · have hwF : w ∈ F := hcl h3.1
            have hnot : w ∉ interior Q_box := by
              intro hint
              have hmem : (interior Q_box ∩ (F \ Q_box)).Nonempty :=
                mem_closure_iff.mp h3.1 (interior Q_box) isOpen_interior hint
              obtain ⟨u, huInt, _, huQ⟩ := hmem
              exact huQ (interior_subset huInt)
            have hbd : 1 / 4 ≤ ‖(euc4ToEuc2Prod w).1‖ ∨ 1 / 4 ≤ ‖(euc4ToEuc2Prod w).2‖ := by
              by_contra hlt; push Not at hlt
              apply hnot
              have hopen_int : IsOpen {u : Euc4 | ‖(euc4ToEuc2Prod u).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod u).2‖ < 1 / 4} :=
                (isOpen_lt (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
                  (isOpen_lt (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const)
              exact mem_interior.mpr ⟨_, (by exact fun u hu => ⟨hu.1.le, hu.2.le⟩), hopen_int, hlt⟩
            exact himg ▸ Or.inl ⟨w, ⟨hwF, h3.2⟩, hΨ_id w hbd⟩
      rw [heq2, union_assoc, sdiff_union_inter]
      exact hc1.union isClosed_closure
    rw [continuous_iff_isClosed]
    intro F hF
    have hpre : Ψ_inv ⁻¹' F = Ψ '' F := by
      ext w; constructor
      · intro hw; exact ⟨Ψ_inv w, hw, hΨ_right w⟩
      · rintro ⟨z, hz, rfl⟩; simpa [hΨ_left z] using hz
    rw [hpre]
    exact hclosed F hF
  have hψinv_cont : Continuous ψ_inv := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hB : x ∈ B_open
    · have h12 : ContinuousAt (fun y => Ψ_inv (θ_inv y)) x :=
        (hΨinv_cont.continuousAt (x := θ_inv x)).comp (hθ_inv_loc x hB).1.continuousAt
      have h1 : ContinuousAt (fun y => let_patch (Ψ_inv (θ_inv y))) x :=
        ContinuousAt.comp (g := let_patch) (f := fun y => Ψ_inv (θ_inv y))
          (hθ_cd.continuousOn.continuousAt (hB_open.mem_nhds ((hΨinv_maps_B _).mp (hθ_inv_mem hB)))) h12
      refine h1.congr ?_
      filter_upwards [hB_openM.mem_nhds hB] with y hy
      simp [ψ_inv, hy]
    · have hnotK : x ∉ K_box := fun hk => hB (hK_sub_B hk)
      refine continuousAt_id.congr ?_
      filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hnotK] with y hy
      exact (hψinv_id y hy).symm
  let ψ_homeo : M ≃ₜ M :=
    { toFun := ψ_M, invFun := ψ_inv, left_inv := hψ_left, right_inv := hψ_right,
      continuous_toFun := hψ_cont, continuous_invFun := hψinv_cont }
  -- Smoothness and bijective derivative of `ψ_M ∘ Φ₀` on `W₀`.
  let T₀ := C1.T6 k₀
  let Φ' : complexTwoSpace → M := ψ_M ∘ T₀.Φ
  have hΦ'_img : Φ' '' T₀.W = T₀.Φ '' T₀.W := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases hK : T₀.Φ z ∈ K_box
      · exact hK_in_V ((hψ_maps_K _).mp hK)
      · rw [show Φ' z = T₀.Φ z from hψ_id _ hK]; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      by_cases hK : T₀.Φ z ∈ K_box
      · have hKinv : ψ_inv (T₀.Φ z) ∈ K_box := (hψ_maps_K _).mpr (by rw [hψ_right]; exact hK)
        obtain ⟨z', hz', hz'eq⟩ := hK_in_V hKinv
        exact ⟨z', hz', by change ψ_M (T₀.Φ z') = T₀.Φ z; rw [hz'eq, hψ_right]⟩
      · exact ⟨z, hz, hψ_id _ hK⟩
  have hΦ'_loc : ∀ z ∈ T₀.W,
      ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ' z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ' z) ∘ Φ') z) := by
    intro z hz
    by_cases hK : T₀.Φ z ∈ K_box
    · have hB : T₀.Φ z ∈ B_open := hK_sub_B hK
      have hΨB : Ψ (θ_inv (T₀.Φ z)) ∈ B_dom := (hΨ_maps_B _).mp (hθ_inv_mem hB)
      have hev : Φ' =ᶠ[𝓝 z] (fun w => let_patch (Ψ (θ_inv (T₀.Φ w)))) := by
        have hcontΦ : ContinuousAt T₀.Φ z := (T₀.smooth.contMDiffAt (T₀.openW.mem_nhds hz)).continuousAt
        filter_upwards [hcontΦ.eventually (hB_openM.mem_nhds hB)] with w hw
        have hw' : T₀.Φ w ∈ B_open := hw
        simp only [Φ', Function.comp_apply, ψ_M, hw', ↓reduceIte]
      have hmdΦ : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ T₀.Φ z :=
        T₀.smooth.contMDiffAt (T₀.openW.mem_nhds hz)
      have hmdθinv : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ θ_inv (T₀.Φ z) :=
        (hθ_inv_loc _ hB).1
      have hmdΨ : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (θ_inv (T₀.Φ z)) :=
        contMDiffAt_iff_contDiffAt.mpr hΨ_cd.contDiffAt
      have hmdθ : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ let_patch (Ψ (θ_inv (T₀.Φ z))) :=
        hθ_cd.contMDiffAt (hB_open.mem_nhds hΨB)
      have h12 : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (θ_inv ∘ T₀.Φ) z :=
        hmdθinv.comp z hmdΦ
      have h123 : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Ψ ∘ θ_inv ∘ T₀.Φ) z :=
        hmdΨ.comp z h12
      have hcomp_md : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞
          (let_patch ∘ Ψ ∘ θ_inv ∘ T₀.Φ) z :=
        hmdθ.comp z h123
      refine ⟨hcomp_md.congr_of_eventuallyEq hev, ?_⟩
      let e₁ := chartAt Euc4 (T₀.Φ z)
      let e₂ := chartAt Euc4 (Φ' z)
      have hΦ'_val : Φ' z = let_patch (Ψ (θ_inv (T₀.Φ z))) := by simp [Φ', ψ_M, hB]
      have hev_chart : (e₂ ∘ Φ') =ᶠ[𝓝 z]
          ((e₂ ∘ let_patch) ∘ Ψ ∘ (θ_inv ∘ e₁.symm) ∘ (e₁ ∘ T₀.Φ)) := by
        have hcontΦ : ContinuousAt T₀.Φ z := hmdΦ.continuousAt
        filter_upwards [hev, hcontΦ.eventually (e₁.open_source.mem_nhds (mem_chart_source Euc4 _))] with w hw1 hw2
        simp only [Function.comp_apply, hw1, e₁.left_inv hw2]
      have h1 : DifferentiableAt ℝ (e₁ ∘ T₀.Φ) z :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := T₀.Φ z)).contMDiffAt
            (e₁.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z hmdΦ)).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (θ_inv ∘ e₁.symm) (e₁ (T₀.Φ z)) := by
        have hmd_inv0 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ θ_inv (e₁.symm (e₁ (T₀.Φ z))) := by
          rw [e₁.left_inv (mem_chart_source Euc4 _)]; exact hmdθinv
        have hmd_inv : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (θ_inv ∘ e₁.symm) (e₁ (T₀.Φ z)) :=
          hmd_inv0.comp (e₁ (T₀.Φ z))
            ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := T₀.Φ z)).contMDiffAt
              (e₁.open_target.mem_nhds (mem_chart_target Euc4 _)))
        exact (contMDiffAt_iff_contDiffAt.mp hmd_inv).differentiableAt (by simp)
      have h3 : DifferentiableAt ℝ Ψ ((θ_inv ∘ e₁.symm) ((e₁ ∘ T₀.Φ) z)) := by
        simp only [Function.comp_apply, e₁.left_inv (mem_chart_source Euc4 _)]
        exact hΨ_cd.differentiable (by simp) _
      have h4 : DifferentiableAt ℝ (e₂ ∘ let_patch) (Ψ ((θ_inv ∘ e₁.symm) ((e₁ ∘ T₀.Φ) z))) := by
        simp only [Function.comp_apply, e₁.left_inv (mem_chart_source Euc4 _)]
        have he₂_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (let_patch (Ψ (θ_inv (T₀.Φ z)))) := by
          rw [← hΦ'_val]
          exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ' z)).contMDiffAt
            (e₂.open_source.mem_nhds (mem_chart_source Euc4 _))
        exact (contMDiffAt_iff_contDiffAt.mp (he₂_at.comp (Ψ (θ_inv (T₀.Φ z))) hmdθ)).differentiableAt (by simp)
      have hfd12 := h2.hasFDerivAt.comp z h1.hasFDerivAt
      have hfd123 := h3.hasFDerivAt.comp z hfd12
      have hfd1234 := h4.hasFDerivAt.comp z hfd123
      rw [hev_chart.fderiv_eq]
      change Function.Bijective (fderiv ℝ ((e₂ ∘ let_patch) ∘ Ψ ∘ (θ_inv ∘ e₁.symm) ∘ (e₁ ∘ T₀.Φ)) z)
      rw [hfd1234.fderiv]
      have hb4 : Function.Bijective (fderiv ℝ (e₂ ∘ let_patch) (Ψ ((θ_inv ∘ e₁.symm) ((e₁ ∘ T₀.Φ) z)))) := by
        simp only [Function.comp_apply, e₁.left_inv (mem_chart_source Euc4 _)]
        dsimp only [e₂]; rw [hΦ'_val]; exact hθ_fd _ hΨB
      have hb3 : Function.Bijective (fderiv ℝ Ψ ((θ_inv ∘ e₁.symm) ((e₁ ∘ T₀.Φ) z))) := hΨ_fd _
      have hb2 : Function.Bijective (fderiv ℝ (θ_inv ∘ e₁.symm) ((e₁ ∘ T₀.Φ) z)) := (hθ_inv_loc _ hB).2
      have hb1 : Function.Bijective (fderiv ℝ (e₁ ∘ T₀.Φ) z) := T₀.regular z hz
      exact hb4.comp (hb3.comp (hb2.comp hb1))
    · have hcontΦ : ContinuousAt T₀.Φ z := (T₀.smooth.contMDiffAt (T₀.openW.mem_nhds hz)).continuousAt
      have hev : Φ' =ᶠ[𝓝 z] T₀.Φ := by
        filter_upwards [hcontΦ.eventually (hK_cpt.isClosed.isOpen_compl.mem_nhds hK)] with w hw
        exact hψ_id _ hw
      refine ⟨(T₀.smooth.contMDiffAt (T₀.openW.mem_nhds hz)).congr_of_eventuallyEq hev, ?_⟩
      have hval : Φ' z = T₀.Φ z := hψ_id _ hK
      have hev_c : (chartAt Euc4 (Φ' z) ∘ Φ') =ᶠ[𝓝 z] (chartAt Euc4 (T₀.Φ z) ∘ T₀.Φ) :=
        hev.mono fun w hw => by rw [hval, Function.comp_apply, Function.comp_apply, hw]
      rw [hev_c.fderiv_eq]
      exact T₀.regular z hz
  -- Build the modified `T6'` at index `k₀`.
  let eImg : (Φ' '' T₀.W) ≃ₜ (T₀.Φ '' T₀.W) :=
    { toFun := fun x => ⟨ψ_inv x.1, by
        rcases x.2 with ⟨z, hz, hzEq⟩
        have : ψ_inv x.1 = T₀.Φ z := by rw [← hzEq]; exact hψ_left _
        exact this ▸ ⟨z, hz, rfl⟩⟩
      invFun := fun y => ⟨ψ_M y.1, hΦ'_img.symm ▸ (by
        by_cases hK : y.1 ∈ K_box
        · exact hK_in_V ((hψ_maps_K _).mp hK)
        · rw [hψ_id _ hK]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (hψ_right x.1)
      right_inv := fun y => Subtype.ext (hψ_left y.1)
      continuous_toFun := continuous_induced_rng.mpr (hψinv_cont.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr (hψ_cont.comp continuous_subtype_val) }
  let T₆' : P1BDirectRerootedSixLevel D H5.U k₀ :=
    { tower := T₀.tower, admissible := T₀.admissible, levels := T₀.levels,
      uncapped_nonempty := T₀.uncapped_nonempty, W := T₀.W, Φ := Φ',
      chart := eImg.trans T₀.chart,
      openW := T₀.openW, openV := hΦ'_img.symm ▸ T₀.openV,
      chart_eq := fun z => by
        change ψ_M (T₀.Φ z.1) = ψ_M (T₀.chart.symm z).1
        rw [← T₀.chart_eq z],
      smooth := fun z hz => (hΦ'_loc z hz).1.contMDiffWithinAt,
      regular := fun z hz => (hΦ'_loc z hz).2,
      injective := fun z₁ hz₁ z₂ hz₂ heq => T₀.injective hz₁ hz₂ (hψ_left.injective heq),
      L := T₀.L, compactL := T₀.compactL, base_sub := T₀.base_sub,
      image_sub := hΦ'_img.symm ▸ T₀.image_sub,
      innerBoundary := T₀.innerBoundary, collar := T₀.collar,
      collar_sub_stage1 := T₀.collar_sub_stage1,
      R := T₀.R, R_pos := T₀.R_pos, t₀ := T₀.t₀, t₀_lt := T₀.t₀_lt,
      product_eq := fun p hlo hhi => by
        obtain ⟨hL, heq⟩ := T₀.product_eq p hlo hhi
        refine ⟨hL, ?_⟩
        have hnotK : T₀.Φ (T₀.tower.attachingBoundary.chart
            ((2 : ℝ) • oaiEuc2Iso p.1.1.1, T₀.R • oaiEuc2Iso p.1.2.1)) ∉ K_box :=
          fun hk => disjoint_left.mp hK_disj_L hk (mem_image_of_mem _ hL)
        exact (hψ_id _ hnotK).trans heq,
      old_inner_far := T₀.old_inner_far,
      base_clear := by
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ hc
        have hnotK : ψ_M (T₀.Φ z) ∉ K_box := fun hk =>
          disjoint_left.mp (C1.T6_dual_collar_clear k₀) (hK_sub_dual hk)
            (image_subset_range _ _ hc)
        have hnotK0 : T₀.Φ z ∉ K_box := fun hk => hnotK ((hψ_maps_K _).mp hk)
        rw [show Φ' z = T₀.Φ z from hψ_id _ hnotK0] at hc
        exact disjoint_left.mp T₀.base_clear (mem_image_of_mem _ hz) hc,
      D_o := T₀.D_o, U_mod := T₀.U_mod, D_diffeo := T₀.D_diffeo, D_germ := T₀.D_germ,
      model_open := T₀.model_open, model_disk := T₀.model_disk,
      model_avoid := T₀.model_avoid, model_pair := T₀.model_pair }
  -- Helper: `ψ_M = id` on all higher stages `(h₁ i).support` of `T₀`.
  have hK_disj_higher : ∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      T₀.tower = Tower.attach r₁ h₁ → ∀ i : r₁.Outlet, Disjoint K_box (T₀.Φ '' (h₁ i).support) :=
    fun r₁ h₁ hEq i => (C1.T6_dual_higher_clear k₀ r₁ h₁ hEq i).mono_left hK_sub_dual
  have hΦ'_eq_higher : ∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      T₀.tower = Tower.attach r₁ h₁ → ∀ i : r₁.Outlet,
      ∀ z ∈ (h₁ i).support, Φ' z = T₀.Φ z := fun r₁ h₁ hEq i z hz =>
    hψ_id _ (fun hk => disjoint_left.mp (hK_disj_higher r₁ h₁ hEq i) hk (mem_image_of_mem _ hz))
  -- Build updated `cap7'` at `k₀` (identical disks, updated `Φ'` collar germ!).
  have hcap7_k₀_germ : ∀ t : T₆'.tower.Terminal,
      T₆'.Φ ∘ (T₆'.tower.terminalBoundary t).chart =ᶠ[𝓝ˢ attachingCircle]
        (C1.cap7 k₀ t).disc.disc.extMap ∘ complexTwoToEuc4CLE_A8 := fun t => by
    obtain ⟨r₁, h₁, hEq, _⟩ := Tower.exists_attachment_of_depth_cons T₀.levels
    have hterm_helper : ∀ {T : Tower} {r : TowerStage .uncapped} {h : r.Outlet → Tower}
        (he : T = Tower.attach r h) (t' : T.Terminal),
        (T.terminalBoundary t').support ⊆ (h (he ▸ t').1).support := by
      rintro _ r h rfl t'; exact (h t'.1).outlet_subset t'.2
    have hterm_sub : (T₀.tower.terminalBoundary t).support ⊆ (h₁ (hEq ▸ t).1).support :=
      hterm_helper hEq t
    have hterm_disj : Disjoint K_box (T₀.Φ '' (T₀.tower.terminalBoundary t).support) :=
      (hK_disj_higher r₁ h₁ hEq (hEq ▸ t).1).mono_right (image_mono hterm_sub)
    have hU_open : IsOpen (T₀.W ∩ T₀.Φ ⁻¹' K_boxᶜ) :=
      T₀.smooth.continuousOn.isOpen_inter_preimage T₀.openW hK_cpt.isClosed.isOpen_compl
    have hatt_sub : MapsTo (T₀.tower.terminalBoundary t).chart attachingCircle (T₀.W ∩ T₀.Φ ⁻¹' K_boxᶜ) := by
      intro p hp
      have hmem_s : (T₀.tower.terminalBoundary t).chart p ∈ (T₀.tower.terminalBoundary t).support :=
        mem_image_of_mem _ hp
      refine ⟨T₀.base_sub (Or.inl (T₀.tower.outlet_subset t hmem_s)), fun hk =>
        disjoint_left.mp hterm_disj hk (mem_image_of_mem _ hmem_s)⟩
    have hev_eq : (Φ' ∘ (T₀.tower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
        (T₀.Φ ∘ (T₀.tower.terminalBoundary t).chart) := by
      change {q | (Φ' ∘ (T₀.tower.terminalBoundary t).chart) q =
          (T₀.Φ ∘ (T₀.tower.terminalBoundary t).chart) q} ∈ 𝓝ˢ attachingCircle
      rw [mem_nhdsSet_iff_forall]
      intro p hp
      have hcont_p : ContinuousAt (T₀.tower.terminalBoundary t).chart p :=
        ((T₀.tower.terminalBoundary t).diffeoOn.localDiffeoAt p hp).smoothAt.continuousAt
      filter_upwards [hcont_p.eventually (hU_open.mem_nhds (hatt_sub hp))] with q hq
      exact hψ_id _ hq.2
    exact hev_eq.trans (C1.cap7 k₀ t).collar
  have hcap7_k₀_ex : ∃ F : ∀ t : T₆'.tower.Terminal,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T₆'.tower.terminalBoundary t) T₆'.Φ (T₆'.D_o t) (T₆'.U_mod t),
      ∀ t, (F t).disc.disc.framing = (C1.cap7 k₀ t).disc.disc.framing :=
    ⟨fun t =>
      { b := (C1.cap7 k₀ t).b, disc := (C1.cap7 k₀ t).disc,
        dp_open := (C1.cap7 k₀ t).dp_open, transverse := (C1.cap7 k₀ t).transverse,
        no_triple := (C1.cap7 k₀ t).no_triple, balanced := (C1.cap7 k₀ t).balanced,
        collar := hcap7_k₀_germ t, D_diffeo := (C1.cap7 k₀ t).D_diffeo,
        D_germ := (C1.cap7 k₀ t).D_germ, model_open := (C1.cap7 k₀ t).model_open,
        model_disk := (C1.cap7 k₀ t).model_disk }, fun _ => rfl⟩
  obtain ⟨hcap7_k₀, hcap7_k₀_framing⟩ := hcap7_k₀_ex
  -- Assemble the full `C1' : P1BDirectOneStoreyCappedTowerV2 D H5`.
  let T6_new : ∀ k, P1BDirectRerootedSixLevel D H5.U k := fun k =>
    if h : k = k₀ then h ▸ T₆' else C1.T6 k
  have hT6_k₀ : T6_new k₀ = T₆' := by simp [T6_new]
  have hT6_ne : ∀ {k}, k ≠ k₀ → T6_new k = C1.T6 k := fun h => by simp [T6_new, h]
  have hbase_sub : T₆'.baseCarrier ⊆ T₀.baseCarrier ∪ K_box := by
    rintro x (⟨z, hz, rfl⟩ | hc)
    · by_cases hK : T₀.Φ z ∈ K_box
      · exact Or.inr ((hψ_maps_K _).mp hK)
      · change ψ_M (T₀.Φ z) ∈ T₀.baseCarrier ∪ K_box
        rw [hψ_id _ hK]
        exact Or.inl (Or.inl ⟨z, hz, rfl⟩)
    · exact Or.inl (Or.inr hc)
  have hcap7_pack : ∀ k : OG.κ,
      ∃ F : ∀ t : (T6_new k).tower.Terminal,
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((T6_new k).tower.terminalBoundary t) (T6_new k).Φ ((T6_new k).D_o t) ((T6_new k).U_mod t),
        ∀ t, ∃ t₀ : (C1.T6 k).tower.Terminal,
          (F t).disc.disc.framing = (C1.cap7 k t₀).disc.disc.framing := fun k => by
    have htransport : ∀ {X Y : P1BDirectRerootedSixLevel D H5.U k} (he : X = Y)
        (F : ∀ s : Y.tower.Terminal, SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          (Y.tower.terminalBoundary s) Y.Φ (Y.D_o s) (Y.U_mod s))
        (s : X.tower.Terminal),
        ∃ s' : Y.tower.Terminal, ((he.symm ▸ F) s).disc.disc.framing = (F s').disc.disc.framing := by
      rintro X _ rfl F s; exact ⟨s, rfl⟩
    by_cases h : k = k₀
    · subst h
      refine ⟨hT6_k₀.symm ▸ hcap7_k₀, fun t => ?_⟩
      obtain ⟨s, hs⟩ := htransport hT6_k₀ hcap7_k₀ t
      exact ⟨s, hs.trans (hcap7_k₀_framing s)⟩
    · refine ⟨(hT6_ne h).symm ▸ C1.cap7 k, fun t => htransport (hT6_ne h) (C1.cap7 k) t⟩
  choose cap7_new hcap7_disc_eq using hcap7_pack
  let C1' : P1BDirectOneStoreyCappedTowerV2 D H5 :=
    { T6 := T6_new
      T6_dual_foreign_clear := fun k l hne => by
        by_cases hl : l = k₀
        · subst hl
          rw [hT6_k₀]
          refine (Disjoint.union_right (C1.T6_dual_foreign_clear k l hne) ?_).mono_right hbase_sub
          exact (H5.dual_foreign_clear k l hne).mono_right
            (hK_sub_stage1.trans fun x hx => Or.inl (Or.inl (Or.inl (by rw [H5.stage1_eq l]; exact hx))))
        · rw [hT6_ne hl]; exact C1.T6_dual_foreign_clear k l hne
      T6_dual_collar_clear := fun k => by
        by_cases hk : k = k₀
        · subst hk; rw [hT6_k₀]; exact C1.T6_dual_collar_clear k
        · rw [hT6_ne hk]; exact C1.T6_dual_collar_clear k
      T6_dual_outside_patch_clear := fun k => by
        by_cases hk : k = k₀
        · subst hk; rw [hT6_k₀]
          have hsub : T₆'.Φ '' (T₆'.tower.support ∪ T₆'.L) ⊆
              T₀.Φ '' (T₀.tower.support ∪ T₀.L) ∪ K_box := by
            rintro _ ⟨z, hz, rfl⟩
            by_cases hK : T₀.Φ z ∈ K_box
            · exact Or.inr ((hψ_maps_K _).mp hK)
            · change ψ_M (T₀.Φ z) ∈ _
              rw [hψ_id _ hK]; exact Or.inl ⟨z, hz, rfl⟩
          exact (Disjoint.union_right (C1.T6_dual_outside_patch_clear k)
            ((D.Q.dual_outside_patch_clear k).mono_right hK_sub_body)).mono_right hsub
        · rw [hT6_ne hk]; exact C1.T6_dual_outside_patch_clear k
      T6_dual_higher_clear := fun k r₁ h₁ hEq i => by
        by_cases hk : k = k₀
        · subst hk
          simp only [hT6_k₀] at hEq ⊢
          have himg : T₆'.Φ '' (h₁ i).support = T₀.Φ '' (h₁ i).support :=
            image_congr (hΦ'_eq_higher r₁ h₁ hEq i)
          rw [himg]
          exact C1.T6_dual_higher_clear k r₁ h₁ hEq i
        · simp only [hT6_ne hk] at hEq ⊢
          exact C1.T6_dual_higher_clear k r₁ h₁ hEq i
      cap7 := cap7_new
      cap7_open_disj_base := fun k t l => by
        obtain ⟨t₀, hfr⟩ := hcap7_disc_eq k t
        rw [hfr]
        by_cases hl : l = k₀
        · subst hl; rw [hT6_k₀]
          exact (Disjoint.union_right (C1.cap7_open_disj_base k t₀ l)
            ((hK_disj_cap7 k t₀).symm.mono_left (image_subset_range _ _))).mono_right hbase_sub
        · rw [hT6_ne hl]; exact C1.cap7_open_disj_base k t₀ l
      cap7_foreign_base := fun k t l hne => by
        obtain ⟨t₀, hfr⟩ := hcap7_disc_eq k t
        rw [hfr]
        by_cases hl : l = k₀
        · subst hl; rw [hT6_k₀]
          exact (Disjoint.union_right (C1.cap7_foreign_base k t₀ l hne)
            (hK_disj_cap7 k t₀).symm).mono_right hbase_sub
        · rw [hT6_ne hl]; exact C1.cap7_foreign_base k t₀ l hne
      cap7_disj_obs := fun k t => by
        obtain ⟨t₀, hfr⟩ := hcap7_disc_eq k t
        rw [hfr]; exact C1.cap7_disj_obs k t₀
      cap7_small := fun k t => by
        obtain ⟨t₀, hfr⟩ := hcap7_disc_eq k t
        rw [hfr]; exact C1.cap7_small k t₀ }
  -- Verify the 2-disk collision on `C1'.T6 k₀`!
  have hcoll : ∀ u : Euc2, (hu : ‖u‖ ≤ a) →
      (D.Q.dual k₀).core (D.Q.patch k₀ ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩) ∈
        (C1'.T6 k₀).Φ '' (C1'.T6 k₀).tower.support := by
    intro u hu
    have hcore_u : let_patch (euc2ProdToEuc4 (u, 0)) ∈ T₀.Φ '' T₀.tower.support :=
      hK_core u (by linarith)
    obtain ⟨z, hz, hzEq⟩ := hcore_u
    have hzB : euc2ProdToEuc4 (u, 0) ∈ B_dom := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1‖ < 1 / 2 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2‖ < 1 / 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨by linarith, by rw [norm_zero]; norm_num⟩
    have hmemB' : let_patch (euc2ProdToEuc4 (u, 0)) ∈ B_open := ⟨euc2ProdToEuc4 (u, 0), hzB, rfl⟩
    have hhit : ψ_M (T₀.Φ z) =
        (D.Q.dual k₀).core (D.Q.patch k₀ ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩) := by
      simp only [ψ_M, hzEq, hmemB', ↓reduceIte, hθ_inv_left hzB, hΨ_disk u hu]
      have hpp := D.Q.product_patch k₀
        ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ⟨0, mem_closedBall_self zero_le_one⟩
      change let_patch (euc2ProdToEuc4 (0, u)) = (D.Q.dual k₀).framing (_, _)
      rw [hpp]
      simp only [let_patch, v2DualPatchMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, add_zero]
    change _ ∈ (T6_new k₀).Φ '' (T6_new k₀).tower.support
    rw [hT6_k₀]
    exact ⟨z, hz, hhit⟩
  refine ⟨C1', a, ha_pos, ha_le32, hcoll, ?_⟩
  -- Uncountably / infinitely many distinct intersection points along the closed ball `closedBall 0 a`!
  let γ : ℝ → M := fun t =>
    let u : Euc2 := WithLp.toLp 2 ![t, 0]
    if h : ‖u‖ ≤ a then
      (D.Q.dual k₀).core (D.Q.patch k₀ ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩)
    else (D.Q.dual k₀).core (D.Q.hitSphere k₀)
  have hγ_maps : MapsTo γ (Icc 0 a)
      ((C1'.T6 k₀).Φ '' (C1'.T6 k₀).tower.support ∩ range (D.Q.dual k₀).core) := by
    intro t ht
    let u : Euc2 := WithLp.toLp 2 ![t, 0]
    have hu : ‖u‖ ≤ a := by
      have hsq : ‖u‖ ^ 2 = t ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [u, Fin.sum_univ_two]
      nlinarith [norm_nonneg u, ht.1, ht.2]
    have hγt : γ t = (D.Q.dual k₀).core (D.Q.patch k₀ ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩) := by
      dsimp only [γ]
      rw [dite_eq_left_of_eq_true (eq_true hu)]
    rw [hγt]
    exact ⟨hcoll u hu, mem_range_self _⟩
  have hγ_inj : InjOn γ (Icc 0 a) := by
    intro t₁ ht₁ t₂ ht₂ heq
    let u₁ : Euc2 := WithLp.toLp 2 ![t₁, 0]
    let u₂ : Euc2 := WithLp.toLp 2 ![t₂, 0]
    have hu₁ : ‖u₁‖ ≤ a := by
      have hsq : ‖u₁‖ ^ 2 = t₁ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [u₁, Fin.sum_univ_two]
      nlinarith [norm_nonneg u₁, ht₁.1, ht₁.2]
    have hu₂ : ‖u₂‖ ≤ a := by
      have hsq : ‖u₂‖ ^ 2 = t₂ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [u₂, Fin.sum_univ_two]
      nlinarith [norm_nonneg u₂, ht₂.1, ht₂.2]
    dsimp only [γ] at heq
    rw [dite_eq_left_of_eq_true (eq_true hu₁), dite_eq_left_of_eq_true (eq_true hu₂)] at heq
    have hpp₁ := D.Q.product_patch k₀
      ⟨u₁, mem_closedBall_zero_iff.mpr (by linarith)⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    have hpp₂ := D.Q.product_patch k₀
      ⟨u₂, mem_closedBall_zero_iff.mpr (by linarith)⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    have hbase : let_patch (euc2ProdToEuc4 (0, u₁)) = let_patch (euc2ProdToEuc4 (0, u₂)) := by
      have hL : let_patch (euc2ProdToEuc4 (0, u₁)) =
          (D.Q.dual k₀).core (D.Q.patch k₀ ⟨u₁, mem_closedBall_zero_iff.mpr (by linarith)⟩) := by
        change let_patch (euc2ProdToEuc4 (0, u₁)) = (D.Q.dual k₀).framing (_, _)
        rw [hpp₁]; simp only [let_patch, v2DualPatchMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, add_zero]
      have hR : let_patch (euc2ProdToEuc4 (0, u₂)) =
          (D.Q.dual k₀).core (D.Q.patch k₀ ⟨u₂, mem_closedBall_zero_iff.mpr (by linarith)⟩) := by
        change let_patch (euc2ProdToEuc4 (0, u₂)) = (D.Q.dual k₀).framing (_, _)
        rw [hpp₂]; simp only [let_patch, v2DualPatchMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, add_zero]
      exact hL.trans (heq.trans hR.symm)
    have hz1 : euc2ProdToEuc4 (0, u₁) ∈ B_dom := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (0, u₁))).1‖ < 1 / 2 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (0, u₁))).2‖ < 1 / 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨by rw [norm_zero]; norm_num, by linarith⟩
    have hz2 : euc2ProdToEuc4 (0, u₂) ∈ B_dom := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (0, u₂))).1‖ < 1 / 2 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (0, u₂))).2‖ < 1 / 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨by rw [norm_zero]; norm_num, by linarith⟩
    have hu_eq : u₁ = u₂ := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).2) (hθ_inj hz1 hz2 hbase)
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have := congrArg (fun v : Euc2 => v 0) hu_eq
    simpa [u₁, u₂] using this
  exact ((Set.Icc_infinite ha_pos).image hγ_inj).mono (image_subset_iff.mpr hγ_maps)

end Attack2DualObstruction

/-! ## Section 2 — `AllUncappedNonempty` Positive-Genus Guard Audit -/

section Attack2PositiveGenus

/-- Every `.uncapped` root of an `AllUncappedNonempty` tower has BOTH a `.first` (`+`) and a
`.second` (`-`) outlet on the same handle (sufficient for BKKPR Remark 12.9 / Lemma 18.4 splitting!). -/
theorem v2_attack2_allUncappedNonempty_both_factors
    {r : TowerStage .uncapped} {h : r.Outlet → Tower}
    (hT : AllUncappedNonempty (Tower.attach r h)) :
    ∃ p : r.surface.sites.sites,
      let o₁ : r.Outlet := ⟨(p, .first), Or.inl rfl⟩
      let o₂ : r.Outlet := ⟨(p, .second), Or.inl rfl⟩
      o₁ ≠ o₂ ∧ AllUncappedNonempty (h o₁) ∧ AllUncappedNonempty (h o₂) := by
  obtain ⟨p, hp⟩ := hT.1
  refine ⟨⟨p, hp⟩, ?_, hT.2 _, hT.2 _⟩
  intro heq
  have hfac := congrArg (fun i : r.Outlet => i.1.2) heq
  cases hfac

/-- `AllUncappedNonempty` permits a genus-0 `.partiallyCapped` Stage 6 with `IsEmpty Terminal`
(legitimately modeling embedded Stage-5 grope caps with 0 double points!), so Step-3 builders
must still handle empty `Terminal` branches cleanly. -/
theorem v2_attack2_exists_partiallyCapped_empty_terminal :
    ∃ T : Tower,
      T.Admissible ∧ T.HasLevels [.partiallyCapped] ∧
      AllUncappedNonempty T ∧ IsEmpty T.Terminal := by
  obtain ⟨surf, hEmpty, _⟩ := empty_framedSurface (DiffeoOn.id _)
  have hno : ∀ p ∈ surf.sites.sites, False := by simp [hEmpty]
  let st6 : TowerStage .partiallyCapped :=
    ⟨surf, fun i => (hno _ i.1.2).elim, fun _ => surf, fun _ _ _ => hEmpty,
      fun _ p => (hno _ p.2).elim, by simp [hEmpty], by simp [hEmpty]⟩
  have hO6 : IsEmpty st6.Outlet := ⟨fun i => hno _ i.1.1.2⟩
  let kid : st6.Outlet → Tower := fun i => hO6.elim i
  let T : Tower := Tower.attach st6 kid
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · exact Tower.Admissible.make (fun i => hO6.elim i) (fun i => hO6.elim i)
      (fun i => hO6.elim i) (fun i => hO6.elim i)
  · exact Tower.depth_attach.mpr ⟨rfl, fun i => hO6.elim i⟩
  · exact fun i => hO6.elim i
  · exact ⟨fun t => hO6.elim t.1⟩

end Attack2PositiveGenus

/-! ## Section 3 — Exact Scale Budgets for V2 Step 1 (`2 → 7 → 5`) & Step 3 (Route B) -/

section Attack1And4Budgets

private lemma v2_ghr_lipschitz (δ_out : ControlRadius) (x y : HalfLine) :
    |gropeHeightRaisingRadius δ_out x - gropeHeightRaisingRadius δ_out y| ≤
      (1 / (64 * (20 : ℝ) ^ 8)) * dist x y := by
  have h1 := (attack4_gropeHeightRaisingRadius_exact_collapse δ_out x).1
  have h2 := (attack4_gropeHeightRaisingRadius_exact_collapse δ_out y).1
  rw [h1, h2, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (20 : ℝ) ^ 8)]
  have hlip := chainControlRadius_lipschitz δ_out (N := 16) (by omega) x y
  have hdiv : |chainControlRadius δ_out 16 (by omega) x - chainControlRadius δ_out 16 (by omega) y| /
      (20 : ℝ) ^ 8 ≤ ((1 / (4 * (16 : ℝ))) * dist x y) / (20 : ℝ) ^ 8 :=
    div_le_div_of_nonneg_right hlip (by positivity)
  linarith [show ((1 / (4 * (16 : ℝ))) * dist x y) / (20 : ℝ) ^ 8 =
      (1 / (64 * (20 : ℝ) ^ 8)) * dist x y by ring]

private lemma v2_ghr_geom_step_bound (δ_out : ControlRadius) (k : ℕ) (p : Fin (k + 1) → HalfLine)
    (hstep : ∀ i : Fin k, dist (p i.castSucc) (p i.succ) < gropeHeightRaisingRadius δ_out (p i.castSucc)) :
    dist (p 0) (p ⟨k, Nat.lt_succ_self k⟩) ≤
      (64 * (20 : ℝ) ^ 8) * ((1 + 1 / (64 * (20 : ℝ) ^ 8)) ^ k - 1) *
        gropeHeightRaisingRadius δ_out (p 0) := by
  set B : ℝ := 64 * (20 : ℝ) ^ 8
  have hB : 0 < B := by positivity
  induction k with
  | zero => simp [dist_self]
  | succ m ih =>
    let p' : Fin (m + 1) → HalfLine := fun i => p i.castSucc
    have hprev : dist (p 0) (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) ≤
        B * ((1 + 1 / B) ^ m - 1) * gropeHeightRaisingRadius δ_out (p 0) :=
      ih p' (fun i => hstep i.castSucc)
    have hlip := v2_ghr_lipschitz δ_out (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) (p 0)
    rw [dist_comm] at hlip
    have hδm : gropeHeightRaisingRadius δ_out (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) ≤
        gropeHeightRaisingRadius δ_out (p 0) +
          (1 / B) * dist (p 0) (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) := by
      linarith [(abs_le.mp hlip).2]
    have hlast : dist (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩)
        (p ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) <
        gropeHeightRaisingRadius δ_out (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) :=
      hstep ⟨m, Nat.lt_succ_self m⟩
    have htri := dist_triangle (p 0) (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩)
      (p ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
    have hcalc : (1 + 1 / B) * (B * ((1 + 1 / B) ^ m - 1)) + 1 =
        B * ((1 + 1 / B) ^ (m + 1) - 1) := by
      rw [pow_succ]; field_simp [hB.ne']; ring
    have hstep1 : dist (p 0) (p ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) ≤
        (1 + 1 / B) * dist (p 0) (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) +
          gropeHeightRaisingRadius δ_out (p 0) := by
      nlinarith [htri, hlast, hδm]
    have hpos_f : 0 < gropeHeightRaisingRadius δ_out (p 0) :=
      (gropeHeightRaisingRadius δ_out).pos (p 0)
    have h1B : 0 ≤ 1 + 1 / B := by positivity
    nlinarith [hstep1, hprev, hcalc, hpos_f, h1B]

/-- **Attack 1 V2 Step-1 Height-5 Budget**: For ANY (possibly non-constant!) `δ_out : ControlRadius`,
ANY `k ≤ 10^8`-hop `< gropeHeightRaisingRadius δ_out`-chain (easily covering all 5 Lemma 17.5
iterations `2 → 7`: `21^5 = 4,084,101` and even `27^5 = 14,348,907 < 10^8`!) stays strictly inside
`chainControlRadius δ_out 16` (`HasControlDiameter r (chainControlRadius δ_out 16)`), leaving all
`16` hops of `chainControlRadius δ_out 16` intact for 2-color Even/Odd separation `7 → 6 → 5`! -/
theorem v2_attack1_step1_height5_budget {M : Type*} {r : M → HalfLine} {δ_out : ControlRadius}
    {k : ℕ} (hk : k ≤ 10 ^ 8) {S : Set M}
    (hchain : ∀ x ∈ S, ∀ y ∈ S, ∃ p : Fin (k + 1) → M,
      p 0 = x ∧ p ⟨k, Nat.lt_succ_self k⟩ = y ∧
      ∀ i : Fin k, dist (r (p i.castSucc)) (r (p i.succ)) <
        gropeHeightRaisingRadius δ_out (r (p i.castSucc))) :
    HasControlDiameter r (chainControlRadius δ_out 16 (by omega)) S := by
  intro x hx y hy
  obtain ⟨p, hp0, hpN, hstep⟩ := hchain x hx y hy
  have hle := v2_ghr_geom_step_bound δ_out k (fun i => r (p i)) hstep
  rw [hp0, hpN] at hle
  set B : ℝ := 64 * (20 : ℝ) ^ 8
  have hB : 0 < B := by positivity
  -- Bound `(1 + 1/B)^k ≤ exp(k/B) ≤ 1 + 2k/B` for `k/B ≤ 1/2`!
  have hexp : (1 + 1 / B) ^ k ≤ Real.exp ((k : ℝ) / B) := by
    have h1 : 1 + 1 / B ≤ Real.exp (1 / B) := by linarith [Real.add_one_le_exp (1 / B)]
    calc (1 + 1 / B) ^ k ≤ (Real.exp (1 / B)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp ((k : ℝ) * (1 / B)) := (Real.exp_nat_mul (1 / B) k).symm
      _ = Real.exp ((k : ℝ) / B) := by rw [mul_one_div]
  have hkB : (k : ℝ) / B ≤ 1 / 10000 := by
    have hk' : (k : ℝ) ≤ (10 : ℝ) ^ 8 := by exact_mod_cast hk
    rw [div_le_div_iff₀ hB (by norm_num)]
    dsimp only [B]
    nlinarith
  have hlin : Real.exp ((k : ℝ) / B) ≤ 1 + 2 * ((k : ℝ) / B) := by
    have hq := Real.exp_bound (x := (k : ℝ) / B) (n := 2)
      (by rw [abs_of_nonneg (by positivity)]; linarith) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 2, ((k : ℝ) / B) ^ m / (m.factorial : ℝ) = 1 + (k : ℝ) / B := by
      simp [Finset.sum_range_succ]
    rw [hsum] at hq
    have hrem : |((k : ℝ) / B)| ^ 2 * ((2 + 1 : ℕ) / ((2 : ℕ).factorial * (2 : ℕ))) ≤ (k : ℝ) / B := by
      rw [abs_of_nonneg (by positivity)]
      norm_num
      nlinarith [div_nonneg (Nat.cast_nonneg k) hB.le]
    linarith [(abs_le.mp hq).2]
  have hmult : B * ((1 + 1 / B) ^ k - 1) ≤ 2 * (10 : ℝ) ^ 8 := by
    have hk' : (k : ℝ) ≤ (10 : ℝ) ^ 8 := by exact_mod_cast hk
    have h1 : (1 + 1 / B) ^ k - 1 ≤ 2 * ((k : ℝ) / B) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hB.le
    rw [show B * (2 * ((k : ℝ) / B)) = 2 * (k : ℝ) by field_simp [hB.ne']] at h2
    linarith
  have hcol := (attack4_gropeHeightRaisingRadius_exact_collapse δ_out (r x)).1
  have hpos := (gropeHeightRaisingRadius δ_out).pos (r x)
  have hlt : 2 * (10 : ℝ) ^ 8 < (20 : ℝ) ^ 8 := by norm_num
  have hmain : B * ((1 + 1 / B) ^ k - 1) * gropeHeightRaisingRadius δ_out (r x) <
      (20 : ℝ) ^ 8 * gropeHeightRaisingRadius δ_out (r x) :=
    mul_lt_mul_of_pos_right (hmult.trans_lt hlt) hpos
  have heq_c : (20 : ℝ) ^ 8 * gropeHeightRaisingRadius δ_out (r x) =
      chainControlRadius δ_out 16 (by omega) (r x) := by
    rw [hcol]; field_simp
  linarith

/-- **Attack 4 Route-B Naive 4-Stage Contraction Overflow**:
If a Step-3 builder contracts height-4 `E^c_±` naively across 4 external stages (`R_1 = 9 → diam = 148` hops),
`148 * p1bEps1` strictly EXCEEDS `p1bEpsInt` on constant `ε = attack3ConstOne` (`148 / 20736 > 1 / 144`)! -/
theorem v2_attack4_naive_routeB_overflows_144 (x : HalfLine) :
    p1bEpsInt attack3ConstOne x < 148 * p1bEps1 attack3ConstOne x := by
  obtain ⟨h1, h2⟩ := attack3_const_ratio_144 x
  rw [h1, h2]; norm_num

/-- **Attack 4 Route-B Corrected Pre-Contracted Budget**:
Pre-contracting `E^1_±` (`4 → 1`) internally inside `H5.U k` BEFORE tubing into `cap7` reduces
external contraction to 1 stage (`R_1 = 3 → R_{F7^-} = 26 → diam ≤ 55` hops), which fits strictly
inside `HasControlDiameter r (p1bEpsInt ε)` for arbitrary non-constant `ε`! -/
theorem v2_attack4_precontracted_routeB_in_budget {M : Type*} {r : M → HalfLine} {ε : ControlRadius}
    {k : ℕ} (hk : k ≤ 55) {S : Set M}
    (hchain : ∀ x ∈ S, ∀ y ∈ S, ∃ p : Fin (k + 1) → M,
      p 0 = x ∧ p ⟨k, Nat.lt_succ_self k⟩ = y ∧
      ∀ i : Fin k, dist (r (p i.castSucc)) (r (p i.succ)) < p1bEps1 ε (r (p i.castSucc))) :
    HasControlDiameter r (p1bEpsInt ε) S :=
  attack3_p1bEps1_chain_budget (hk.trans (by omega)) hchain

end Attack1And4Budgets

/-! ## Section 4 — V2 Structural Invariants (`H5.cap_dp_open`, `T6.baseCarrier_pw`, `cap7_lf`) -/

section V2StructuralInvariants

/-- **Attack 1 Check**: Every leaf cap of `H5 : P1BDirectHeight5GropeFamily D` automatically
satisfies `dp_open`. -/
theorem v2_attack1_h5_cap_dp_open
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} (H5 : P1BDirectHeight5GropeFamily D)
    (k : OG.κ) (i : GropeLeafCapIndex (H5.G5 k))
    (u v : ClosedD2) (hne : u ≠ v)
    (hEq : (gropeLeafCap (H5.G5 k) i).disc.core u = (gropeLeafCap (H5.G5 k) i).disc.core v) :
    (u : Euc2) ∈ OpenD2 ∧ (v : Euc2) ∈ OpenD2 := by
  let C := gropeLeafCap (H5.G5 k) i
  have hmem_bdy : ∀ w : ClosedD2, (w : Euc2) ∉ OpenD2 →
      C.disc.core w ∈ range (gropeLeafBoundary (H5.G5 k) i).map := by
    intro w hw
    have hn : ‖(w : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp w.2) (le_of_not_gt fun h => hw (mem_ball_zero_iff.mpr h))
    let q : attachingRegion := ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn⟩
    exact ⟨q, (C.disc.agrees_boundary q).symm⟩
  have hu : (u : Euc2) ∈ OpenD2 := by
    by_contra hu'
    by_cases hv' : (v : Euc2) ∈ OpenD2
    · exact disjoint_left.mp C.open_disj_bdy
        ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hv', rfl⟩ (hEq ▸ hmem_bdy u hu')
    · have hnu : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun h => hu' (mem_ball_zero_iff.mpr h))
      have hnv : ‖(v : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp v.2) (le_of_not_gt fun h => hv' (mem_ball_zero_iff.mpr h))
      let qu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hnu⟩
      let qv : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hnv⟩
      have hb : (gropeLeafBoundary (H5.G5 k) i).map qu = (gropeLeafBoundary (H5.G5 k) i).map qv := by
        rw [← C.disc.agrees_boundary qu, ← C.disc.agrees_boundary qv]; exact hEq
      exact hne (congrArg (fun q : attachingRegion => q.1.1)
        ((gropeLeafBoundary (H5.G5 k) i).isEmbedding.injective hb))
  have hv : (v : Euc2) ∈ OpenD2 := by
    by_contra hv'
    exact disjoint_left.mp C.open_disj_bdy
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ (hEq.symm ▸ hmem_bdy v hv')
  exact ⟨hu, hv⟩

/-- **Attack 3 Check**: For ANY `C1 : P1BDirectOneStoreyCappedTowerV2 D H5`, `(C1.T6 k).baseCarrier`
are automatically pairwise disjoint across `k ≠ l`. -/
theorem v2_attack3_t6_baseCarrier_pairwise_disjoint
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    Pairwise (fun k l => Disjoint (C1.T6 k).baseCarrier (C1.T6 l).baseCarrier) := by
  have hU_disj_stage1 : ∀ k l, k ≠ l → Disjoint (H5.U k) (D.G_W l).stage1.toThickened.thickening := by
    intro k l hne
    rw [Set.disjoint_left]
    intro x hxU hxS1
    by_cases hxb : x ∈ range (OG.b_W l).map
    · obtain ⟨p, rfl⟩ := hxb
      have hmemExt : (OG.b_W l).map p ∈ OG.obstacleWExt := by
        refine Or.inr (mem_iUnion.mpr ⟨l, ?_⟩)
        let q : outerCollarAnnulus :=
          ⟨(⟨(1 / 2 : ℝ) • (p.1.1 : Euc2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2), by
            change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
            norm_num⟩
        exact ⟨q, by
          change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
          norm_num, (OG.outerCollar l).seam_eq p⟩
      exact H5.U_sub_ext k hxU hmemExt
    · have hcar : x ∈ SmoothModelGrope4D.carrier (h := 5) (H5.G5 l) :=
        Or.inl (Or.inl (Or.inl (by rw [H5.stage1_eq l]; exact hxS1)))
      exact disjoint_left.mp (H5.U_pw hne) hxU (H5.carrier_sdiff_sub l ⟨hcar, hxb⟩)
  intro k l hne
  unfold P1BDirectRerootedSixLevel.baseCarrier
  have hΦk : (C1.T6 k).Φ '' ((C1.T6 k).tower.support ∪ (C1.T6 k).L) ⊆ H5.U k :=
    (image_mono (C1.T6 k).base_sub).trans (C1.T6 k).image_sub
  have hΦl : (C1.T6 l).Φ '' ((C1.T6 l).tower.support ∪ (C1.T6 l).L) ⊆ H5.U l :=
    (image_mono (C1.T6 l).base_sub).trans (C1.T6 l).image_sub
  have hBodyDisj : Disjoint (D.G_W k).stage1.toThickened.thickening
      (D.G_W l).stage1.toThickened.thickening :=
    (D.hBody_pw hne).mono (subset_union_left.trans subset_union_left)
      (subset_union_left.trans subset_union_left)
  exact Disjoint.union_left
    (Disjoint.union_right ((H5.U_pw hne).mono hΦk hΦl)
      ((hU_disj_stage1 k l hne).mono hΦk (C1.T6 l).collar_sub_stage1))
    (Disjoint.union_right (((hU_disj_stage1 l k hne.symm).symm).mono (C1.T6 k).collar_sub_stage1 hΦl)
      (hBodyDisj.mono (C1.T6 k).collar_sub_stage1 (C1.T6 l).collar_sub_stage1))

/-- **Attack 3 Check (`cap7_lf` is AUTOMATIC!)**: For ANY `C1 : P1BDirectOneStoreyCappedTowerV2 D H5`,
the infinite family of Level-7 tower caps `cap7 k t` is automatically `LocallyFinite` on `M`
(derived from `P.proper_r` + `H5.U_lf` + `C1.cap7_small` + `Tower.finite`), confirming that
omitting `cap7_lf` from `P1BDirectOneStoreyCappedTowerV2` is NOT a defect! -/
theorem v2_attack3_cap7_locallyFinite
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    LocallyFinite (fun a : Σ k : OG.κ, (C1.T6 k).tower.Terminal =>
      range (C1.cap7 a.1 a.2).disc.disc.framing) := by
  -- First show `k ↦ ⋃ t, range (cap7 k t).disc.disc.framing` is locally finite via `locallyFinite_of_proper_r_proximity`.
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hU_lf : LocallyFinite (fun k => H5.U k) := H5.U_lf.subset (fun _ => subset_union_left)
  have hUnion_lf : LocallyFinite (fun k : OG.κ =>
      ⋃ t : (C1.T6 k).tower.Terminal, range (C1.cap7 k t).disc.disc.framing) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hU_lf fun R => ?_
    let I_R : Set HalfLine := {u : HalfLine | u.1 ≤ max R 0}
    have hI_cpt : IsCompact I_R := by
      have himg : I_R = (Subtype.val : HalfLine → ℝ) ⁻¹' Icc 0 (max R 0) := by
        ext u; simp [I_R, u.2]
      rw [himg]
      exact (Topology.IsClosedEmbedding.isCompact_preimage
        (IsClosed.isClosedEmbedding_subtypeVal isClosed_Ici) isCompact_Icc)
    obtain ⟨B, hB⟩ := hI_cpt.exists_bound_of_continuousOn (p1bEps1 ε).continuous_toFun.continuousOn
    refine ⟨max R 0 + max B 0 + 1, fun k x hx hxR => ?_⟩
    obtain ⟨t, hxt⟩ := mem_iUnion.mp hx
    -- Pick a boundary point `y` of `cap7 k t`, which lies in `(C1.T6 k).Φ '' W ⊆ H5.U k`!
    let p₀ : complexTwoSpace := circleInPlane 1
    have hp₀_att : p₀ ∈ attachingCircle := circleInPlane_attachingCircle 1
    have hcol : (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p₀) =
        (C1.cap7 k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p₀) :=
      (C1.cap7 k t).collar.self_of_nhdsSet hp₀_att
    let y : M := (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p₀)
    have hyU : y ∈ H5.U k :=
      (C1.T6 k).image_sub ⟨_, (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t ⟨p₀, hp₀_att, rfl⟩)), rfl⟩
    have hy_fr : y ∈ range (C1.cap7 k t).disc.disc.framing := by
      let q_pt : StandardHandle :=
        (⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
          rw [mem_closedBall_zero_iff]; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩,
         ⟨0, mem_closedBall_self zero_le_one⟩)
      have h1 : complexTwoToEuc4CLE_A8 p₀ = handleToEuc4 q_pt := by
        ext i; fin_cases i <;>
          simp [p₀, q_pt, circleInPlane, complexTwoToEuc4CLE_A8, complexToEuc2CLE_A8, mkEuc2,
            handleToEuc4, euc2ProdToEuc4]
      refine ⟨q_pt, ?_⟩
      rw [← (C1.cap7 k t).disc.disc.extMap_eq q_pt, ← h1, ← hcol]
    have hdist : dist (r x) (r y) < p1bEps1 ε (r x) := C1.cap7_small k t x hxt y hy_fr
    have hrx_mem : r x ∈ I_R := le_trans hxR (le_max_left _ _)
    have hε_le : p1bEps1 ε (r x) ≤ B := by
      have := hB (r x) hrx_mem
      rw [Real.norm_eq_abs, abs_of_pos ((p1bEps1 ε).pos _)] at this
      exact this
    have hsub : (r y).1 - (r x).1 ≤ dist (r x) (r y) := by
      have h1 : dist (r x) (r y) = |(r x).1 - (r y).1| := rfl
      rw [h1]
      linarith [neg_le_abs ((r x).1 - (r y).1)]
    refine ⟨y, hyU, ?_⟩
    linarith [le_max_left R 0, le_max_left B 0]
  -- Now upgrade from `k`-indexed union to `Σ k, Terminal`-indexed family using `Tower.finite`.
  intro x
  obtain ⟨U, hUx, hfin⟩ := hUnion_lf x
  refine ⟨U, hUx, ?_⟩
  have hsub : {a : Σ k : OG.κ, (C1.T6 k).tower.Terminal |
      (range (C1.cap7 a.1 a.2).disc.disc.framing ∩ U).Nonempty} ⊆
      ({k : OG.κ | ((⋃ t : (C1.T6 k).tower.Terminal, range (C1.cap7 k t).disc.disc.framing) ∩ U).Nonempty}.sigma
        fun k => (univ : Set (C1.T6 k).tower.Terminal)) := by
    rintro ⟨k, t⟩ ⟨z, hz1, hz2⟩
    exact ⟨⟨z, mem_iUnion.mpr ⟨t, hz1⟩, hz2⟩, trivial⟩
  exact (hfin.sigma fun k _ => Set.finite_univ).subset hsub

end V2StructuralInvariants

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.v2_exists_patch_disk_shear
#print axioms Poincare4DModern.Core.v2_attack2_dual_clear_admits_2disk_tangency
#print axioms Poincare4DModern.Core.v2_attack2_allUncappedNonempty_both_factors
#print axioms Poincare4DModern.Core.v2_attack2_exists_partiallyCapped_empty_terminal
#print axioms Poincare4DModern.Core.v2_attack1_step1_height5_budget
#print axioms Poincare4DModern.Core.v2_attack4_naive_routeB_overflows_144
#print axioms Poincare4DModern.Core.v2_attack4_precontracted_routeB_in_budget
#print axioms Poincare4DModern.Core.v2_attack1_h5_cap_dp_open
#print axioms Poincare4DModern.Core.v2_attack3_t6_baseCarrier_pairwise_disjoint
#print axioms Poincare4DModern.Core.v2_attack3_cap7_locallyFinite
