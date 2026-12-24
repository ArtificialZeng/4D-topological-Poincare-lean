import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module BdyV2_04A: Signed Torus Slice Chart & Star-Shaped Ray Primitives
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_04A_SignedTorusSliceChart4D`)

Provides the general `(isB ancPos : Bool)` smooth attaching-slice coordinate chart for **BOTH**:
- `isB = false, ancPos = false` (`GA l j` attached along `basisA` at **`-s32cOrthoS1 = (0, -1)`**,
  whose fourth-quadrant meridian cap `D_μ` AND entire commutator cylinder `F_cyl_A` lie strictly
  outside the parallel-torus `b_B` wall!),
- `isB = true, ancPos = true` (`GB l j` attached along `basisB` at **`+s32cOrthoS1 = (0, +1)`**,
  whose meridian cap `D_μ` at `(torusBaseE0, s32cOrthoS1)` is `b_B`-free!),
as well as the opposite anchor signs `(false, true)` and `(true, false)`.

Exports:
1. `bdyV2_star_shaped_ray_disjoint_of_deriv_near_id`: zero-conflict star-shaped outward ray avoidance
   `h v₁ ≠ λ • h v₂` (`‖v₁‖ ≤ 1, ‖v₂‖ = 1 + r₀, λ ≥ 1`) for `‖h 0‖ ≤ 1/8, ‖fderiv h - id‖ ≤ 1/8`.
2. `bdyV2_near_id_ivt_zero`: exact IVT zero `θ₀ ∈ [-π/2, π/2]` with `(h ((1+r₀)•e^{iθ₀})) 1 = 0`
   and `(h ((1+r₀)•e^{iθ₀})) 0 > 1/2`.
3. `bdyV2_open_inv_of_injOn` & `bdyV2_open_inv_euc4_of_injOn`: global `C^∞` inverse on `F '' U` for
   any injective `C^∞` local diffeomorphism `F : Euc4 → M` on open `U`.
4. `bdyV2Ortho`, `bdyV2_tau`, `bdyV2_tau_inv`, `bdyV2_tauDom`: closed-form `C^∞` signed torus slice
   chart `![α, y, x, s] ↦ torusThickMap ...` matching `torusBasisAMap` / `torusBasisBMap` on `s = 0`
   with `mem_modelPunc_iff : bdyV2_tau q ∈ modelPuncturedTorus4D ↔ q 3 ≤ 0`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: Star-Shaped Outward Ray Avoidance, IVT Zero & Global `C^∞` Inverse -/

section StarShapedAndOpenInv

private lemma bdyV2_cle_of_norm_sub_id_le {A : Euc 2 →L[ℝ] Euc 2}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ 1 / 8) :
    ∃ E : Euc 2 ≃L[ℝ] Euc 2,
      (E : Euc 2 →L[ℝ] Euc 2) = A ∧
      (∀ y : Euc 2, ‖E.symm y‖ ≤ (8 / 7 : ℝ) * ‖y‖) ∧
      (∀ y : Euc 2, ‖E.symm y - y‖ ≤ (1 / 7 : ℝ) * ‖y‖) := by
  have hlow : ∀ x : Euc 2, (7 / 8 : ℝ) * ‖x‖ ≤ ‖A x‖ := fun x => by
    have h1 : ‖A x - x‖ ≤ (1 / 8 : ℝ) * ‖x‖ := by
      have := ContinuousLinearMap.le_opNorm (A - ContinuousLinearMap.id ℝ (Euc 2)) x
      simpa using this.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
    have htri : ‖x‖ - ‖A x‖ ≤ ‖x - A x‖ := norm_sub_norm_le x (A x)
    rw [norm_sub_rev] at htri
    linarith
  have hinj : Function.Injective A := fun x y hxy => by
    have h0 : ‖A (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    have hle := hlow (x - y)
    rw [h0] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  have hsurj : Function.Surjective A :=
    LinearMap.injective_iff_surjective.mp (show Function.Injective A.toLinearMap from hinj)
  let E : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have hE_eq : (E : Euc 2 →L[ℝ] Euc 2) = A := rfl
  refine ⟨E, hE_eq, fun y => ?_, fun y => ?_⟩
  · have h1 := hlow (E.symm y)
    have h2 : A (E.symm y) = y := E.apply_symm_apply y
    rw [h2] at h1; linarith
  · have hA_eq : A (E.symm y - y) = y - A y := by
      rw [map_sub, show A (E.symm y) = y from E.apply_symm_apply y]
    have h1 := hlow (E.symm y - y)
    rw [hA_eq, norm_sub_rev y (A y)] at h1
    have h2 : ‖A y - y‖ ≤ (1 / 8 : ℝ) * ‖y‖ := by
      have := ContinuousLinearMap.le_opNorm (A - ContinuousLinearMap.id ℝ (Euc 2)) y
      simpa using this.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg y))
    linarith

/-- **Zero-Conflict Star-Shaped Outward Ray Disjointness**:
If `h : Euc 2 → Euc 2` is `C^∞` on an open neighborhood `U` of `closedBall 0 (1 + r₀)` (`0 < r₀ ≤ 1/2`)
with `‖h 0‖ ≤ 1 / 8` and `‖fderiv ℝ h v - id‖ ≤ 1 / 8` on `closedBall 0 (1 + r₀)`, then `h` is
injective on `closedBall 0 (1 + r₀)`, satisfies `‖h v₂‖ ≥ 3 / 4` on `sphere 0 (1 + r₀)`, and
satisfies **`h v₁ ≠ lam • h v₂`** for ALL `v₁ ∈ closedBall 0 1`, `v₂ ∈ sphere 0 (1 + r₀)`, `lam ≥ 1`! -/
theorem bdyV2_star_shaped_ray_disjoint_of_deriv_near_id
    {h : Euc 2 → Euc 2} {U : Set (Euc 2)} {r₀ : ℝ}
    (hr₀0 : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 2)
    (hU_open : IsOpen U) (hCB_sub : Metric.closedBall (0 : Euc 2) (1 + r₀) ⊆ U)
    (hh_cd : ContDiffOn ℝ ∞ h U)
    (hh0 : ‖h 0‖ ≤ 1 / 8)
    (hDh : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + r₀),
      ‖fderiv ℝ h v - ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ 1 / 8) :
    (∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + r₀),
      ∀ w ∈ Metric.closedBall (0 : Euc 2) (1 + r₀),
        ‖(h v - h w) - (v - w)‖ ≤ (1 / 8 : ℝ) * ‖v - w‖) ∧
    Set.InjOn h (Metric.closedBall (0 : Euc 2) (1 + r₀)) ∧
    (∀ v₂ ∈ Metric.sphere (0 : Euc 2) (1 + r₀), (3 / 4 : ℝ) ≤ ‖h v₂‖) ∧
    (∀ v₁ ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ v₂ ∈ Metric.sphere (0 : Euc 2) (1 + r₀),
        ∀ lam : ℝ, 1 ≤ lam → h v₁ ≠ lam • h v₂) := by
  let R : ℝ := 1 + r₀
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_le : R ≤ 3 / 2 := by dsimp only [R]; linarith
  let g_diff : Euc 2 → Euc 2 := fun v => h v - v
  have hlip : ∀ v ∈ Metric.closedBall (0 : Euc 2) R,
      ∀ w ∈ Metric.closedBall (0 : Euc 2) R,
        ‖(h v - h w) - (v - w)‖ ≤ (1 / 8 : ℝ) * ‖v - w‖ := by
    intro v hv w hw
    have hfd : ∀ x ∈ Metric.closedBall (0 : Euc 2) R,
        HasFDerivWithinAt g_diff (fderiv ℝ h x - ContinuousLinearMap.id ℝ (Euc 2))
          (Metric.closedBall (0 : Euc 2) R) x := fun x hx => by
      have hha : HasFDerivAt h (fderiv ℝ h x) x :=
        ((hh_cd.contDiffAt (hU_open.mem_nhds (hCB_sub hx))).differentiableAt (by simp)).hasFDerivAt
      exact (hha.sub (hasFDerivAt_id x)).hasFDerivWithinAt
    have hbd := (convex_closedBall (0 : Euc 2) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hfd hDh hw hv
    simpa [g_diff, sub_sub_sub_comm] using hbd
  have hinj : Set.InjOn h (Metric.closedBall (0 : Euc 2) R) := by
    intro v hv w hw hEq
    have h1 := hlip v hv w hw
    rw [hEq, sub_self, zero_sub, norm_neg] at h1
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  have h0_mem : (0 : Euc 2) ∈ Metric.closedBall (0 : Euc 2) R := Metric.mem_closedBall_self hR_pos.le
  have hhv_err : ∀ v ∈ Metric.closedBall (0 : Euc 2) R, ‖h v - v‖ ≤ 1 / 8 + (1 / 8 : ℝ) * ‖v‖ := by
    intro v hv
    have h1 := hlip v hv 0 h0_mem; simp only [sub_zero] at h1
    have htri : ‖h v - v‖ ≤ ‖(h v - h 0) - v‖ + ‖h 0‖ := by
      calc ‖h v - v‖ = ‖((h v - h 0) - v) + h 0‖ := by abel_nf
        _ ≤ ‖(h v - h 0) - v‖ + ‖h 0‖ := norm_add_le _ _
    linarith
  have hsph_lb : ∀ v₂ ∈ Metric.sphere (0 : Euc 2) R, (3 / 4 : ℝ) ≤ ‖h v₂‖ := by
    intro v₂ hv₂
    have hv2_norm : ‖v₂‖ = R := mem_sphere_zero_iff_norm.mp hv₂
    have h1 := hhv_err v₂ (sphere_subset_closedBall hv₂)
    have htri : ‖v₂‖ - ‖h v₂‖ ≤ ‖v₂ - h v₂‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at htri; rw [hv2_norm] at h1 htri; dsimp only [R] at h1 htri; linarith
  refine ⟨hlip, hinj, hsph_lb, ?_⟩
  intro v₁ hv₁ v₂ hv₂ lam hlam hEq
  let u₀ : Euc 2 := h v₂
  have hu0_lb : (3 / 4 : ℝ) ≤ ‖u₀‖ := hsph_lb v₂ hv₂
  let S : Set ℝ := {s : ℝ | s ∈ Set.Icc (1 : ℝ) lam ∧ s • u₀ ∈ h '' Metric.closedBall (0 : Euc 2) 1}
  have hS_ne : S.Nonempty := ⟨lam, ⟨hlam, le_rfl⟩, ⟨v₁, hv₁, hEq⟩⟩
  have hS_bdd : BddBelow S := ⟨1, fun s hs => hs.1.1⟩
  have hCB1_sub : Metric.closedBall (0 : Euc 2) 1 ⊆ Metric.closedBall (0 : Euc 2) R :=
    Metric.closedBall_subset_closedBall (by dsimp only [R]; linarith)
  have hImg_cl : IsClosed (h '' Metric.closedBall (0 : Euc 2) 1) :=
    ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      (hh_cd.continuousOn.mono (hCB1_sub.trans hCB_sub))).isClosed
  have hS_cl : IsClosed S := isClosed_Icc.inter (hImg_cl.preimage (continuous_id.smul continuous_const))
  let s_star : ℝ := sInf S
  have hs_mem : s_star ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
  rcases hs_mem.2 with ⟨v_star, hv_star_cb1, hv_star_eq⟩
  have hs_gt1 : 1 < s_star := lt_of_le_of_ne hs_mem.1.1 fun h1 => by
    have hv_eq := hinj (hCB1_sub hv_star_cb1) (sphere_subset_closedBall hv₂)
      (by rw [hv_star_eq, ← h1, one_smul])
    have hnorm1 : ‖v_star‖ ≤ 1 := mem_closedBall_zero_iff.mp hv_star_cb1
    rw [hv_eq, mem_sphere_zero_iff_norm.mp hv₂] at hnorm1; linarith [show R = 1 + r₀ from rfl]
  have hv_star_cbR : v_star ∈ Metric.closedBall (0 : Euc 2) R := hCB1_sub hv_star_cb1
  have hv_star_norm_le : ‖v_star‖ ≤ 1 := mem_closedBall_zero_iff.mp hv_star_cb1
  have hv_star_norm_ge : (1 / 2 : ℝ) < ‖v_star‖ := by
    have h1 : (3 / 4 : ℝ) ≤ ‖h v_star‖ := by
      rw [hv_star_eq, norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
    have h2 := hhv_err v_star hv_star_cbR
    have htri : ‖h v_star‖ - ‖v_star‖ ≤ ‖h v_star - v_star‖ := norm_sub_norm_le _ _
    linarith
  obtain ⟨E, hE_eq, hEsymm_le, hEsymm_sub⟩ := bdyV2_cle_of_norm_sub_id_le (hDh v_star hv_star_cbR)
  have hh_strict : HasStrictFDerivAt h (E : Euc 2 →L[ℝ] Euc 2) v_star := by
    rw [hE_eq]
    exact (hh_cd.contDiffAt (hU_open.mem_nhds (hCB_sub hv_star_cbR))).hasStrictFDerivAt_fderiv (by simp)
  let g_inv : Euc 2 → Euc 2 := hh_strict.localInverse h E v_star
  have hg_at : g_inv (s_star • u₀) = v_star := by rw [← hv_star_eq]; exact hh_strict.localInverse_apply_image
  have hg_right : ∀ᶠ y in 𝓝 (s_star • u₀), h (g_inv y) = y := by
    rw [← hv_star_eq]; exact hh_strict.eventually_right_inverse
  have hg_strict : HasStrictFDerivAt g_inv (E.symm : Euc 2 →L[ℝ] Euc 2) (s_star • u₀) := by
    rw [← hv_star_eq]; exact hh_strict.to_localInverse
  let γ : ℝ → Euc 2 := fun s => g_inv (s • u₀)
  have hγ_deriv : HasDerivAt γ (E.symm u₀) s_star := by
    have hsm : HasDerivAt (fun s : ℝ => s • u₀) u₀ s_star := by
      simpa using (hasDerivAt_id s_star).smul_const u₀
    exact hg_strict.hasFDerivAt.comp_hasDerivAt s_star hsm
  have hφ_deriv : HasDerivAt (fun s : ℝ => ‖γ s‖ ^ 2) (2 * inner ℝ v_star (E.symm u₀)) s_star := by
    have hEq_in : (fun s : ℝ => ‖γ s‖ ^ 2) = fun s => inner ℝ (γ s) (γ s) :=
      funext fun s => (real_inner_self_eq_norm_sq _).symm
    rw [hEq_in]
    have h1 := hγ_deriv.inner ℝ hγ_deriv
    rw [show γ s_star = v_star from hg_at] at h1
    exact h1.congr_deriv (by rw [real_inner_comm (E.symm u₀) v_star]; ring)
  have hinner_pos : 0 < inner ℝ v_star (E.symm (h v_star)) := by
    have hsplit : E.symm (h v_star) =
        v_star + (E.symm v_star - v_star) + E.symm (h v_star - v_star) := by rw [map_sub]; abel
    rw [hsplit, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
    have h1 : |inner ℝ v_star (E.symm v_star - v_star)| ≤ (1 / 7 : ℝ) * ‖v_star‖ ^ 2 := by
      calc |inner ℝ v_star (E.symm v_star - v_star)|
          ≤ ‖v_star‖ * ‖E.symm v_star - v_star‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v_star‖ * ((1 / 7 : ℝ) * ‖v_star‖) :=
            mul_le_mul_of_nonneg_left (hEsymm_sub v_star) (norm_nonneg _)
        _ = (1 / 7 : ℝ) * ‖v_star‖ ^ 2 := by ring
    have h2 : |inner ℝ v_star (E.symm (h v_star - v_star))| ≤
        (1 / 7 : ℝ) * ‖v_star‖ + (1 / 7 : ℝ) * ‖v_star‖ ^ 2 := by
      calc |inner ℝ v_star (E.symm (h v_star - v_star))|
          ≤ ‖v_star‖ * ‖E.symm (h v_star - v_star)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v_star‖ * ((8 / 7 : ℝ) * ‖h v_star - v_star‖) :=
            mul_le_mul_of_nonneg_left (hEsymm_le _) (norm_nonneg _)
        _ ≤ ‖v_star‖ * ((8 / 7 : ℝ) * (1 / 8 + (1 / 8 : ℝ) * ‖v_star‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hhv_err v_star hv_star_cbR) (by norm_num)) (norm_nonneg _)
        _ = (1 / 7 : ℝ) * ‖v_star‖ + (1 / 7 : ℝ) * ‖v_star‖ ^ 2 := by ring
    nlinarith [(abs_le.mp h1).1, (abs_le.mp h2).1, hv_star_norm_ge]
  have hd_pos : 0 < 2 * inner ℝ v_star (E.symm u₀) := by
    have hscale : inner ℝ v_star (E.symm (h v_star)) = s_star * inner ℝ v_star (E.symm u₀) := by
      rw [hv_star_eq, map_smul, inner_smul_right]
    nlinarith [hs_gt1, hinner_pos, hscale]
  have hsm_cont : Continuous (fun s : ℝ => s • u₀) := continuous_id.smul continuous_const
  have hline_right : ∀ᶠ s in 𝓝 s_star, h (γ s) = s • u₀ :=
    hsm_cont.continuousAt.eventually hg_right
  obtain ⟨δ₁, hδ₁0, hδ₁_sub⟩ := Metric.eventually_nhds_iff.mp hline_right
  obtain ⟨δ₂, hδ₂0, hδ₂_sub⟩ := Metric.eventually_nhds_iff.mp <|
    eventually_nhdsWithin_iff.mp <|
      (hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv).eventually (Ioi_mem_nhds hd_pos)
  let t₀ : ℝ := -(min (min (δ₁ / 2) (δ₂ / 2)) ((s_star - 1) / 2))
  have hpos_m : 0 < min (min (δ₁ / 2) (δ₂ / 2)) ((s_star - 1) / 2) :=
    lt_min (lt_min (half_pos hδ₁0) (half_pos hδ₂0)) (half_pos (sub_pos.mpr hs_gt1))
  have ht₀_neg : t₀ < 0 := by dsimp only [t₀]; linarith
  have ht₀_abs1 : |t₀| < δ₁ := by
    dsimp only [t₀]; rw [abs_neg, abs_of_pos hpos_m]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁0)
  have ht₀_abs2 : |t₀| < δ₂ := by
    dsimp only [t₀]; rw [abs_neg, abs_of_pos hpos_m]
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂0)
  have hinv_eq : h (γ (s_star + t₀)) = (s_star + t₀) • u₀ :=
    hδ₁_sub (by simpa [Real.dist_eq] using ht₀_abs1)
  have hsp : 0 < t₀⁻¹ * (‖γ (s_star + t₀)‖ ^ 2 - ‖γ s_star‖ ^ 2) := by
    simpa [smul_eq_mul] using hδ₂_sub (by simpa [Real.dist_eq] using ht₀_abs2) ht₀_neg.ne
  have hnorm_lt : ‖γ (s_star + t₀)‖ ^ 2 < ‖γ s_star‖ ^ 2 := by
    have : t₀⁻¹ < 0 := inv_lt_zero.mpr ht₀_neg; nlinarith
  have hγ_cb1 : γ (s_star + t₀) ∈ Metric.closedBall (0 : Euc 2) 1 := by
    rw [mem_closedBall_zero_iff]; rw [show γ s_star = v_star from hg_at] at hnorm_lt
    nlinarith [norm_nonneg (γ (s_star + t₀)), hv_star_norm_le]
  have hs'_ge1 : 1 ≤ s_star + t₀ := by
    dsimp only [t₀]; linarith [min_le_right (min (δ₁ / 2) (δ₂ / 2)) ((s_star - 1) / 2)]
  have hle_sInf : s_star ≤ s_star + t₀ :=
    csInf_le hS_bdd ⟨⟨hs'_ge1, by linarith [hs_mem.1.2]⟩, ⟨γ (s_star + t₀), hγ_cb1, hinv_eq⟩⟩
  linarith

/-- **Exact IVT Zero for Near-Identity Maps**: finds `θ₀ ∈ [-π/2, π/2]` with
`(h ((1 + r₀) • r2bUnitCircle θ₀)) 1 = 0` AND `(h ((1 + r₀) • r2bUnitCircle θ₀)) 0 > 1 / 2`. -/
theorem bdyV2_near_id_ivt_zero
    {h : Euc 2 → Euc 2} {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 2)
    (hh_cont : ContinuousOn h (Metric.closedBall (0 : Euc 2) (1 + r₀)))
    (herr : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + r₀), ‖h v - v‖ ≤ 1 / 8 + (1 / 8 : ℝ) * ‖v‖) :
    ∃ θ₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      (h ((1 + r₀) • (r2bUnitCircle θ₀ : Euc 2))) 1 = 0 ∧
      (1 / 2 : ℝ) < (h ((1 + r₀) • (r2bUnitCircle θ₀ : Euc 2))) 0 := by
  let R : ℝ := 1 + r₀
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith
  have hR_le : R ≤ 3 / 2 := by dsimp only [R]; linarith
  let vOf (θ : ℝ) : Euc 2 := R • (r2bUnitCircle θ : Euc 2)
  have hvOf_norm (θ : ℝ) : ‖vOf θ‖ = R := by
    dsimp only [vOf]; rw [norm_smul, Real.norm_of_nonneg hR_pos.le, norm_eq_one_of_boundaryS1, mul_one]
  have hvOf_cb (θ : ℝ) : vOf θ ∈ Metric.closedBall (0 : Euc 2) R := by
    rw [mem_closedBall_zero_iff, hvOf_norm]
  have hvOf_cont : Continuous vOf :=
    (continuous_subtype_val.comp r2bUnitCircle_continuous).const_smul R
  have hphi_cont : Continuous (fun θ : ℝ => (h (vOf θ)) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (hh_cont.comp_continuous hvOf_cont hvOf_cb)
  have hcoord_err (θ : ℝ) (i : Fin 2) : |(h (vOf θ)) i - (vOf θ) i| ≤ 5 / 16 := by
    have h1 : |(h (vOf θ) - vOf θ) i| ≤ ‖h (vOf θ) - vOf θ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (h (vOf θ) - vOf θ) i
    have h2 := herr (vOf θ) (hvOf_cb θ); rw [hvOf_norm] at h2
    change |(h (vOf θ)) i - (vOf θ) i| ≤ ‖h (vOf θ) - vOf θ‖ at h1; linarith
  have hneg_val : (h (vOf (-(Real.pi / 2)))) 1 ≤ 0 := by
    have h1 := (abs_le.mp (hcoord_err (-(Real.pi / 2)) 1)).2
    have hv1 : (vOf (-(Real.pi / 2))) 1 = -R := by
      simp [vOf, r2bUnitCircle, rotAngle2D, torusBaseE0, Real.sin_neg, Real.sin_pi_div_two]
    linarith
  have hpos_val : 0 ≤ (h (vOf (Real.pi / 2))) 1 := by
    have h1 := (abs_le.mp (hcoord_err (Real.pi / 2) 1)).1
    have hv1 : (vOf (Real.pi / 2)) 1 = R := by
      simp [vOf, r2bUnitCircle, rotAngle2D, torusBaseE0, Real.sin_pi_div_two]
    linarith
  obtain ⟨θ₀, hθ₀_Icc, hθ₀_zero⟩ := intermediate_value_Icc
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)
    hphi_cont.continuousOn ⟨hneg_val, hpos_val⟩
  have hθ₀_z : (h (vOf θ₀)) 1 = 0 := hθ₀_zero
  refine ⟨θ₀, hθ₀_Icc, hθ₀_z, ?_⟩
  have hsin_le : |Real.sin θ₀| ≤ 5 / 16 := by
    have h1 := hcoord_err θ₀ 1; rw [hθ₀_z, zero_sub, abs_neg] at h1
    have hv1 : |(vOf θ₀) 1| = R * |Real.sin θ₀| := by
      have hc : (vOf θ₀) 1 = R * Real.sin θ₀ := by simp [vOf, r2bUnitCircle, rotAngle2D, torusBaseE0]
      rw [hc, abs_mul, abs_of_pos hR_pos]
    rw [hv1] at h1; nlinarith [abs_nonneg (Real.sin θ₀)]
  have hcos_nn : 0 ≤ Real.cos θ₀ := Real.cos_nonneg_of_mem_Icc hθ₀_Icc
  have hcos_lb : (7 / 8 : ℝ) ≤ Real.cos θ₀ := by
    have hcs := Real.cos_sq_add_sin_sq θ₀
    have hs2 : Real.sin θ₀ ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [hsin_le, abs_nonneg (Real.sin θ₀)]
    nlinarith
  have h0_err := (abs_le.mp (hcoord_err θ₀ 0)).1
  have hv0 : (vOf θ₀) 0 = R * Real.cos θ₀ := by simp [vOf, r2bUnitCircle, rotAngle2D, torusBaseE0]
  nlinarith

/-- **Global `C^∞` Inverse of an Injective Local Diffeomorphism (`bdyV2_open_inv_of_injOn`)**:
For any injective `C^∞` local diffeomorphism `F : Euc4 → M` on open `U ⊆ Euc4`, `F '' U` is open
and admits a `C^∞` two-sided inverse `F_inv : M → Euc4` on `F '' U`. -/
theorem bdyV2_open_inv_of_injOn
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {F : Euc4 → M} {U : Set Euc4}
    (hU_open : IsOpen U)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_inj : Set.InjOn F U) :
    IsOpen (F '' U) ∧
    ∃ F_inv : M → Euc4,
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_inv (F '' U) ∧
      (∀ z ∈ U, F_inv (F z) = z) ∧
      (∀ y ∈ F '' U, F (F_inv y) = y) := by
  classical
  have hLoc : ∀ z ∈ U, ∃ (W_z : Set M), IsOpen W_z ∧ F z ∈ W_z ∧ W_z ⊆ F '' U ∧
      ∃ g_z : M → Euc4,
        ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g_z (F z) ∧
        (∀ y ∈ W_z, g_z y ∈ U ∧ F (g_z y) = y) := by
    intro z hz
    let ψ := chartAt Euc4 (F z)
    have hFz_src : F z ∈ ψ.source := mem_chart_source Euc4 (F z)
    let U₁ : Set Euc4 := U ∩ F ⁻¹' ψ.source
    have hU1_open : IsOpen U₁ := hF_cd.continuousOn.isOpen_inter_preimage hU_open ψ.open_source
    have hcomp_cd : ContDiffAt ℝ ∞ (ψ ∘ F) z :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F z)).contMDiffAt
          (ψ.open_source.mem_nhds hFz_src)).comp z (hF_cd.contMDiffAt (hU_open.mem_nhds hz))
    have hbz := hF_bij z hz
    let E : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (ψ ∘ F) z)
      (LinearMap.ker_eq_bot.mpr hbz.1) (LinearMap.range_eq_top.mpr hbz.2)
    have hstrict : HasStrictFDerivAt (ψ ∘ F) (E : Euc4 →L[ℝ] Euc4) z :=
      hcomp_cd.hasStrictFDerivAt_fderiv (by simp)
    let φ := hstrict.toOpenPartialHomeomorph (ψ ∘ F)
    have hz_src : z ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hφz_tgt : ψ (F z) ∈ φ.target := hstrict.image_mem_toOpenPartialHomeomorph_target
    let U₂ : Set Euc4 := φ.source ∩ U₁
    let V_euc : Set Euc4 := φ.target ∩ φ.symm ⁻¹' U₂
    have hVeuc_open : IsOpen V_euc :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (φ.open_source.inter hU1_open)
    have hψFz_in : ψ (F z) ∈ V_euc := ⟨hφz_tgt, by
      show φ.symm (ψ (F z)) ∈ U₂
      rw [show φ.symm (ψ (F z)) = z from φ.left_inv hz_src]
      exact ⟨hz_src, hz, hFz_src⟩⟩
    let W_z : Set M := ψ.source ∩ ψ ⁻¹' V_euc
    have hWz_open : IsOpen W_z := ψ.continuousOn.isOpen_inter_preimage ψ.open_source hVeuc_open
    let g_z : M → Euc4 := fun y => φ.symm (ψ y)
    have hgz_prop : ∀ y ∈ W_z, g_z y ∈ U ∧ F (g_z y) = y := fun y hy =>
      ⟨hy.2.2.2.1, ψ.injOn hy.2.2.2.2 hy.1 (φ.right_inv hy.2.1)⟩
    have hφsymm_cd : ContDiffAt ℝ ∞ φ.symm (ψ (F z)) :=
      hcomp_cd.to_localInverse hstrict.hasFDerivAt (by simp)
    have hgz_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g_z (F z) :=
      (contMDiffAt_iff_contDiffAt.mpr hφsymm_cd).comp (F z)
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F z)).contMDiffAt
          (ψ.open_source.mem_nhds hFz_src))
    exact ⟨W_z, hWz_open, ⟨hFz_src, hψFz_in⟩, fun y hy => ⟨g_z y, (hgz_prop y hy).1, (hgz_prop y hy).2⟩,
      g_z, hgz_cd, hgz_prop⟩
  have hImg_open : IsOpen (F '' U) := isOpen_iff_mem_nhds.mpr fun y ⟨z, hz, hy⟩ => by
    subst hy; obtain ⟨W_z, hWo, hFz, hWs, _⟩ := hLoc z hz
    exact Filter.mem_of_superset (hWo.mem_nhds hFz) hWs
  let F_inv : M → Euc4 := Function.invFunOn F U
  have hFinv_left : ∀ z ∈ U, F_inv (F z) = z := fun z hz =>
    hF_inj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
  refine ⟨hImg_open, F_inv, ?_, hFinv_left, fun y hy => Function.invFunOn_eq hy⟩
  rintro y ⟨z, hz, rfl⟩
  obtain ⟨W_z, hWo, hFz, _, g_z, hgz_cd, hgz_prop⟩ := hLoc z hz
  refine (hgz_cd.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hWo.mem_nhds hFz] with w hw
  calc F_inv w = F_inv (F (g_z w)) := by rw [(hgz_prop w hw).2]
    _ = g_z w := hFinv_left _ (hgz_prop w hw).1

/-- Euclidean specialization of `bdyV2_open_inv_of_injOn` for `H : Euc4 → Euc4`. -/
theorem bdyV2_open_inv_euc4_of_injOn
    {H : Euc4 → Euc4} {U : Set Euc4}
    (hU_open : IsOpen U)
    (hH_cd : ContDiffOn ℝ ∞ H U)
    (hH_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ H z))
    (hH_inj : Set.InjOn H U) :
    IsOpen (H '' U) ∧
    ∃ H_inv : Euc4 → Euc4,
      ContDiffOn ℝ ∞ H_inv (H '' U) ∧
      (∀ z ∈ U, H_inv (H z) = z) ∧
      (∀ y ∈ H '' U, H (H_inv y) = y) := by
  have hH_md : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ H U := fun z hz =>
    (contMDiffAt_iff_contDiffAt.mpr (hH_cd.contDiffAt (hU_open.mem_nhds hz))).contMDiffWithinAt
  obtain ⟨hOpen, H_inv, hInv_md, hL, hR⟩ := bdyV2_open_inv_of_injOn hU_open hH_md
    (fun z hz => by simpa [Function.comp_def] using hH_bij z hz) hH_inj
  exact ⟨hOpen, H_inv, fun y hy =>
    (contMDiffAt_iff_contDiffAt.mp (hInv_md.contMDiffAt (hOpen.mem_nhds hy))).contDiffWithinAt, hL, hR⟩

end StarShapedAndOpenInv

/-! ## Section 2: Unified Signed Torus Slice Chart `bdyV2_tau (isB ancPos : Bool)` -/

section SignedTorusSliceChart

/-- Signed orthogonal anchor on `BoundaryS1`: `+s32cOrthoS1 = (0, 1)` when `ancPos = true`,
`-s32cOrthoS1 = (0, -1)` when `ancPos = false`. -/
def bdyV2Ortho (ancPos : Bool) : BoundaryS1 :=
  if ancPos then s32cOrthoS1
  else ⟨-s32cOrthoS1.1, by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp s32cOrthoS1.2⟩

/-- Real sign `±1` of `bdyV2Ortho ancPos`. -/
def bdyV2AncSgn (ancPos : Bool) : ℝ := if ancPos then 1 else -1

/-- Real sign `±1` of the normal framing direction (`+1` for `basisA`, `-1` for `basisB`). -/
def bdyV2NormSgn (isB : Bool) : ℝ := if isB then -1 else 1

lemma bdyV2Ortho_eq_smul (ancPos : Bool) :
    (bdyV2Ortho ancPos : Euc 2) = bdyV2AncSgn ancPos • s32cOrthoS1.1 := by
  cases ancPos <;> simp [bdyV2Ortho, bdyV2AncSgn]

lemma bdyV2Ortho_coords (ancPos : Bool) :
    (bdyV2Ortho ancPos : Euc 2) 0 = 0 ∧
    (bdyV2Ortho ancPos : Euc 2) 1 = bdyV2AncSgn ancPos := by
  cases ancPos <;> simp [bdyV2Ortho, bdyV2AncSgn, s32cOrthoS1]

lemma bdyV2Ortho_dist_sq_base (ancPos : Bool) :
    ‖(bdyV2Ortho ancPos : Euc 2) - torusBaseE0‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  cases ancPos <;> simp [bdyV2Ortho, s32cOrthoS1, torusBaseE0] <;> norm_num

lemma bdyV2Ortho_mem_torusPunctured2D_left (ancPos : Bool) (φ : BoundaryS1) :
    (bdyV2Ortho ancPos, φ) ∈ torusPunctured2D := by
  change (1 / 16 : ℝ) ≤ ‖(bdyV2Ortho ancPos : Euc 2) - torusBaseE0‖ ^ 2 +
    ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
  rw [bdyV2Ortho_dist_sq_base]; nlinarith [sq_nonneg ‖(φ : Euc 2) - torusBaseE0‖]

lemma bdyV2Ortho_mem_torusPunctured2D_right (ancPos : Bool) (θ : BoundaryS1) :
    (θ, bdyV2Ortho ancPos) ∈ torusPunctured2D := by
  change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 +
    ‖(bdyV2Ortho ancPos : Euc 2) - torusBaseE0‖ ^ 2
  rw [bdyV2Ortho_dist_sq_base]; nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]

lemma bdyV2_r2bUnitCircle_coords (t : ℝ) :
    (r2bUnitCircle t : Euc 2) 0 = Real.cos t ∧ (r2bUnitCircle t : Euc 2) 1 = Real.sin t := by
  simp [r2bUnitCircle, rotAngle2D, torusBaseE0]

lemma bdyV2_r2bUnitCircle_eq_rotBase (t : ℝ) :
    (r2bUnitCircle t : Euc 2) = rotAngle2D t torusBaseE0 := by
  ext i; fin_cases i <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0]

lemma bdyV2_neg_r2bUnitCircle_eq_rotAnti (t : ℝ) :
    -(r2bUnitCircle t : Euc 2) = rotAngle2D t torusAntiE0 := by
  ext i; fin_cases i <;> simp [bdyV2_r2bUnitCircle_coords, rotAngle2D, torusAntiE0]

lemma bdyV2_rotAngle2D_ortho (ancPos : Bool) (α : ℝ) :
    rotAngle2D α (bdyV2Ortho ancPos).1 =
      WithLp.toLp 2 ![-(bdyV2AncSgn ancPos * Real.sin α), bdyV2AncSgn ancPos * Real.cos α] := by
  cases ancPos <;> ext i <;> fin_cases i <;> simp [rotAngle2D, bdyV2Ortho, bdyV2AncSgn, s32cOrthoS1]

/-- Unified signed `C^∞` torus slice chart `q = ![α, y, x, s] ↦ torusThickMap ...`:
- `q 0 = α` is angle along the attaching circle around `bdyV2Ortho ancPos`,
- `q 1 = y` is angle along the dual `S¹` factor around `torusAntiE0 = (-1, 0)`,
- `q 2 = x` is angle of `v_tor` around `torusBaseE0` (`isB = false`) or `torusAntiE0` (`isB = true`),
- `q 3 = s = ‖v_tor‖ - 1`. -/
def bdyV2_tau (isB ancPos : Bool) (q : Euc4) : Euc4 :=
  let uα : Euc 2 := rotAngle2D (q 0) (bdyV2Ortho ancPos).1
  let dφ : Euc 2 := -(r2bUnitCircle (q 1) : Euc 2)
  let nv : Euc 2 := ((1 + q 3) * bdyV2NormSgn isB) • (r2bUnitCircle (q 2) : Euc 2)
  if isB then torusThickMap dφ uα nv else torusThickMap uα dφ nv

/-- Open target domain of `bdyV2_tau isB ancPos` in `Euc4`. -/
def bdyV2_tauDom (isB ancPos : Bool) : Set Euc4 :=
  {z : Euc4 |
    z ∈ r2bTorusUnpackDom ∧
    0 < bdyV2AncSgn ancPos * (if isB then r2bTorusUnpackPhi z else r2bTorusUnpackTheta z) 1 ∧
    (if isB then r2bTorusUnpackTheta z else r2bTorusUnpackPhi z) 0 < 0 ∧
    0 < bdyV2NormSgn isB * (r2bTorusUnpackV z) 0 ∧
    (1 / 2 : ℝ) < ‖r2bTorusUnpackV z‖ ∧
    ‖r2bTorusUnpackV z‖ < 3 / 2}

/-- Closed-form `C^∞` inverse of `bdyV2_tau isB ancPos` on `bdyV2_tauDom isB ancPos`. -/
def bdyV2_tau_inv (isB ancPos : Bool) (z : Euc4) : Euc4 :=
  let wu := if isB then r2bTorusUnpackPhi z else r2bTorusUnpackTheta z
  let wd := if isB then r2bTorusUnpackTheta z else r2bTorusUnpackPhi z
  let wv := r2bTorusUnpackV z
  WithLp.toLp 2
    ![-Real.arcsin (bdyV2AncSgn ancPos * wu 0),
      -Real.arcsin (wd 1),
      Real.arcsin (bdyV2NormSgn isB * wv 1 / ‖wv‖),
      ‖wv‖ - 1]

private lemma bdyV2_contDiff_toLp2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f0 f1 : X → ℝ} (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) :
    ContDiff ℝ ∞ (fun x => (WithLp.toLp 2 ![f0 x, f1 x] : Euc 2)) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp <|
    contDiff_pi.mpr fun i => by fin_cases i <;> assumption

private lemma bdyV2_contDiff_r2bUnitCircle :
    ContDiff ℝ ∞ (fun t : ℝ => (r2bUnitCircle t : Euc 2)) := by
  have hEq : (fun t : ℝ => (r2bUnitCircle t : Euc 2)) =
      fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t] :=
    funext fun t => by ext i; fin_cases i <;> simp [bdyV2_r2bUnitCircle_coords]
  rw [hEq]; exact bdyV2_contDiff_toLp2 Real.contDiff_cos Real.contDiff_sin

private lemma bdyV2_contDiff_torusThickMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {fθ fφ fv : X → Euc 2}
    (hθ : ContDiff ℝ ∞ fθ) (hφ : ContDiff ℝ ∞ fφ) (hv : ContDiff ℝ ∞ fv) :
    ContDiff ℝ ∞ (fun x => torusThickMap (fθ x) (fφ x) (fv x)) := by
  unfold torusThickMap
  have hv0 : ContDiff ℝ ∞ (fun x => (fv x) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv
  have hv1 : ContDiff ℝ ∞ (fun x => (fv x) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul hv0)).smul hθ).prodMk
     ((contDiff_const.add (contDiff_const.mul hv1)).smul hφ))

lemma bdyV2_tau_contDiff (isB ancPos : Bool) : ContDiff ℝ ∞ (bdyV2_tau isB ancPos) := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun q : Euc4 => q i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hu : ContDiff ℝ ∞ (fun q : Euc4 => rotAngle2D (q 0) (bdyV2Ortho ancPos).1) := by
    have hEq : (fun q : Euc4 => rotAngle2D (q 0) (bdyV2Ortho ancPos).1) =
        fun q => WithLp.toLp 2
          ![-(bdyV2AncSgn ancPos * Real.sin (q 0)), bdyV2AncSgn ancPos * Real.cos (q 0)] :=
      funext fun q => bdyV2_rotAngle2D_ortho ancPos (q 0)
    rw [hEq]
    exact bdyV2_contDiff_toLp2
      (contDiff_const.mul (Real.contDiff_sin.comp (hp 0))).neg
      (contDiff_const.mul (Real.contDiff_cos.comp (hp 0)))
  have hd : ContDiff ℝ ∞ (fun q : Euc4 => -(r2bUnitCircle (q 1) : Euc 2)) :=
    (bdyV2_contDiff_r2bUnitCircle.comp (hp 1)).neg
  have hv : ContDiff ℝ ∞ (fun q : Euc4 =>
      ((1 + q 3) * bdyV2NormSgn isB) • (r2bUnitCircle (q 2) : Euc 2)) :=
    ((contDiff_const.add (hp 3)).mul contDiff_const).smul (bdyV2_contDiff_r2bUnitCircle.comp (hp 2))
  unfold bdyV2_tau
  cases isB
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact bdyV2_contDiff_torusThickMap hu hd hv
  · simp only [↓reduceIte]; exact bdyV2_contDiff_torusThickMap hd hu hv

private lemma bdyV2_contDiffOn_unpackTheta :
    ContDiffOn ℝ ∞ r2bTorusUnpackTheta r2bTorusUnpackDom := fun z hz =>
  (((euc4FstCLM.contDiff.contDiffAt.norm ℝ hz.1).inv (norm_ne_zero_iff.mpr hz.1)).smul
    euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt

private lemma bdyV2_contDiffOn_unpackPhi :
    ContDiffOn ℝ ∞ r2bTorusUnpackPhi r2bTorusUnpackDom := fun z hz =>
  (((euc4SndCLM.contDiff.contDiffAt.norm ℝ hz.2).inv (norm_ne_zero_iff.mpr hz.2)).smul
    euc4SndCLM.contDiff.contDiffAt).contDiffWithinAt

lemma bdyV2_tauDom_isOpen (isB ancPos : Bool) : IsOpen (bdyV2_tauDom isB ancPos) := by
  have hθ_c : ContinuousOn r2bTorusUnpackTheta r2bTorusUnpackDom :=
    bdyV2_contDiffOn_unpackTheta.continuousOn
  have hφ_c : ContinuousOn r2bTorusUnpackPhi r2bTorusUnpackDom :=
    bdyV2_contDiffOn_unpackPhi.continuousOn
  have hv_c : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom :=
    contDiffOn_r2bTorusUnpackV.continuousOn
  have hwu_c : ContinuousOn (fun z => if isB then r2bTorusUnpackPhi z else r2bTorusUnpackTheta z)
      r2bTorusUnpackDom := by cases isB; exact hθ_c; exact hφ_c
  have hwd_c : ContinuousOn (fun z => if isB then r2bTorusUnpackTheta z else r2bTorusUnpackPhi z)
      r2bTorusUnpackDom := by cases isB; exact hφ_c; exact hθ_c
  have h1 : IsOpen (r2bTorusUnpackDom ∩ {z | 0 < bdyV2AncSgn ancPos *
      (if isB then r2bTorusUnpackPhi z else r2bTorusUnpackTheta z) 1}) :=
    (continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hwu_c)).isOpen_inter_preimage
      r2bTorusUnpackDom_isOpen isOpen_Ioi
  have h2 : IsOpen (r2bTorusUnpackDom ∩ {z |
      (if isB then r2bTorusUnpackTheta z else r2bTorusUnpackPhi z) 0 < 0}) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hwd_c).isOpen_inter_preimage
      r2bTorusUnpackDom_isOpen isOpen_Iio
  have h3 : IsOpen (r2bTorusUnpackDom ∩ {z | 0 < bdyV2NormSgn isB * (r2bTorusUnpackV z) 0}) :=
    (continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hv_c)).isOpen_inter_preimage
      r2bTorusUnpackDom_isOpen isOpen_Ioi
  have h4 : IsOpen (r2bTorusUnpackDom ∩ {z | (1 / 2 : ℝ) < ‖r2bTorusUnpackV z‖}) :=
    hv_c.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Ioi
  have h5 : IsOpen (r2bTorusUnpackDom ∩ {z | ‖r2bTorusUnpackV z‖ < 3 / 2}) :=
    hv_c.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
  have heq : bdyV2_tauDom isB ancPos =
      (r2bTorusUnpackDom ∩ {z | 0 < bdyV2AncSgn ancPos *
        (if isB then r2bTorusUnpackPhi z else r2bTorusUnpackTheta z) 1}) ∩
      (r2bTorusUnpackDom ∩ {z | (if isB then r2bTorusUnpackTheta z else r2bTorusUnpackPhi z) 0 < 0}) ∩
      (r2bTorusUnpackDom ∩ {z | 0 < bdyV2NormSgn isB * (r2bTorusUnpackV z) 0}) ∩
      (r2bTorusUnpackDom ∩ {z | (1 / 2 : ℝ) < ‖r2bTorusUnpackV z‖}) ∩
      (r2bTorusUnpackDom ∩ {z | ‖r2bTorusUnpackV z‖ < 3 / 2}) := by
    ext z; simp only [bdyV2_tauDom, mem_inter_iff, mem_ofPred_eq]; tauto
  rw [heq]; exact (((h1.inter h2).inter h3).inter h4).inter h5

private lemma bdyV2_euc2_coord_abs_lt_one {w : Euc 2} (hn : ‖w‖ = 1) {i j : Fin 2} (hij : i ≠ j)
    (hj : w j ≠ 0) : |w i| < 1 := by
  have hsq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hn
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hpos : 0 < w j ^ 2 := sq_pos_of_ne_zero hj
  have hlt : w i ^ 2 < 1 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change w 0 ^ 2 < 1; change 0 < w 1 ^ 2 at hpos; linarith
    · change w 1 ^ 2 < 1; change 0 < w 0 ^ 2 at hpos; linarith
    · exact absurd rfl hij
  rw [abs_lt]; constructor <;> nlinarith

lemma bdyV2_tau_inv_contDiffOn (isB ancPos : Bool) :
    ContDiffOn ℝ ∞ (bdyV2_tau_inv isB ancPos) (bdyV2_tauDom isB ancPos) := by
  intro z hz
  have hz_nhds : r2bTorusUnpackDom ∈ 𝓝 z := r2bTorusUnpackDom_isOpen.mem_nhds hz.1
  have hθ_at : ContDiffAt ℝ ∞ r2bTorusUnpackTheta z :=
    bdyV2_contDiffOn_unpackTheta.contDiffAt hz_nhds
  have hφ_at : ContDiffAt ℝ ∞ r2bTorusUnpackPhi z :=
    bdyV2_contDiffOn_unpackPhi.contDiffAt hz_nhds
  have hv_at : ContDiffAt ℝ ∞ r2bTorusUnpackV z :=
    contDiffOn_r2bTorusUnpackV.contDiffAt hz_nhds
  let wu : Euc4 → Euc 2 := fun x => if isB then r2bTorusUnpackPhi x else r2bTorusUnpackTheta x
  let wd : Euc4 → Euc 2 := fun x => if isB then r2bTorusUnpackTheta x else r2bTorusUnpackPhi x
  have hwu_at : ContDiffAt ℝ ∞ wu z := by cases isB <;> simpa [wu] using ‹_›
  have hwd_at : ContDiffAt ℝ ∞ wd z := by cases isB <;> simpa [wd] using ‹_›
  have hθ_n : ‖r2bTorusUnpackTheta z‖ = 1 := by
    dsimp only [r2bTorusUnpackTheta]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1.1)]
  have hφ_n : ‖r2bTorusUnpackPhi z‖ = 1 := by
    dsimp only [r2bTorusUnpackPhi]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1.2)]
  have hwu_n : ‖wu z‖ = 1 := by cases isB <;> simpa [wu] using ‹_›
  have hwd_n : ‖wd z‖ = 1 := by cases isB <;> simpa [wd] using ‹_›
  have hv_pos : 0 < ‖r2bTorusUnpackV z‖ := by linarith [hz.2.2.2.2.1]
  have hv_ne : r2bTorusUnpackV z ≠ 0 := norm_pos_iff.mp hv_pos
  have ha_abs : |bdyV2AncSgn ancPos * (wu z) 0| < 1 := by
    have hsgn : |bdyV2AncSgn ancPos| = 1 := by cases ancPos <;> simp [bdyV2AncSgn]
    have hwu1_ne : (wu z) 1 ≠ 0 := fun h0 => by
      have := hz.2.1; change 0 < bdyV2AncSgn ancPos * (wu z) 1 at this; rw [h0, mul_zero] at this; linarith
    rw [abs_mul, hsgn, one_mul]
    exact bdyV2_euc2_coord_abs_lt_one hwu_n (by decide) hwu1_ne
  have hd_abs : |(wd z) 1| < 1 :=
    bdyV2_euc2_coord_abs_lt_one hwd_n (by decide) (ne_of_lt hz.2.2.1)
  have hx_abs : |bdyV2NormSgn isB * (r2bTorusUnpackV z) 1 / ‖r2bTorusUnpackV z‖| < 1 := by
    have hsgn : |bdyV2NormSgn isB| = 1 := by cases isB <;> simp [bdyV2NormSgn]
    have hv0_ne : (r2bTorusUnpackV z) 0 ≠ 0 := fun h0 => by
      have := hz.2.2.2.1; rw [h0, mul_zero] at this; linarith
    have hsq : (r2bTorusUnpackV z) 0 ^ 2 + (r2bTorusUnpackV z) 1 ^ 2 = ‖r2bTorusUnpackV z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [abs_div, abs_mul, hsgn, one_mul, abs_of_pos hv_pos, div_lt_one hv_pos]
    have : (r2bTorusUnpackV z) 1 ^ 2 < ‖r2bTorusUnpackV z‖ ^ 2 := by nlinarith [sq_pos_of_ne_zero hv0_ne]
    rw [abs_lt]; constructor <;> nlinarith
  have h0 : ContDiffAt ℝ ∞ (fun x => -Real.arcsin (bdyV2AncSgn ancPos * (wu x) 0)) z :=
    ((Real.contDiffAt_arcsin (abs_lt.mp ha_abs).1.ne' (abs_lt.mp ha_abs).2.ne).comp z
      (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z hwu_at))).neg
  have h1 : ContDiffAt ℝ ∞ (fun x => -Real.arcsin ((wd x) 1)) z :=
    ((Real.contDiffAt_arcsin (abs_lt.mp hd_abs).1.ne' (abs_lt.mp hd_abs).2.ne).comp z
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hwd_at)).neg
  have h2_arg : ContDiffAt ℝ ∞ (fun x =>
      bdyV2NormSgn isB * (r2bTorusUnpackV x) 1 / ‖r2bTorusUnpackV x‖) z :=
    (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hv_at)).div
      (hv_at.norm ℝ hv_ne) hv_pos.ne'
  have h2 : ContDiffAt ℝ ∞ (fun x =>
      Real.arcsin (bdyV2NormSgn isB * (r2bTorusUnpackV x) 1 / ‖r2bTorusUnpackV x‖)) z := by
    have ha : ContDiffAt ℝ ∞ Real.arcsin
        (bdyV2NormSgn isB * (r2bTorusUnpackV z) 1 / ‖r2bTorusUnpackV z‖) :=
      Real.contDiffAt_arcsin (abs_lt.mp hx_abs).1.ne' (abs_lt.mp hx_abs).2.ne
    exact ContDiffAt.comp (g := Real.arcsin) z ha h2_arg
  have h3 : ContDiffAt ℝ ∞ (fun x => ‖r2bTorusUnpackV x‖ - 1) z :=
    (hv_at.norm ℝ hv_ne).sub contDiffAt_const
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp z <|
    contDiffAt_pi.mpr fun i => by fin_cases i <;> assumption).contDiffWithinAt

lemma bdyV2_tau_mem_tauDom_and_leftInv (isB ancPos : Bool) {q : Euc4}
    (hq0 : |q 0| < Real.pi / 2) (hq1 : |q 1| < Real.pi / 2)
    (hq2 : |q 2| < Real.pi / 2) (hq3 : |q 3| < 1 / 2) :
    bdyV2_tau isB ancPos q ∈ bdyV2_tauDom isB ancPos ∧
    bdyV2_tau_inv isB ancPos (bdyV2_tau isB ancPos q) = q := by
  have h1s_pos : 0 < 1 + q 3 := by linarith [(abs_lt.mp hq3).1]
  have h1s_lo : 1 / 2 < 1 + q 3 := by linarith [(abs_lt.mp hq3).1]
  have h1s_hi : 1 + q 3 < 3 / 2 := by linarith [(abs_lt.mp hq3).2]
  have hsgn_a_sq : bdyV2AncSgn ancPos * bdyV2AncSgn ancPos = 1 := by
    cases ancPos <;> simp [bdyV2AncSgn]
  have hsgn_v_sq : bdyV2NormSgn isB * bdyV2NormSgn isB = 1 := by
    cases isB <;> simp [bdyV2NormSgn]
  have hsgn_v_abs : |bdyV2NormSgn isB| = 1 := by cases isB <;> simp [bdyV2NormSgn]
  let uα : BoundaryS1 := ⟨rotAngle2D (q 0) (bdyV2Ortho ancPos).1, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
  let dφ : BoundaryS1 := ⟨-(r2bUnitCircle (q 1) : Euc 2), by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
  let nv : Euc 2 := ((1 + q 3) * bdyV2NormSgn isB) • (r2bUnitCircle (q 2) : Euc 2)
  have hnv_norm : ‖nv‖ = 1 + q 3 := by
    dsimp only [nv]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos h1s_pos, hsgn_v_abs, mul_one,
      norm_eq_one_of_boundaryS1, mul_one]
  have hnv_gt : ∀ i : Fin 2, -4 < nv i := fun i => by
    have := PiLp.norm_apply_le nv i; rw [Real.norm_eq_abs, hnv_norm] at this
    linarith [(abs_le.mp this).1]
  have hunp : bdyV2_tau isB ancPos q ∈ r2bTorusUnpackDom ∧
      r2bTorusUnpackV (bdyV2_tau isB ancPos q) = nv ∧
      (if isB then r2bTorusUnpackPhi (bdyV2_tau isB ancPos q)
        else r2bTorusUnpackTheta (bdyV2_tau isB ancPos q)) = uα.1 ∧
      (if isB then r2bTorusUnpackTheta (bdyV2_tau isB ancPos q)
        else r2bTorusUnpackPhi (bdyV2_tau isB ancPos q)) = dφ.1 := by
    cases isB
    · obtain ⟨h1, h2, h3, h4⟩ := r2bTorusUnpack_torusThickMap (θ := uα) (φ := dφ) (hnv_gt 0) (hnv_gt 1)
      exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := r2bTorusUnpack_torusThickMap (θ := dφ) (φ := uα) (hnv_gt 0) (hnv_gt 1)
      exact ⟨h1, h2, h4, h3⟩
  have hc0 : 0 < Real.cos (q 0) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hq0)
  have hc1 : 0 < Real.cos (q 1) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hq1)
  have hc2 : 0 < Real.cos (q 2) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hq2)
  have hu_coords : uα.1 0 = -(bdyV2AncSgn ancPos * Real.sin (q 0)) ∧
      uα.1 1 = bdyV2AncSgn ancPos * Real.cos (q 0) := by
    change (rotAngle2D (q 0) (bdyV2Ortho ancPos).1) 0 = _ ∧
      (rotAngle2D (q 0) (bdyV2Ortho ancPos).1) 1 = _
    rw [bdyV2_rotAngle2D_ortho]; simp
  have hd_coords : dφ.1 0 = -Real.cos (q 1) ∧ dφ.1 1 = -Real.sin (q 1) := by
    simp [dφ, bdyV2_r2bUnitCircle_coords]
  have hnv_coords : nv 0 = (1 + q 3) * bdyV2NormSgn isB * Real.cos (q 2) ∧
      nv 1 = (1 + q 3) * bdyV2NormSgn isB * Real.sin (q 2) := by
    simp [nv, bdyV2_r2bUnitCircle_coords]
  refine ⟨⟨hunp.1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hunp.2.2.1, hu_coords.2, ← mul_assoc, hsgn_a_sq, one_mul]; exact hc0
  · rw [hunp.2.2.2, hd_coords.1]; linarith
  · rw [hunp.2.1, hnv_coords.1,
      show bdyV2NormSgn isB * ((1 + q 3) * bdyV2NormSgn isB * Real.cos (q 2)) =
        (bdyV2NormSgn isB * bdyV2NormSgn isB) * ((1 + q 3) * Real.cos (q 2)) by ring,
      hsgn_v_sq, one_mul]
    exact mul_pos h1s_pos hc2
  · rw [hunp.2.1, hnv_norm]; exact h1s_lo
  · rw [hunp.2.1, hnv_norm]; exact h1s_hi
  · unfold bdyV2_tau_inv
    dsimp only
    rw [hunp.2.2.1, hunp.2.2.2, hunp.2.1, hnv_norm]
    ext i; fin_cases i
    · change -Real.arcsin (bdyV2AncSgn ancPos * uα.1 0) = q 0
      rw [hu_coords.1, show bdyV2AncSgn ancPos * -(bdyV2AncSgn ancPos * Real.sin (q 0)) =
        -(bdyV2AncSgn ancPos * bdyV2AncSgn ancPos * Real.sin (q 0)) by ring,
        hsgn_a_sq, one_mul, Real.arcsin_neg, neg_neg,
        Real.arcsin_sin (abs_lt.mp hq0).1.le (abs_lt.mp hq0).2.le]
    · change -Real.arcsin (dφ.1 1) = q 1
      rw [hd_coords.2, Real.arcsin_neg, neg_neg,
        Real.arcsin_sin (abs_lt.mp hq1).1.le (abs_lt.mp hq1).2.le]
    · change Real.arcsin (bdyV2NormSgn isB * nv 1 / (1 + q 3)) = q 2
      rw [hnv_coords.2,
        show bdyV2NormSgn isB * ((1 + q 3) * bdyV2NormSgn isB * Real.sin (q 2)) =
          (1 + q 3) * ((bdyV2NormSgn isB * bdyV2NormSgn isB) * Real.sin (q 2)) by ring,
        hsgn_v_sq, one_mul, mul_div_cancel_left₀ _ h1s_pos.ne',
        Real.arcsin_sin (abs_lt.mp hq2).1.le (abs_lt.mp hq2).2.le]
    · change (1 + q 3) - 1 = q 3; ring

lemma bdyV2_tau_rightInv (isB ancPos : Bool) {z : Euc4} (hz : z ∈ bdyV2_tauDom isB ancPos) :
    bdyV2_tau isB ancPos (bdyV2_tau_inv isB ancPos z) = z := by
  have hsgn_a_sq : bdyV2AncSgn ancPos * bdyV2AncSgn ancPos = 1 := by
    cases ancPos <;> simp [bdyV2AncSgn]
  have hsgn_v_sq : bdyV2NormSgn isB * bdyV2NormSgn isB = 1 := by
    cases isB <;> simp [bdyV2NormSgn]
  have hsgn_a_abs : |bdyV2AncSgn ancPos| = 1 := by cases ancPos <;> simp [bdyV2AncSgn]
  have hsgn_v_abs : |bdyV2NormSgn isB| = 1 := by cases isB <;> simp [bdyV2NormSgn]
  let wu := if isB then r2bTorusUnpackPhi z else r2bTorusUnpackTheta z
  let wd := if isB then r2bTorusUnpackTheta z else r2bTorusUnpackPhi z
  let wv := r2bTorusUnpackV z
  have hθ_n : ‖r2bTorusUnpackTheta z‖ = 1 := by
    dsimp only [r2bTorusUnpackTheta]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1.1)]
  have hφ_n : ‖r2bTorusUnpackPhi z‖ = 1 := by
    dsimp only [r2bTorusUnpackPhi]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1.2)]
  have hwu_n : ‖wu‖ = 1 := by cases isB <;> simpa [wu] using ‹_›
  have hwd_n : ‖wd‖ = 1 := by cases isB <;> simpa [wd] using ‹_›
  have hwv_pos : 0 < ‖wv‖ := by linarith [hz.2.2.2.2.1]
  have hwu_eq : rotAngle2D (-Real.arcsin (bdyV2AncSgn ancPos * wu 0)) (bdyV2Ortho ancPos).1 = wu := by
    have hsq : wu 0 ^ 2 + wu 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) hwu_n; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have habs : |bdyV2AncSgn ancPos * wu 0| ≤ 1 := by
      rw [abs_mul, hsgn_a_abs, one_mul]
      simpa [Real.norm_eq_abs, hwu_n] using PiLp.norm_apply_le wu 0
    rw [bdyV2_rotAngle2D_ortho]
    ext i; fin_cases i
    · change -(bdyV2AncSgn ancPos * Real.sin (-Real.arcsin (bdyV2AncSgn ancPos * wu 0))) = wu 0
      rw [Real.sin_neg, Real.sin_arcsin (abs_le.mp habs).1 (abs_le.mp habs).2,
        mul_neg, neg_neg, ← mul_assoc, hsgn_a_sq, one_mul]
    · change bdyV2AncSgn ancPos * Real.cos (-Real.arcsin (bdyV2AncSgn ancPos * wu 0)) = wu 1
      rw [Real.cos_neg, Real.cos_arcsin]
      have h1 : 1 - (bdyV2AncSgn ancPos * wu 0) ^ 2 = (bdyV2AncSgn ancPos * wu 1) ^ 2 := by
        rw [mul_pow, mul_pow, show bdyV2AncSgn ancPos ^ 2 = 1 by nlinarith [hsgn_a_sq]]; linarith
      rw [h1, Real.sqrt_sq hz.2.1.le, ← mul_assoc, hsgn_a_sq, one_mul]
  have hwd_eq : -(r2bUnitCircle (-Real.arcsin (wd 1)) : Euc 2) = wd := by
    have hsq : wd 0 ^ 2 + wd 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) hwd_n; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have habs : |wd 1| ≤ 1 := by simpa [Real.norm_eq_abs, hwd_n] using PiLp.norm_apply_le wd 1
    ext i; fin_cases i
    · show -((r2bUnitCircle (-Real.arcsin (wd 1)) : Euc 2) 0) = wd 0
      rw [(bdyV2_r2bUnitCircle_coords _).1, Real.cos_neg, Real.cos_arcsin,
        show 1 - wd 1 ^ 2 = (-wd 0) ^ 2 by linarith, Real.sqrt_sq (by linarith [hz.2.2.1]), neg_neg]
    · show -((r2bUnitCircle (-Real.arcsin (wd 1)) : Euc 2) 1) = wd 1
      rw [(bdyV2_r2bUnitCircle_coords _).2, Real.sin_neg,
        Real.sin_arcsin (abs_le.mp habs).1 (abs_le.mp habs).2, neg_neg]
  have hwv_eq : ((1 + (‖wv‖ - 1)) * bdyV2NormSgn isB) •
      (r2bUnitCircle (Real.arcsin (bdyV2NormSgn isB * wv 1 / ‖wv‖)) : Euc 2) = wv := by
    have hsq : wv 0 ^ 2 + wv 1 ^ 2 = ‖wv‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have habs : |bdyV2NormSgn isB * wv 1 / ‖wv‖| ≤ 1 := by
      rw [abs_div, abs_mul, hsgn_v_abs, one_mul, abs_of_pos hwv_pos, div_le_one hwv_pos]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le wv 1
    rw [add_sub_cancel]
    have hsg2 : bdyV2NormSgn isB ^ 2 = 1 := by nlinarith [hsgn_v_sq]
    ext i; fin_cases i
    · show (‖wv‖ * bdyV2NormSgn isB) * (r2bUnitCircle (Real.arcsin (bdyV2NormSgn isB * wv 1 / ‖wv‖)) : Euc 2) 0 = wv 0
      rw [(bdyV2_r2bUnitCircle_coords _).1, Real.cos_arcsin,
        show 1 - (bdyV2NormSgn isB * wv 1 / ‖wv‖) ^ 2 = (bdyV2NormSgn isB * wv 0 / ‖wv‖) ^ 2 by
          field_simp [hwv_pos.ne']; rw [hsg2]; linarith,
        Real.sqrt_sq (div_nonneg hz.2.2.2.1.le hwv_pos.le)]
      field_simp [hwv_pos.ne']; rw [hsg2, one_mul]
    · show (‖wv‖ * bdyV2NormSgn isB) * (r2bUnitCircle (Real.arcsin (bdyV2NormSgn isB * wv 1 / ‖wv‖)) : Euc 2) 1 = wv 1
      rw [(bdyV2_r2bUnitCircle_coords _).2, Real.sin_arcsin (abs_le.mp habs).1 (abs_le.mp habs).2]
      field_simp [hwv_pos.ne']; rw [hsg2, one_mul]
  let q : Euc4 := bdyV2_tau_inv isB ancPos z
  have hq0 : q 0 = -Real.arcsin (bdyV2AncSgn ancPos * wu 0) := rfl
  have hq1 : q 1 = -Real.arcsin (wd 1) := rfl
  have hq2 : q 2 = Real.arcsin (bdyV2NormSgn isB * wv 1 / ‖wv‖) := rfl
  have hq3 : q 3 = ‖wv‖ - 1 := rfl
  change bdyV2_tau isB ancPos q = z
  unfold bdyV2_tau; dsimp only
  rw [hq0, hq1, hq2, hq3, hwu_eq, hwd_eq, hwv_eq]
  cases isB
  · simpa [wu, wd, wv] using r2bTorusUnpack_reconstruct hz.1
  · simpa [wu, wd, wv] using r2bTorusUnpack_reconstruct hz.1

/-- On `s = 0`, `bdyV2_tau isB ancPos ![α, (1/8)*v₀, (1/8)*v₁, 0]` equals `torusBasisAMap` / `torusBasisBMap`! -/
lemma bdyV2_tau_basis_eq (isB ancPos : Bool) (α : ℝ) (v : ClosedD2) :
    let uα : BoundaryS1 := ⟨rotAngle2D α (bdyV2Ortho ancPos).1, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
    let p_att : attachingRegion := ⟨(⟨uα.1, sphere_subset_closedBall uα.2⟩, v), uα.2⟩
    bdyV2_tau isB ancPos
        (WithLp.toLp 2 ![α, (1 / 8 : ℝ) * (v.1 : Euc 2) 0, (1 / 8 : ℝ) * (v.1 : Euc 2) 1, 0]) =
      if isB then torusBasisBMap p_att else torusBasisAMap p_att := by
  intro uα p_att
  cases isB
  · change torusThickMap (rotAngle2D α (bdyV2Ortho ancPos).1)
        (-(r2bUnitCircle ((1 / 8 : ℝ) * (v.1 : Euc 2) 0) : Euc 2))
        (((1 + 0) * 1) • (r2bUnitCircle ((1 / 8 : ℝ) * (v.1 : Euc 2) 1) : Euc 2)) =
      torusBasisAMap p_att
    rw [show (1 + 0 : ℝ) * 1 = 1 by norm_num, one_smul,
      bdyV2_neg_r2bUnitCircle_eq_rotAnti, bdyV2_r2bUnitCircle_eq_rotBase]; rfl
  · change torusThickMap (-(r2bUnitCircle ((1 / 8 : ℝ) * (v.1 : Euc 2) 0) : Euc 2))
        (rotAngle2D α (bdyV2Ortho ancPos).1)
        (((1 + 0) * (-1)) • (r2bUnitCircle ((1 / 8 : ℝ) * (v.1 : Euc 2) 1) : Euc 2)) =
      torusBasisBMap p_att
    rw [show (1 + 0 : ℝ) * (-1) = (-1 : ℝ) by norm_num, neg_one_smul,
      bdyV2_neg_r2bUnitCircle_eq_rotAnti, bdyV2_neg_r2bUnitCircle_eq_rotAnti]; rfl

/-- Exact characterization of `modelPuncturedTorus4D` in signed slice coordinates (`|q 1| < π/2, |q 3| < 1/2`):
`bdyV2_tau isB ancPos q ∈ modelPuncturedTorus4D ↔ q 3 ≤ 0`! -/
lemma bdyV2_tau_mem_modelPunc_iff (isB ancPos : Bool) {q : Euc4}
    (hq1 : |q 1| < Real.pi / 2) (hq3 : |q 3| < 1 / 2) :
    bdyV2_tau isB ancPos q ∈ modelPuncturedTorus4D ↔ q 3 ≤ 0 := by
  have h1s_pos : 0 < 1 + q 3 := by linarith [(abs_lt.mp hq3).1]
  have hsgn_v_abs : |bdyV2NormSgn isB| = 1 := by cases isB <;> simp [bdyV2NormSgn]
  let uα : BoundaryS1 := ⟨rotAngle2D (q 0) (bdyV2Ortho ancPos).1, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
  let dφ : BoundaryS1 := ⟨-(r2bUnitCircle (q 1) : Euc 2), by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
  let nv : Euc 2 := ((1 + q 3) * bdyV2NormSgn isB) • (r2bUnitCircle (q 2) : Euc 2)
  have hnv_norm : ‖nv‖ = 1 + q 3 := by
    dsimp only [nv]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos h1s_pos, hsgn_v_abs, mul_one,
      norm_eq_one_of_boundaryS1, mul_one]
  have hd_dist : (2 : ℝ) < ‖dφ.1 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hc : 0 < Real.cos (q 1) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hq1)
    have hcs := Real.cos_sq_add_sin_sq (q 1)
    simp only [dφ, bdyV2_r2bUnitCircle_coords, torusBaseE0, PiLp.sub_apply, PiLp.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith
  constructor
  · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, _⟩, hEq⟩
    have hv_gt : ∀ i : Fin 2, -4 < (v.1 : Euc 2) i := fun i => by
      have := (PiLp.norm_apply_le v.1 i).trans (mem_closedBall_zero_iff.mp v.2)
      rw [Real.norm_eq_abs] at this; linarith [(abs_le.mp this).1]
    have hnv_gt : ∀ i : Fin 2, -4 < nv i := fun i => by
      have := PiLp.norm_apply_le nv i; rw [Real.norm_eq_abs, hnv_norm] at this
      linarith [(abs_le.mp this).1, (abs_lt.mp hq3).2]
    have hv_eq : r2bTorusUnpackV (bdyV2_tau isB ancPos q) = v.1 := by
      rw [← hEq]; exact (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (hv_gt 0) (hv_gt 1)).2.1
    have hnv_eq : r2bTorusUnpackV (bdyV2_tau isB ancPos q) = nv := by
      cases isB
      · exact (r2bTorusUnpack_torusThickMap (θ := uα) (φ := dφ) (hnv_gt 0) (hnv_gt 1)).2.1
      · exact (r2bTorusUnpack_torusThickMap (θ := dφ) (φ := uα) (hnv_gt 0) (hnv_gt 1)).2.1
    have hle1 : ‖nv‖ ≤ 1 := by rw [← hnv_eq, hv_eq]; exact mem_closedBall_zero_iff.mp v.2
    linarith [hnv_norm]
  · intro hle0
    have hnv_cb : nv ∈ ClosedD2 := by rw [ClosedD2, mem_closedBall_zero_iff, hnv_norm]; linarith
    cases isB
    · refine ⟨((uα, dφ), ⟨nv, hnv_cb⟩), ⟨?_, trivial⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ ‖uα.1 - torusBaseE0‖ ^ 2 + ‖dφ.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖uα.1 - torusBaseE0‖]
    · refine ⟨((dφ, uα), ⟨nv, hnv_cb⟩), ⟨?_, trivial⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ ‖dφ.1 - torusBaseE0‖ ^ 2 + ‖uα.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖uα.1 - torusBaseE0‖]

end SignedTorusSliceChart

#print axioms bdyV2_star_shaped_ray_disjoint_of_deriv_near_id
#print axioms bdyV2_near_id_ivt_zero
#print axioms bdyV2_open_inv_of_injOn
#print axioms bdyV2_open_inv_euc4_of_injOn
#print axioms bdyV2_tau_contDiff
#print axioms bdyV2_tauDom_isOpen
#print axioms bdyV2_tau_inv_contDiffOn
#print axioms bdyV2_tau_mem_tauDom_and_leftInv
#print axioms bdyV2_tau_rightInv
#print axioms bdyV2_tau_basis_eq
#print axioms bdyV2_tau_mem_modelPunc_iff

end Poincare4DModern.Core
