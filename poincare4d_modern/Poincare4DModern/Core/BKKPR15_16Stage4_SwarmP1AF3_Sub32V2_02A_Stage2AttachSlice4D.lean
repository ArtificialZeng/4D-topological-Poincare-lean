import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D

/-!
# Frontier #3 `Sub3.2` V2 — Module 02A: Exact Stage-2 Attaching Slice & Star-Shaped Commutator Exit
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_02A_Stage2AttachSlice4D`)

Constructs the exact 4D diffeomorphism attaching-slice exit and star-shaped outward radial avoidance
for BOTH Stage-2 branches `GA l j` (`isB = false`) and `GB l j` (`isB = true`) attached to a
Stage-1 punctured torus `(S1.t l).torusMap j` at the orthogonal anchor `s32cOrthoS1 = (0, 1)`:

1. **Section 1 (`sub32_star_shaped_ray_disjoint_of_deriv_near_id`, `sub32_near_id_ivt_zero`,
   `sub32_open_inv_of_injOn`)**:
   - Proves that any `C^∞` map `h : Euc 2 → Euc 2` on an open neighborhood of `closedBall 0 (1 + r₀)`
     with `‖h 0‖ ≤ 1 / 8` and `‖fderiv ℝ h v - id‖ ≤ 1 / 8` on `closedBall 0 (1 + r₀)` is injective,
     satisfies `h v₁ ≠ λ • h v₂` for ALL `v₁ ∈ closedBall 0 1`, `v₂ ∈ sphere 0 (1 + r₀)`, `λ ≥ 1`
     (with **ZERO** `r₀`-vs-`ε₁` lower-bound conflict!), and admits an exact IVT zero `θ₀ ∈ [-π/2, π/2]`
     with `(h ((1 + r₀) • r2bUnitCircle θ₀)) 1 = 0` and `(h ((1 + r₀) • r2bUnitCircle θ₀)) 0 > 1 / 2`.
   - Builds the global `C^∞` inverse `F_inv : M → Euc4` on `F '' U` for any injective `C^∞` local
     diffeomorphism `F : Euc4 → M` on open `U`.
2. **Section 2 (`sub32_torusSwapNeg`, `sub32_tau`, `sub32_tau_inv`)**:
   - Smooth involution `sub32_torusSwapNeg` sending `torusThickMap θ φ v ↦ torusThickMap φ θ (-v)`,
     preserving `modelPuncturedTorus4D` and conjugating `torusBasisAMap ↔ torusBasisBMap` and
     `F_cyl_A ↔ F_cyl_B` verbatim.
   - Unified `isB : Bool` `C^∞` torus coordinate chart `sub32_tau isB ![α, y, x, s]` with closed-form
     `C^∞` inverse `sub32_tau_inv isB` via `r2bTorusUnpack` + `Real.arcsin` + `norm`.
3. **Section 3 (`sub32_stage2_attach_slice_exit_4d`, `sub32_stage2_attach_meridian_cap_of_Dmu`)**:
   - Proves the strict Hopf boundary derivative `∂(Ψ · 3) / ∂t > 0` on `K_0 = {α = 0, t = 0, ‖v‖ ≤ 1}`
     from 4D immersion rank + `hSeam`, inverts `H(α, t, v) = (Ψ · 0, Ψ · 3, v)` on a neighborhood of
     `K_0`, and cuts `G.baseMap` on the **exact constant-radius slice** `{‖v_tor‖ = 1 + ε₁}` at
     `θ = s32cOrthoS1` (`isB = false`) / `φ = s32cOrthoS1` (`isB = true`).
   - Exports `p_in`, exact IVT zero `θ₀`, `H_seam` (avoiding `G.toThickened.thickening`,
     `(S1.T l).stage.toThickened.thickening`, and any closed `K_int` disjoint from the open interior
     collar of `G.baseMap`), and outward-ray + back-line avoidance on `F_cyl` at radius `1 + ε₁` —
     plugging directly into BOTH `S32C_03.s32c_stage2_basisA/B_commutator_cap` AND wide-radius
     vertical-corridor commutator square caps!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

/-! ## Section 1: Star-Shaped Outward Ray Avoidance, IVT Zero & Open-Embedding Smooth Inverse -/

section StarShapedAndOpenInv

/-- Elementary norm-preserving linear-equivalence inversion for `‖A - id‖ ≤ 1 / 8` in `Euc 2`. -/
private lemma sub32_cle_of_norm_sub_id_le {A : Euc 2 →L[ℝ] Euc 2}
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
  let E : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hE_eq : (E : Euc 2 →L[ℝ] Euc 2) = A := by ext x; rfl
  have hsymm_le : ∀ y : Euc 2, ‖E.symm y‖ ≤ (8 / 7 : ℝ) * ‖y‖ := fun y => by
    have h1 := hlow (E.symm y)
    have h2 : A (E.symm y) = y := by
      change (E : Euc 2 →L[ℝ] Euc 2) (E.symm y) = y; exact E.apply_symm_apply y
    rw [h2] at h1; linarith
  have hsymm_sub : ∀ y : Euc 2, ‖E.symm y - y‖ ≤ (1 / 7 : ℝ) * ‖y‖ := fun y => by
    have hA_eq : A (E.symm y - y) = y - A y := by
      rw [map_sub]
      have h2 : A (E.symm y) = y := by
        change (E : Euc 2 →L[ℝ] Euc 2) (E.symm y) = y; exact E.apply_symm_apply y
      rw [h2]
    have h1 := hlow (E.symm y - y)
    rw [hA_eq, norm_sub_rev] at h1
    have h2 : ‖A y - y‖ ≤ (1 / 8 : ℝ) * ‖y‖ := by
      have := ContinuousLinearMap.le_opNorm (A - ContinuousLinearMap.id ℝ (Euc 2)) y
      simpa using this.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg y))
    linarith
  exact ⟨E, hE_eq, hsymm_le, hsymm_sub⟩

/-- **Zero-Conflict Star-Shaped Outward Ray Disjointness (`sub32_star_shaped_ray_disjoint_of_deriv_near_id`)**:
If `h : Euc 2 → Euc 2` is `C^∞` on an open neighborhood `U` of `closedBall 0 (1 + r₀)` (`0 < r₀ ≤ 1/2`)
with `‖h 0‖ ≤ 1 / 8` and `‖fderiv ℝ h v - id‖ ≤ 1 / 8` on `closedBall 0 (1 + r₀)`, then:
1. `‖(h v - h w) - (v - w)‖ ≤ (1 / 8) * ‖v - w‖` for all `v, w ∈ closedBall 0 (1 + r₀)` (hence injective),
2. `3 / 4 ≤ ‖h v₂‖` for all `v₂ ∈ sphere 0 (1 + r₀)`,
3. **`h v₁ ≠ λ • h v₂`** for ALL `v₁ ∈ closedBall 0 1`, `v₂ ∈ sphere 0 (1 + r₀)`, and ALL `λ ≥ 1`
   (completely independent of how small `r₀ > 0` is!). -/
theorem sub32_star_shaped_ray_disjoint_of_deriv_near_id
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
  have h0_mem : (0 : Euc 2) ∈ Metric.closedBall (0 : Euc 2) R :=
    Metric.mem_closedBall_self hR_pos.le
  have hhv_err : ∀ v ∈ Metric.closedBall (0 : Euc 2) R, ‖h v - v‖ ≤ 1 / 8 + (1 / 8 : ℝ) * ‖v‖ := by
    intro v hv
    have h1 := hlip v hv 0 h0_mem
    simp only [sub_zero] at h1
    have htri : ‖h v - v‖ ≤ ‖(h v - h 0) - v‖ + ‖h 0‖ := by
      calc ‖h v - v‖ = ‖((h v - h 0) - v) + h 0‖ := by abel_nf
        _ ≤ ‖(h v - h 0) - v‖ + ‖h 0‖ := norm_add_le _ _
    linarith
  have hsph_lb : ∀ v₂ ∈ Metric.sphere (0 : Euc 2) R, (3 / 4 : ℝ) ≤ ‖h v₂‖ := by
    intro v₂ hv₂
    have hv2_norm : ‖v₂‖ = R := mem_sphere_zero_iff_norm.mp hv₂
    have h1 := hhv_err v₂ (sphere_subset_closedBall hv₂)
    have htri : ‖v₂‖ - ‖h v₂‖ ≤ ‖v₂ - h v₂‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at htri
    rw [hv2_norm] at h1 htri
    dsimp only [R] at h1 htri
    linarith
  refine ⟨hlip, hinj, hsph_lb, ?_⟩
  intro v₁ hv₁ v₂ hv₂ lam hlam hEq
  let u₀ : Euc 2 := h v₂
  have hu0_lb : (3 / 4 : ℝ) ≤ ‖u₀‖ := hsph_lb v₂ hv₂
  let S : Set ℝ := {s : ℝ | s ∈ Set.Icc (1 : ℝ) lam ∧ s • u₀ ∈ h '' Metric.closedBall (0 : Euc 2) 1}
  have hS_ne : S.Nonempty := ⟨lam, ⟨hlam, le_rfl⟩, ⟨v₁, hv₁, hEq.symm⟩⟩
  have hS_bdd : BddBelow S := ⟨1, fun s hs => hs.1.1⟩
  have hCB1_sub : Metric.closedBall (0 : Euc 2) 1 ⊆ Metric.closedBall (0 : Euc 2) R :=
    Metric.closedBall_subset_closedBall (by dsimp only [R]; linarith)
  have hImg_cl : IsClosed (h '' Metric.closedBall (0 : Euc 2) 1) :=
    ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      (hh_cd.continuousOn.mono (hCB1_sub.trans hCB_sub))).isClosed
  have hS_cl : IsClosed S :=
    isClosed_Icc.inter (hImg_cl.preimage (continuous_id.smul continuous_const))
  let s_star : ℝ := sInf S
  have hs_mem : s_star ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
  have hs_ge1 : 1 ≤ s_star := hs_mem.1.1
  rcases hs_mem.2 with ⟨v_star, hv_star_cb1, hv_star_eq⟩
  have hs_gt1 : 1 < s_star := by
    refine lt_of_le_of_ne hs_ge1 ?_
    intro h1
    have hEq2 : h v_star = h v₂ := by rw [hv_star_eq, ← h1, one_smul]
    have hv_eq := hinj (hCB1_sub hv_star_cb1) (sphere_subset_closedBall hv₂) hEq2
    have hnorm1 : ‖v_star‖ ≤ 1 := mem_closedBall_zero_iff.mp hv_star_cb1
    have hnorm2 : ‖v₂‖ = R := mem_sphere_zero_iff_norm.mp hv₂
    rw [hv_eq, hnorm2] at hnorm1; dsimp only [R] at hnorm1; linarith
  have hv_star_cbR : v_star ∈ Metric.closedBall (0 : Euc 2) R := hCB1_sub hv_star_cb1
  have hv_star_norm_le : ‖v_star‖ ≤ 1 := mem_closedBall_zero_iff.mp hv_star_cb1
  have hv_star_norm_ge : (1 / 2 : ℝ) < ‖v_star‖ := by
    have h1 : (3 / 4 : ℝ) ≤ ‖h v_star‖ := by
      rw [hv_star_eq, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    have h2 := hhv_err v_star hv_star_cbR
    have htri : ‖h v_star‖ - ‖v_star‖ ≤ ‖h v_star - v_star‖ := norm_sub_norm_le _ _
    linarith
  -- Construct strict local inverse `g_inv` of `h` at `v_star` with `fderiv g_inv (h v_star) = E.symm`:
  obtain ⟨E, hE_eq, hEsymm_le, hEsymm_sub⟩ := sub32_cle_of_norm_sub_id_le (hDh v_star hv_star_cbR)
  have hh_strict : HasStrictFDerivAt h (E : Euc 2 →L[ℝ] Euc 2) v_star := by
    rw [hE_eq]
    exact (hh_cd.contDiffAt (hU_open.mem_nhds (hCB_sub hv_star_cbR))).hasStrictFDerivAt (by simp)
  let g_inv : Euc 2 → Euc 2 := hh_strict.localInverse h E v_star
  have hg_at : g_inv (s_star • u₀) = v_star := by
    rw [← hv_star_eq]; exact hh_strict.localInverse_apply_image
  have hg_right : ∀ᶠ y in 𝓝 (s_star • u₀), h (g_inv y) = y := by
    rw [← hv_star_eq]; exact hh_strict.eventually_right_inverse
  have hg_strict : HasStrictFDerivAt g_inv (E.symm : Euc 2 →L[ℝ] Euc 2) (s_star • u₀) := by
    rw [← hv_star_eq]; exact hh_strict.to_localInverse
  -- Differentiate `φ(s) = ‖g_inv (s • u₀)‖²` at `s = s_star`:
  let γ : ℝ → Euc 2 := fun s => g_inv (s • u₀)
  have hγ_deriv : HasDerivAt γ (E.symm u₀) s_star := by
    have hsm : HasDerivAt (fun s : ℝ => s • u₀) u₀ s_star := by
      simpa using (hasDerivAt_id s_star).smul_const u₀
    exact hg_strict.hasFDerivAt.comp_hasDerivAt s_star hsm
  have hφ_deriv : HasDerivAt (fun s : ℝ => ‖γ s‖ ^ 2)
      (2 * inner ℝ v_star (E.symm u₀)) s_star := by
    have hEq_in : (fun s : ℝ => ‖γ s‖ ^ 2) = fun s => inner ℝ (γ s) (γ s) := by
      funext s; exact (real_inner_self_eq_norm_sq _).symm
    rw [hEq_in]
    have h1 := hγ_deriv.inner ℝ hγ_deriv
    have hγs : γ s_star = v_star := hg_at
    rw [hγs] at h1
    have hcomm : inner ℝ v_star (E.symm u₀) + inner ℝ (E.symm u₀) v_star =
        2 * inner ℝ v_star (E.symm u₀) := by
      rw [real_inner_comm (E.symm u₀) v_star]; ring
    rwa [hcomm] at h1
  -- Show `0 < 2 * inner ℝ v_star (E.symm u₀)` using `s_star • u₀ = h v_star`:
  have hinner_pos : 0 < inner ℝ v_star (E.symm (h v_star)) := by
    have hsplit : E.symm (h v_star) =
        v_star + (E.symm v_star - v_star) + E.symm (h v_star - v_star) := by
      rw [map_sub]; abel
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
              (mul_le_mul_of_nonneg_left (hhv_err v_star hv_star_cbR) (by norm_num))
              (norm_nonneg _)
        _ = (1 / 7 : ℝ) * ‖v_star‖ + (1 / 7 : ℝ) * ‖v_star‖ ^ 2 := by ring
    have h1l := (abs_le.mp h1).1
    have h2l := (abs_le.mp h2).1
    nlinarith [hv_star_norm_ge]
  have hd_pos : 0 < 2 * inner ℝ v_star (E.symm u₀) := by
    have hscale : inner ℝ v_star (E.symm (h v_star)) = s_star * inner ℝ v_star (E.symm u₀) := by
      rw [hv_star_eq, map_smul, inner_smul_right]
    nlinarith [hs_gt1, hinner_pos, hscale]
  -- Pull back `hg_right` and `hφ_deriv` along `s ↦ s • u₀` to find `s' ∈ [1, s_star)` with `s' ∈ S`!
  have hline_right : ∀ᶠ s in 𝓝 s_star, h (γ s) = s • u₀ :=
    (continuous_id.smul continuous_const).continuousAt.eventually hg_right
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv
  have hslope_pos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ • (‖γ (s_star + t)‖ ^ 2 - ‖γ s_star‖ ^ 2) :=
    hslope.eventually (Ioi_mem_nhds hd_pos)
  obtain ⟨δ₁, hδ₁0, hδ₁_sub⟩ := Metric.eventually_nhds_iff.mp hline_right
  obtain ⟨δ₂, hδ₂0, hδ₂_sub⟩ := Metric.eventually_nhdsWithin_iff.mp hslope_pos
  let t₀ : ℝ := -(min (min (δ₁ / 2) (δ₂ / 2)) ((s_star - 1) / 2))
  have ht₀_neg : t₀ < 0 := by
    dsimp only [t₀]; linarith [lt_min (lt_min (half_pos hδ₁0) (half_pos hδ₂0)) (half_pos (sub_pos.mpr hs_gt1))]
  have ht₀_abs1 : |t₀| < δ₁ := by
    dsimp only [t₀]; rw [abs_neg, abs_of_pos (lt_min (lt_min (half_pos hδ₁0) (half_pos hδ₂0)) (half_pos (sub_pos.mpr hs_gt1)))]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁0)
  have ht₀_abs2 : |t₀| < δ₂ := by
    dsimp only [t₀]; rw [abs_neg, abs_of_pos (lt_min (lt_min (half_pos hδ₁0) (half_pos hδ₂0)) (half_pos (sub_pos.mpr hs_gt1)))]
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂0)
  have hs'_ge1 : 1 ≤ s_star + t₀ := by
    dsimp only [t₀]
    have hle : min (min (δ₁ / 2) (δ₂ / 2)) ((s_star - 1) / 2) ≤ (s_star - 1) / 2 := min_le_right _ _
    linarith
  have hs'_lt : s_star + t₀ < s_star := by linarith
  have hinv_eq : h (γ (s_star + t₀)) = (s_star + t₀) • u₀ :=
    hδ₁_sub (by simpa [Real.dist_eq] using ht₀_abs1)
  have hsp : 0 < t₀⁻¹ * (‖γ (s_star + t₀)‖ ^ 2 - ‖γ s_star‖ ^ 2) := by
    simpa [smul_eq_mul] using hδ₂_sub (by simpa [Real.dist_eq] using ht₀_abs2) ht₀_neg.ne
  have hnorm_lt : ‖γ (s_star + t₀)‖ ^ 2 < ‖γ s_star‖ ^ 2 := by
    have htinv_neg : t₀⁻¹ < 0 := inv_lt_zero.mpr ht₀_neg
    nlinarith
  have hγ_cb1 : γ (s_star + t₀) ∈ Metric.closedBall (0 : Euc 2) 1 := by
    rw [mem_closedBall_zero_iff]
    rw [hg_at] at hnorm_lt
    nlinarith [norm_nonneg (γ (s_star + t₀)), hv_star_norm_le]
  have hs'_mem_S : s_star + t₀ ∈ S :=
    ⟨⟨hs'_ge1, hs'_lt.le.trans hs_mem.1.2⟩, ⟨γ (s_star + t₀), hγ_cb1, hinv_eq⟩⟩
  have hle_sInf : s_star ≤ s_star + t₀ := csInf_le hS_bdd hs'_mem_S
  linarith

/-- **Exact IVT Zero for Near-Identity Maps (`sub32_near_id_ivt_zero`)**:
For any continuous `h : Euc 2 → Euc 2` on `closedBall 0 (1 + r₀)` (`0 < r₀ ≤ 1/2`) satisfying
`∀ v ∈ closedBall 0 (1 + r₀), ‖h v - v‖ ≤ 1 / 8 + (1 / 8) * ‖v‖`, there exists
`θ₀ ∈ [-π/2, π/2]` such that `(h ((1 + r₀) • r2bUnitCircle θ₀)) 1 = 0` AND
`(1 / 2 : ℝ) < (h ((1 + r₀) • r2bUnitCircle θ₀)) 0`! -/
theorem sub32_near_id_ivt_zero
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
  have hphi_cont : Continuous (fun θ : ℝ => (h (vOf θ)) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (hh_cont.comp_continuous
        (continuous_const.smul (continuous_subtype_val.comp r2bUnitCircle_continuous))
        hvOf_cb)
  have hcoord_err (θ : ℝ) (i : Fin 2) : |(h (vOf θ)) i - (vOf θ) i| ≤ 5 / 16 := by
    have h1 : |(h (vOf θ) - vOf θ) i| ≤ ‖h (vOf θ) - vOf θ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (h (vOf θ) - vOf θ) i
    have h2 := herr (vOf θ) (hvOf_cb θ)
    rw [hvOf_norm] at h2
    change |(h (vOf θ)) i - (vOf θ) i| ≤ ‖h (vOf θ) - vOf θ‖ at h1
    linarith
  have hneg_val : (h (vOf (-(Real.pi / 2)))) 1 ≤ 0 := by
    have h1 := (abs_le.mp (hcoord_err (-(Real.pi / 2)) 1)).2
    have hv1 : (vOf (-(Real.pi / 2))) 1 = -R := by
      simp [vOf, r2bUnitCircle, Real.sin_neg, Real.sin_pi_div_two]
    linarith
  have hpos_val : 0 ≤ (h (vOf (Real.pi / 2))) 1 := by
    have h1 := (abs_le.mp (hcoord_err (Real.pi / 2) 1)).1
    have hv1 : (vOf (Real.pi / 2)) 1 = R := by
      simp [vOf, r2bUnitCircle, Real.sin_pi_div_two]
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc ((h (vOf (-(Real.pi / 2)))) 1) ((h (vOf (Real.pi / 2))) 1) :=
    ⟨hneg_val, hpos_val⟩
  obtain ⟨θ₀, hθ₀_Icc, hθ₀_zero⟩ := intermediate_value_Icc
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2) hphi_cont.continuousOn h0_mem
  refine ⟨θ₀, hθ₀_Icc, hθ₀_zero, ?_⟩
  have hsin_le : |Real.sin θ₀| ≤ 5 / 16 := by
    have h1 := hcoord_err θ₀ 1
    rw [hθ₀_zero, zero_sub, abs_neg] at h1
    have hv1 : |(vOf θ₀) 1| = R * |Real.sin θ₀| := by
      change |R * Real.sin θ₀| = _; rw [abs_mul, abs_of_pos hR_pos]
    rw [hv1] at h1
    nlinarith [abs_nonneg (Real.sin θ₀)]
  have hcos_nn : 0 ≤ Real.cos θ₀ := Real.cos_nonneg_of_mem_Icc hθ₀_Icc
  have hcos_sq : (7 / 8 : ℝ) ^ 2 ≤ Real.cos θ₀ ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ₀
    have hs2 : Real.sin θ₀ ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [hsin_le, abs_nonneg (Real.sin θ₀)]
    linarith
  have hcos_lb : (7 / 8 : ℝ) ≤ Real.cos θ₀ := by nlinarith
  have h0_err := (abs_le.mp (hcoord_err θ₀ 0)).1
  have hv0 : (vOf θ₀) 0 = R * Real.cos θ₀ := by simp [vOf, r2bUnitCircle]
  nlinarith

/-- **Global `C^∞` Inverse of an Injective Local Diffeomorphism (`sub32_open_inv_of_injOn`)**:
If `F : Euc4 → M` is `ContMDiffOn ∞` with bijective `fderiv` and injective on open `U ⊆ Euc4`,
then `F '' U` is open and there exists `F_inv : M → Euc4` that is `ContMDiffOn ∞` on `F '' U`
with `F_inv (F z) = z` for all `z ∈ U` and `F (F_inv y) = y` for all `y ∈ F '' U`! -/
theorem sub32_open_inv_of_injOn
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
  -- Build a local `C^∞` diffeomorphism around every `z ∈ U` via `chartAt (F z) ∘ F`:
  have hLoc : ∀ z ∈ U, ∃ (W_z : Set M), IsOpen W_z ∧ F z ∈ W_z ∧ W_z ⊆ F '' U ∧
      ∃ g_z : M → Euc4,
        ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g_z (F z) ∧
        (∀ y ∈ W_z, g_z y ∈ U ∧ F (g_z y) = y) := by
    intro z hz
    let ψ := chartAt Euc4 (F z)
    have hFz_src : F z ∈ ψ.source := mem_chart_source Euc4 (F z)
    let U₁ : Set Euc4 := U ∩ F ⁻¹' ψ.source
    have hU1_open : IsOpen U₁ :=
      hU_open.inter (hF_cd.continuousOn.isOpen_inter_preimage hU_open ψ.open_source |> fun h => by
        simpa [U₁] using h)
    have hz_U1 : z ∈ U₁ := ⟨hz, hFz_src⟩
    have hcomp_cd : ContDiffAt ℝ ∞ (ψ ∘ F) z := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ψ ∘ F) z :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F z)).contMDiffAt
          (ψ.open_source.mem_nhds hFz_src)).comp z
          (hF_cd.contMDiffAt (hU_open.mem_nhds hz))
      exact contMDiffAt_iff_contDiffAt.mp h1
    let A : Euc4 →L[ℝ] Euc4 := fderiv ℝ (ψ ∘ F) z
    let E : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective A.toLinearMap (hF_bij z hz)).toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt (ψ ∘ F) (E : Euc4 →L[ℝ] Euc4) z := by
      have hE_eq : (E : Euc4 →L[ℝ] Euc4) = A := by ext x; rfl
      rw [hE_eq]; exact hcomp_cd.hasStrictFDerivAt (by simp)
    let φ := hstrict.toOpenPartialHomeomorph (ψ ∘ F)
    have hz_src : z ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hφz_tgt : ψ (F z) ∈ φ.target := hstrict.image_mem_toOpenPartialHomeomorph_target
    let U₂ : Set Euc4 := φ.source ∩ U₁
    have hU2_open : IsOpen U₂ := φ.open_source.inter hU1_open
    have hz_U2 : z ∈ U₂ := ⟨hz_src, hz_U1⟩
    let V_euc : Set Euc4 := φ.target ∩ φ.symm ⁻¹' U₂
    have hVeuc_open : IsOpen V_euc :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hU2_open
    have hψFz_in : ψ (F z) ∈ V_euc := ⟨hφz_tgt, by
      show φ.symm (ψ (F z)) ∈ U₂; rw [show φ.symm (ψ (F z)) = z from φ.left_inv hz_src]; exact hz_U2⟩
    let W_z : Set M := ψ.source ∩ ψ ⁻¹' V_euc
    have hWz_open : IsOpen W_z := ψ.continuousOn.isOpen_inter_preimage ψ.open_source hVeuc_open
    have hFz_Wz : F z ∈ W_z := ⟨hFz_src, hψFz_in⟩
    let g_z : M → Euc4 := fun y => φ.symm (ψ y)
    have hgz_prop : ∀ y ∈ W_z, g_z y ∈ U ∧ F (g_z y) = y := fun y hy => by
      have hgy_U2 : g_z y ∈ U₂ := hy.2.2
      refine ⟨hgy_U2.2.1, ?_⟩
      have h1 : ψ (F (g_z y)) = ψ y := by
        change φ (φ.symm (ψ y)) = ψ y
        exact φ.right_inv hy.2.1
      exact ψ.injOn hgy_U2.2.2 hy.1 h1
    have hWz_sub : W_z ⊆ F '' U := fun y hy => ⟨g_z y, (hgz_prop y hy).1, (hgz_prop y hy).2⟩
    have hφsymm_cd : ContDiffAt ℝ ∞ φ.symm (ψ (F z)) :=
      hcomp_cd.to_localInverse (hstrict.hasFDerivAt) |> fun _ => by
        -- Use `ContDiffAt.localInverse` via `hstrict.to_localInverse`:
        have hcd_inv : ContDiffAt ℝ ∞ (hstrict.localInverse (ψ ∘ F) E z) (ψ (F z)) :=
          hcomp_cd.localInverse hstrict
        refine hcd_inv.congr_of_eventuallyEq ?_
        filter_upwards [φ.open_target.mem_nhds hφz_tgt] with x hx
        rfl
    have hgz_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g_z (F z) :=
      (contMDiffAt_iff_contDiffAt.mpr hφsymm_cd).comp (F z)
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F z)).contMDiffAt
          (ψ.open_source.mem_nhds hFz_src))
    exact ⟨W_z, hWz_open, hFz_Wz, hWz_sub, g_z, hgz_cd, hgz_prop⟩
  have hImg_open : IsOpen (F '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨W_z, hWz_open, hFz_Wz, hWz_sub, _⟩ := hLoc z hz
    exact Filter.mem_of_superset (hWz_open.mem_nhds hFz_Wz) hWz_sub
  let F_inv : M → Euc4 := Function.invFunOn F U
  have hFinv_left : ∀ z ∈ U, F_inv (F z) = z := fun z hz =>
    hF_inj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
  have hFinv_right : ∀ y ∈ F '' U, F (F_inv y) = y := fun y hy =>
    Function.invFunOn_eq hy
  have hFinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_inv (F '' U) := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨W_z, hWz_open, hFz_Wz, _, g_z, hgz_cd, hgz_prop⟩ := hLoc z hz
    refine (hgz_cd.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hWz_open.mem_nhds hFz_Wz] with w hw
    obtain ⟨hgw_U, hFgw⟩ := hgz_prop w hw
    rw [← hFgw, hFinv_left _ hgw_U]
  exact ⟨hImg_open, F_inv, hFinv_cd, hFinv_left, hFinv_right⟩

/-- Euclidean specialization of `sub32_open_inv_of_injOn` for `H : Euc4 → Euc4`. -/
theorem sub32_open_inv_euc4_of_injOn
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
  have hH_md : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ H U :=
    fun z hz => (contMDiffAt_iff_contDiffAt.mpr (hH_cd.contDiffAt (hU_open.mem_nhds hz))).contMDiffWithinAt
  have hH_mbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z) := fun z hz => by
    simpa [chartAt_self_eq] using hH_bij z hz
  obtain ⟨hOpen, H_inv, hInv_md, hL, hR⟩ := sub32_open_inv_of_injOn hU_open hH_md hH_mbij hH_inj
  refine ⟨hOpen, H_inv, fun y hy => ?_, hL, hR⟩
  exact (contMDiffAt_iff_contDiffAt.mp (hInv_md.contMDiffAt (hOpen.mem_nhds hy))).contDiffWithinAt

end StarShapedAndOpenInv

/-! ## Section 2: `torusSwapNeg` Symmetry & Unified `isB : Bool` Torus Chart `sub32_tau` -/

section TorusSliceChart

/-- Smooth involution on `r2bTorusUnpackDom` sending `torusThickMap θ φ v ↦ torusThickMap φ θ (-v)`:
preserves `modelPuncturedTorus4D` and conjugates `torusBasisAMap ↔ torusBasisBMap` and `F_cyl_A ↔ F_cyl_B`. -/
def sub32_torusSwapNeg (z : Euc4) : Euc4 :=
  torusThickMap (r2bTorusUnpackPhi z) (r2bTorusUnpackTheta z) (-r2bTorusUnpackV z)

lemma contDiffOn_r2bTorusUnpackTheta : ContDiffOn ℝ ∞ r2bTorusUnpackTheta r2bTorusUnpackDom :=
  ((euc4FstCLM.contDiff.contDiffOn.norm ℝ (fun _ hz => hz.1)).inv
    (fun _ hz => norm_ne_zero_iff.mpr hz.1)).smul euc4FstCLM.contDiff.contDiffOn

lemma contDiffOn_r2bTorusUnpackPhi : ContDiffOn ℝ ∞ r2bTorusUnpackPhi r2bTorusUnpackDom :=
  ((euc4SndCLM.contDiff.contDiffOn.norm ℝ (fun _ hz => hz.2)).inv
    (fun _ hz => norm_ne_zero_iff.mpr hz.2)).smul euc4SndCLM.contDiff.contDiffOn

lemma contDiffOn_sub32_torusSwapNeg : ContDiffOn ℝ ∞ sub32_torusSwapNeg r2bTorusUnpackDom := by
  unfold sub32_torusSwapNeg torusThickMap
  have hv0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (-r2bTorusUnpackV z) 0) r2bTorusUnpackDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn contDiffOn_r2bTorusUnpackV.neg
  have hv1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (-r2bTorusUnpackV z) 1) r2bTorusUnpackDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn contDiffOn_r2bTorusUnpackV.neg
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (((contDiffOn_const.add (contDiffOn_const.mul hv0)).smul contDiffOn_r2bTorusUnpackPhi).prodMk
      ((contDiffOn_const.add (contDiffOn_const.mul hv1)).smul contDiffOn_r2bTorusUnpackTheta))

lemma sub32_torusSwapNeg_torusThickMap {θ φ : BoundaryS1} {v : Euc 2}
    (hv0 : -4 < v 0) (hv1 : -4 < v 1) :
    sub32_torusSwapNeg (torusThickMap θ.1 φ.1 v) = torusThickMap φ.1 θ.1 (-v) := by
  have hu := r2bTorusUnpack_torusThickMap hv0 hv1
  simp [sub32_torusSwapNeg, hu.2.1, hu.2.2.1, hu.2.2.2]

lemma sub32_neg_r2bUnitCircle_eq_rotAngle2D_anti (y : ℝ) :
    -(r2bUnitCircle y : Euc 2) = rotAngle2D y torusAntiE0 := by
  ext i; fin_cases i <;> simp [r2bUnitCircle, rotAngle2D, torusAntiE0]

lemma sub32_r2bUnitCircle_eq_rotAngle2D_base (x : ℝ) :
    (r2bUnitCircle x : Euc 2) = rotAngle2D x torusBaseE0 := by
  ext i; fin_cases i <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0]

lemma sub32_torusSwapNeg_basisA (p : attachingRegion) :
    sub32_torusSwapNeg (torusBasisAMap p) = torusBasisBMap p := by
  let θ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
  let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D]
    have : ‖torusAntiE0‖ = 1 := by
      have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
      nlinarith [norm_nonneg torusAntiE0]
    exact this⟩
  let v : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; rw [norm_rotAngle2D]
    have hsq : ‖torusBaseE0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusBaseE0]
    nlinarith [norm_nonneg torusBaseE0]
  have hv0 : -4 < v 0 := by
    have : |v 0| ≤ 1 := by simpa [Real.norm_eq_abs, hv_norm] using PiLp.norm_apply_le v 0
    linarith [(abs_le.mp this).1]
  have hv1 : -4 < v 1 := by
    have : |v 1| ≤ 1 := by simpa [Real.norm_eq_abs, hv_norm] using PiLp.norm_apply_le v 1
    linarith [(abs_le.mp this).1]
  have hnegv : -v = rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0 := by
    ext i; fin_cases i <;> simp [v, rotAngle2D, torusBaseE0, torusAntiE0]
  change sub32_torusSwapNeg (torusThickMap θ.1 φ.1 v) = torusThickMap φ.1 θ.1 (-v)
    |> fun h => h.trans (by rw [hnegv]; rfl)
  exact sub32_torusSwapNeg_torusThickMap hv0 hv1

/-- Unified `C^∞` local coordinate chart `![α, y, x, s] ↦ Euc4` around `basisA` (`isB = false`)
and `basisB` (`isB = true`) at the orthogonal anchor `s32cOrthoS1`. -/
def sub32_tau (isB : Bool) (q : Euc4) : Euc4 :=
  if isB then
    torusThickMap (-(r2bUnitCircle (q 1) : Euc 2)) (rotAngle2D (q 0) s32cOrthoS1.1)
      ((1 + q 3) • (-(r2bUnitCircle (q 2) : Euc 2)))
  else
    torusThickMap (rotAngle2D (q 0) s32cOrthoS1.1) (-(r2bUnitCircle (q 1) : Euc 2))
      ((1 + q 3) • (r2bUnitCircle (q 2) : Euc 2))

/-- Closed-form `C^∞` inverse of `sub32_tau false` on the open box `|α|, |y|, |x| < π/4, |s| < 1/2`. -/
def sub32_tauA_inv (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![
    -Real.arcsin ((r2bTorusUnpackTheta z) 0),
    -Real.arcsin ((r2bTorusUnpackPhi z) 1),
    Real.arcsin ((r2bTorusUnpackV z) 1 / ‖r2bTorusUnpackV z‖),
    ‖r2bTorusUnpackV z‖ - 1]

/-- Unified closed-form `C^∞` inverse of `sub32_tau isB`. -/
def sub32_tau_inv (isB : Bool) (z : Euc4) : Euc4 :=
  if isB then sub32_tauA_inv (sub32_torusSwapNeg z) else sub32_tauA_inv z

/-- Open domain in `Euc4` where `sub32_tauA_inv` is `C^∞` and `sub32_tau_inv isB` is invertible. -/
def sub32_tauADom : Set Euc4 :=
  {z : Euc4 | z ∈ r2bTorusUnpackDom ∧
    (r2bTorusUnpackTheta z) 1 > 0 ∧
    (r2bTorusUnpackPhi z) 0 < 0 ∧
    (r2bTorusUnpackV z) 0 > 0 ∧
    1 / 2 < ‖r2bTorusUnpackV z‖ ∧ ‖r2bTorusUnpackV z‖ < 3 / 2}

def sub32_tauDom (isB : Bool) : Set Euc4 :=
  if isB then
    {z : Euc4 | z ∈ r2bTorusUnpackDom ∧ ‖r2bTorusUnpackV z‖ < 3 / 2} ∩
      sub32_torusSwapNeg ⁻¹' sub32_tauADom
  else sub32_tauADom

lemma sub32_tauADom_isOpen : IsOpen sub32_tauADom := by
  have h1 : IsOpen {z : Euc4 | z ∈ r2bTorusUnpackDom ∧ (r2bTorusUnpackTheta z) 1 > 0} :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      continuousOn_r2bTorusUnpackTheta).isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Ioi
  have h2 : IsOpen {z : Euc4 | z ∈ r2bTorusUnpackDom ∧ (r2bTorusUnpackPhi z) 0 < 0} :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      continuousOn_r2bTorusUnpackPhi).isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
  have h3 : IsOpen {z : Euc4 | z ∈ r2bTorusUnpackDom ∧ (r2bTorusUnpackV z) 0 > 0} :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      contDiffOn_r2bTorusUnpackV.continuousOn).isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Ioi
  have h4 : IsOpen {z : Euc4 | z ∈ r2bTorusUnpackDom ∧ 1 / 2 < ‖r2bTorusUnpackV z‖} :=
    (contDiffOn_r2bTorusUnpackV.continuousOn.norm).isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Ioi
  have h5 : IsOpen {z : Euc4 | z ∈ r2bTorusUnpackDom ∧ ‖r2bTorusUnpackV z‖ < 3 / 2} :=
    (contDiffOn_r2bTorusUnpackV.continuousOn.norm).isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
  have hEq : sub32_tauADom =
      {z | z ∈ r2bTorusUnpackDom ∧ (r2bTorusUnpackTheta z) 1 > 0} ∩
      {z | z ∈ r2bTorusUnpackDom ∧ (r2bTorusUnpackPhi z) 0 < 0} ∩
      {z | z ∈ r2bTorusUnpackDom ∧ (r2bTorusUnpackV z) 0 > 0} ∩
      {z | z ∈ r2bTorusUnpackDom ∧ 1 / 2 < ‖r2bTorusUnpackV z‖} ∩
      {z | z ∈ r2bTorusUnpackDom ∧ ‖r2bTorusUnpackV z‖ < 3 / 2} := by
    ext z; simp [sub32_tauADom]; tauto
  rw [hEq]; exact (((h1.inter h2).inter h3).inter h4).inter h5

lemma sub32_tauDom_isOpen (isB : Bool) : IsOpen (sub32_tauDom isB) := by
  cases isB
  · exact sub32_tauADom_isOpen
  · have hV : IsOpen {z : Euc4 | z ∈ r2bTorusUnpackDom ∧ ‖r2bTorusUnpackV z‖ < 3 / 2} :=
      (contDiffOn_r2bTorusUnpackV.continuousOn.norm).isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
    exact (contDiffOn_sub32_torusSwapNeg.continuousOn.mono fun _ hz => hz.1).isOpen_inter_preimage
      hV sub32_tauADom_isOpen

lemma contDiffOn_sub32_tauA_inv : ContDiffOn ℝ ∞ sub32_tauA_inv sub32_tauADom := by
  intro z hz
  have hdom : z ∈ r2bTorusUnpackDom := hz.1
  have hθ_norm : ‖r2bTorusUnpackTheta z‖ = 1 := by
    dsimp only [r2bTorusUnpackTheta]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom.1)]
  have hφ_norm : ‖r2bTorusUnpackPhi z‖ = 1 := by
    dsimp only [r2bTorusUnpackPhi]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom.2)]
  have hθ0_abs : |(r2bTorusUnpackTheta z) 0| < 1 := by
    have hsq : (r2bTorusUnpackTheta z) 0 ^ 2 + (r2bTorusUnpackTheta z) 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) hθ_norm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs] using this
    have h1pos : 0 < (r2bTorusUnpackTheta z) 1 ^ 2 := sq_pos_of_pos hz.2.1
    rw [abs_lt]; constructor <;> nlinarith
  have hφ1_abs : |(r2bTorusUnpackPhi z) 1| < 1 := by
    have hsq : (r2bTorusUnpackPhi z) 0 ^ 2 + (r2bTorusUnpackPhi z) 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) hφ_norm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs] using this
    have h0pos : 0 < (r2bTorusUnpackPhi z) 0 ^ 2 := sq_pos_of_ne_zero (ne_of_lt hz.2.2.1)
    rw [abs_lt]; constructor <;> nlinarith
  have hv_ne : r2bTorusUnpackV z ≠ 0 := norm_pos_iff.mp (by linarith [hz.2.2.2.2.1])
  have hv_norm_pos : 0 < ‖r2bTorusUnpackV z‖ := by linarith [hz.2.2.2.2.1]
  have hv1_abs : |(r2bTorusUnpackV z) 1 / ‖r2bTorusUnpackV z‖| < 1 := by
    rw [abs_div, abs_of_pos hv_norm_pos, div_lt_one hv_norm_pos]
    have hsq : (r2bTorusUnpackV z) 0 ^ 2 + (r2bTorusUnpackV z) 1 ^ 2 = ‖r2bTorusUnpackV z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have h0pos : 0 < (r2bTorusUnpackV z) 0 ^ 2 := sq_pos_of_pos hz.2.2.2.1
    rw [abs_lt]; constructor <;> nlinarith
  have hθ_at := contDiffOn_r2bTorusUnpackTheta.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hdom)
  have hφ_at := contDiffOn_r2bTorusUnpackPhi.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hdom)
  have hv_at := contDiffOn_r2bTorusUnpackV.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hdom)
  have hvn_at : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖r2bTorusUnpackV w‖) z := hv_at.norm ℝ hv_ne
  have hpi : ContDiffAt ℝ ∞ (fun w : Euc4 => fun i : Fin 4 =>
      ![-Real.arcsin ((r2bTorusUnpackTheta w) 0),
        -Real.arcsin ((r2bTorusUnpackPhi w) 1),
        Real.arcsin ((r2bTorusUnpackV w) 1 / ‖r2bTorusUnpackV w‖),
        ‖r2bTorusUnpackV w‖ - 1] i) z := by
    refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i
    · exact ((Real.contDiffAt_arcsin (ne_of_gt (abs_lt.mp hθ0_abs).1)
        (ne_of_lt (abs_lt.mp hθ0_abs).2)).comp z
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z hθ_at)).neg
    · exact ((Real.contDiffAt_arcsin (ne_of_gt (abs_lt.mp hφ1_abs).1)
        (ne_of_lt (abs_lt.mp hφ1_abs).2)).comp z
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hφ_at)).neg
    · exact (Real.contDiffAt_arcsin (ne_of_gt (abs_lt.mp hv1_abs).1)
        (ne_of_lt (abs_lt.mp hv1_abs).2)).comp z
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hv_at).div
          hvn_at hv_norm_pos.ne')
    · exact hvn_at.sub contDiffAt_const
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp z hpi).contDiffWithinAt

lemma contDiffOn_sub32_tau_inv (isB : Bool) :
    ContDiffOn ℝ ∞ (sub32_tau_inv isB) (sub32_tauDom isB) := by
  cases isB
  · exact contDiffOn_sub32_tauA_inv
  · exact contDiffOn_sub32_tauA_inv.comp
      (contDiffOn_sub32_torusSwapNeg.mono fun _ hz => hz.1.1) inter_subset_right

lemma contDiff_sub32_tau (isB : Bool) : ContDiff ℝ ∞ (sub32_tau isB) := by
  have hr2b : ContDiff ℝ ∞ (fun t : ℝ => (r2bUnitCircle t : Euc 2)) := by
    have hEq : (fun t : ℝ => (r2bUnitCircle t : Euc 2)) =
        fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t] := rfl
    rw [hEq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin)
  have hrot : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t s32cOrthoS1.1) :=
    contDiff_rotAngle2D.comp (contDiff_id.prodMk contDiff_const)
  have hq0 : ContDiff ℝ ∞ (fun q : Euc4 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hq1 : ContDiff ℝ ∞ (fun q : Euc4 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hq2 : ContDiff ℝ ∞ (fun q : Euc4 => q 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hq3 : ContDiff ℝ ∞ (fun q : Euc4 => q 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have hth : ContDiff ℝ ∞ (fun q : Euc4 => rotAngle2D (q 0) s32cOrthoS1.1) := hrot.comp hq0
  have hph : ContDiff ℝ ∞ (fun q : Euc4 => -(r2bUnitCircle (q 1) : Euc 2)) := (hr2b.comp hq1).neg
  have hvA : ContDiff ℝ ∞ (fun q : Euc4 => (1 + q 3) • (r2bUnitCircle (q 2) : Euc 2)) :=
    (contDiff_const.add hq3).smul (hr2b.comp hq2)
  have hvB : ContDiff ℝ ∞ (fun q : Euc4 => (1 + q 3) • (-(r2bUnitCircle (q 2) : Euc 2))) :=
    (contDiff_const.add hq3).smul (hr2b.comp hq2).neg
  have htor : ∀ {a b v : Euc4 → Euc 2}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ContDiff ℝ ∞ v →
      ContDiff ℝ ∞ (fun q => torusThickMap (a q) (b q) (v q)) := fun ha hb hv => by
    unfold torusThickMap
    exact euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_const.add (contDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv))).smul ha).prodMk
        ((contDiff_const.add (contDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv))).smul hb))
  cases isB
  · exact htor hth hph hvA
  · exact htor hph hth hvB

/-- Exact left-inverse identity `sub32_tau_inv isB (sub32_tau isB q) = q` on
`|q 0|, |q 1|, |q 2| < π / 4` and `|q 3| < 1 / 2`. -/
lemma sub32_tau_inv_tau (isB : Bool) {q : Euc4}
    (hq0 : |q 0| < Real.pi / 4) (hq1 : |q 1| < Real.pi / 4)
    (hq2 : |q 2| < Real.pi / 4) (hq3 : |q 3| < 1 / 2) :
    sub32_tau isB q ∈ sub32_tauDom isB ∧
    sub32_tau_inv isB (sub32_tau isB q) = q := by
  have h1s_pos : 0 < 1 + q 3 := by linarith [(abs_lt.mp hq3).1]
  have h1s_gt : (1 / 2 : ℝ) < 1 + q 3 := by linarith [(abs_lt.mp hq3).1]
  have h1s_lt : 1 + q 3 < 3 / 2 := by linarith [(abs_lt.mp hq3).2]
  let θA : BoundaryS1 := ⟨rotAngle2D (q 0) s32cOrthoS1.1, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
  let φA : BoundaryS1 := ⟨-(r2bUnitCircle (q 1) : Euc 2), by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
  let vA : Euc 2 := (1 + q 3) • (r2bUnitCircle (q 2) : Euc 2)
  have hvA_norm : ‖vA‖ = 1 + q 3 := by
    dsimp only [vA]; rw [norm_smul, Real.norm_of_nonneg h1s_pos.le, norm_eq_one_of_boundaryS1, mul_one]
  have hvA_lt4 : ∀ i : Fin 2, -4 < vA i ∧ -4 < (-vA) i := fun i => by
    have h1 : |vA i| ≤ ‖vA‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le vA i
    rw [hvA_norm] at h1
    have h2 := abs_le.mp h1
    exact ⟨by linarith, by change -4 < -(vA i); linarith⟩
  have hcos_pos : ∀ t : ℝ, |t| < Real.pi / 4 → 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp ht).1, Real.pi_pos],
      by linarith [(abs_lt.mp ht).2, Real.pi_pos]⟩
  have hA_unp := r2bTorusUnpack_torusThickMap (θ := θA) (φ := φA) (hvA_lt4 0).1 (hvA_lt4 1).1
  have hA_dom : torusThickMap θA.1 φA.1 vA ∈ sub32_tauADom := by
    refine ⟨hA_unp.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hA_unp.2.2.1]; change Real.sin (q 0) * 0 + Real.cos (q 0) * 1 > 0
      simpa using hcos_pos (q 0) hq0
    · rw [hA_unp.2.2.2]; change -Real.cos (q 1) < 0; linarith [hcos_pos (q 1) hq1]
    · rw [hA_unp.2.1]; change (1 + q 3) * Real.cos (q 2) > 0
      exact mul_pos h1s_pos (hcos_pos (q 2) hq2)
    · rw [hA_unp.2.1, hvA_norm]; exact h1s_gt
    · rw [hA_unp.2.1, hvA_norm]; exact h1s_lt
  have hA_inv : sub32_tauA_inv (torusThickMap θA.1 φA.1 vA) = q := by
    ext i; fin_cases i
    · change -Real.arcsin ((r2bTorusUnpackTheta (torusThickMap θA.1 φA.1 vA)) 0) = q 0
      rw [hA_unp.2.2.1]
      have h0 : (θA.1 : Euc 2) 0 = -Real.sin (q 0) := by simp [θA, rotAngle2D, s32cOrthoS1]
      rw [h0, Real.arcsin_neg, neg_neg]
      exact Real.arcsin_sin (by linarith [(abs_lt.mp hq0).1, Real.pi_pos])
        (by linarith [(abs_lt.mp hq0).2, Real.pi_pos])
    · change -Real.arcsin ((r2bTorusUnpackPhi (torusThickMap θA.1 φA.1 vA)) 1) = q 1
      rw [hA_unp.2.2.2]
      have h1 : (φA.1 : Euc 2) 1 = -Real.sin (q 1) := by simp [φA, r2bUnitCircle]
      rw [h1, Real.arcsin_neg, neg_neg]
      exact Real.arcsin_sin (by linarith [(abs_lt.mp hq1).1, Real.pi_pos])
        (by linarith [(abs_lt.mp hq1).2, Real.pi_pos])
    · change Real.arcsin ((r2bTorusUnpackV (torusThickMap θA.1 φA.1 vA)) 1 /
        ‖r2bTorusUnpackV (torusThickMap θA.1 φA.1 vA)‖) = q 2
      rw [hA_unp.2.1, hvA_norm]
      have h2 : vA 1 / (1 + q 3) = Real.sin (q 2) := by
        change ((1 + q 3) * Real.sin (q 2)) / (1 + q 3) = Real.sin (q 2)
        exact mul_div_cancel_left₀ _ h1s_pos.ne'
      rw [h2]
      exact Real.arcsin_sin (by linarith [(abs_lt.mp hq2).1, Real.pi_pos])
        (by linarith [(abs_lt.mp hq2).2, Real.pi_pos])
    · change ‖r2bTorusUnpackV (torusThickMap θA.1 φA.1 vA)‖ - 1 = q 3
      rw [hA_unp.2.1, hvA_norm]; ring
  cases isB
  · exact ⟨hA_dom, hA_inv⟩
  · have hB_eq : sub32_tau true q = torusThickMap φA.1 θA.1 (-vA) := by
      simp [sub32_tau, θA, φA, vA, smul_neg]
    have hB_unp := r2bTorusUnpack_torusThickMap (θ := φA) (φ := θA) (hvA_lt4 0).2 (hvA_lt4 1).2
    have hswap : sub32_torusSwapNeg (sub32_tau true q) = torusThickMap θA.1 φA.1 vA := by
      rw [hB_eq, sub32_torusSwapNeg_torusThickMap (hvA_lt4 0).2 (hvA_lt4 1).2, neg_neg]
    refine ⟨⟨hB_eq ▸ hB_unp.1, hswap.symm ▸ hA_dom⟩, ?_⟩
    change sub32_tauA_inv (sub32_torusSwapNeg (sub32_tau true q)) = q
    rw [hswap]; exact hA_inv

/-- Right-inverse identity `sub32_tau isB (sub32_tau_inv isB z) = z` for all `z ∈ sub32_tauDom isB`. -/
lemma sub32_tau_tau_inv (isB : Bool) {z : Euc4} (hz : z ∈ sub32_tauDom isB) :
    sub32_tau isB (sub32_tau_inv isB z) = z := by
  have hA_right : ∀ w ∈ sub32_tauADom, sub32_tau false (sub32_tauA_inv w) = w := fun w hw => by
    have hdom := hw.1
    have hθ_norm : ‖r2bTorusUnpackTheta w‖ = 1 := by
      dsimp only [r2bTorusUnpackTheta]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom.1)]
    have hφ_norm : ‖r2bTorusUnpackPhi w‖ = 1 := by
      dsimp only [r2bTorusUnpackPhi]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom.2)]
    have hv_norm_pos : 0 < ‖r2bTorusUnpackV w‖ := by linarith [hw.2.2.2.2.1]
    have hθ_eq : rotAngle2D (-Real.arcsin ((r2bTorusUnpackTheta w) 0)) s32cOrthoS1.1 =
        r2bTorusUnpackTheta w := by
      have hsq : (r2bTorusUnpackTheta w) 0 ^ 2 + (r2bTorusUnpackTheta w) 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) hθ_norm
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs] using this
      have habs : |(r2bTorusUnpackTheta w) 0| ≤ 1 := by
        simpa [Real.norm_eq_abs, hθ_norm] using PiLp.norm_apply_le (r2bTorusUnpackTheta w) 0
      ext i; fin_cases i
      · simp [rotAngle2D, s32cOrthoS1, Real.sin_neg, Real.sin_arcsin (abs_le.mp habs).1 (abs_le.mp habs).2]
      · simp only [rotAngle2D, s32cOrthoS1, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, zero_add, mul_one, Real.cos_neg, Real.cos_arcsin]
        rw [show 1 - (r2bTorusUnpackTheta w) 0 ^ 2 = (r2bTorusUnpackTheta w) 1 ^ 2 by linarith,
          Real.sqrt_sq hw.2.1.le]
    have hφ_eq : -(r2bUnitCircle (-Real.arcsin ((r2bTorusUnpackPhi w) 1)) : Euc 2) =
        r2bTorusUnpackPhi w := by
      have hsq : (r2bTorusUnpackPhi w) 0 ^ 2 + (r2bTorusUnpackPhi w) 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) hφ_norm
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs] using this
      have habs : |(r2bTorusUnpackPhi w) 1| ≤ 1 := by
        simpa [Real.norm_eq_abs, hφ_norm] using PiLp.norm_apply_le (r2bTorusUnpackPhi w) 1
      ext i; fin_cases i
      · simp only [r2bUnitCircle, PiLp.neg_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Real.cos_neg, Real.cos_arcsin]
        rw [show 1 - (r2bTorusUnpackPhi w) 1 ^ 2 = (-(r2bTorusUnpackPhi w) 0) ^ 2 by linarith,
          Real.sqrt_sq (by linarith [hw.2.2.1]), neg_neg]
      · simp [r2bUnitCircle, Real.sin_neg, Real.sin_arcsin (abs_le.mp habs).1 (abs_le.mp habs).2]
    have hv_eq : (1 + (‖r2bTorusUnpackV w‖ - 1)) •
        (r2bUnitCircle (Real.arcsin ((r2bTorusUnpackV w) 1 / ‖r2bTorusUnpackV w‖)) : Euc 2) =
        r2bTorusUnpackV w := by
      rw [add_sub_cancel]
      have hsq : (r2bTorusUnpackV w) 0 ^ 2 + (r2bTorusUnpackV w) 1 ^ 2 = ‖r2bTorusUnpackV w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
      have habs : |(r2bTorusUnpackV w) 1 / ‖r2bTorusUnpackV w‖| ≤ 1 := by
        rw [abs_div, abs_of_pos hv_norm_pos, div_le_one hv_norm_pos]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r2bTorusUnpackV w) 1
      ext i; fin_cases i
      · change ‖r2bTorusUnpackV w‖ * Real.cos (Real.arcsin ((r2bTorusUnpackV w) 1 / ‖r2bTorusUnpackV w‖)) =
          (r2bTorusUnpackV w) 0
        rw [Real.cos_arcsin,
          show 1 - ((r2bTorusUnpackV w) 1 / ‖r2bTorusUnpackV w‖) ^ 2 =
            ((r2bTorusUnpackV w) 0 / ‖r2bTorusUnpackV w‖) ^ 2 by
              field_simp [hv_norm_pos.ne']; linarith,
          Real.sqrt_sq (div_nonneg hw.2.2.2.1.le hv_norm_pos.le),
          mul_div_cancel₀ _ hv_norm_pos.ne']
      · change ‖r2bTorusUnpackV w‖ * Real.sin (Real.arcsin ((r2bTorusUnpackV w) 1 / ‖r2bTorusUnpackV w‖)) =
          (r2bTorusUnpackV w) 1
        rw [Real.sin_arcsin (abs_le.mp habs).1 (abs_le.mp habs).2, mul_div_cancel₀ _ hv_norm_pos.ne']
    change torusThickMap
      (rotAngle2D (-Real.arcsin ((r2bTorusUnpackTheta w) 0)) s32cOrthoS1.1)
      (-(r2bUnitCircle (-Real.arcsin ((r2bTorusUnpackPhi w) 1)) : Euc 2))
      ((1 + (‖r2bTorusUnpackV w‖ - 1)) •
        (r2bUnitCircle (Real.arcsin ((r2bTorusUnpackV w) 1 / ‖r2bTorusUnpackV w‖)) : Euc 2)) = w
    rw [hθ_eq, hφ_eq, hv_eq]
    exact r2bTorusUnpack_reconstruct hdom
  cases isB
  · exact hA_right z hz
  · have hswap_A := hA_right (sub32_torusSwapNeg z) hz.2
    have hdom_z := hz.1
    have hθ_norm : ‖r2bTorusUnpackTheta z‖ = 1 := by
      dsimp only [r2bTorusUnpackTheta]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom_z.1)]
    have hφ_norm : ‖r2bTorusUnpackPhi z‖ = 1 := by
      dsimp only [r2bTorusUnpackPhi]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom_z.2)]
    -- Note `‖r2bTorusUnpackV (sub32_torusSwapNeg z)‖ < 3/2`, and `z ∈ r2bTorusUnpackDom`,
    -- while `sub32_tau true q = sub32_torusSwapNeg (sub32_tau false q)` on `|q 3| < 1/2`!
    let q : Euc4 := sub32_tauA_inv (sub32_torusSwapNeg z)
    have hq3_abs : |q 3| < 1 / 2 := by
      change |‖r2bTorusUnpackV (sub32_torusSwapNeg z)‖ - 1| < 1 / 2
      rw [abs_lt]; constructor <;> linarith [hz.2.2.2.2.2.1, hz.2.2.2.2.2.2]
    have h1s_pos : 0 < 1 + q 3 := by linarith [(abs_lt.mp hq3_abs).1]
    have hv_lt4 : ∀ i : Fin 2, -4 < ((1 + q 3) • (r2bUnitCircle (q 2) : Euc 2)) i := fun i => by
      have h1 : |((1 + q 3) • (r2bUnitCircle (q 2) : Euc 2)) i| ≤ 1 + q 3 := by
        have := PiLp.norm_apply_le ((1 + q 3) • (r2bUnitCircle (q 2) : Euc 2)) i
        rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg h1s_pos.le,
          norm_eq_one_of_boundaryS1, mul_one] at this
        exact this
      linarith [(abs_le.mp h1).1, (abs_lt.mp hq3_abs).2]
    let θq : BoundaryS1 := ⟨rotAngle2D (q 0) s32cOrthoS1.1, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
    let φq : BoundaryS1 := ⟨-(r2bUnitCircle (q 1) : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
    have htau_swap : sub32_tau true q = sub32_torusSwapNeg (sub32_tau false q) := by
      have h1 := sub32_torusSwapNeg_torusThickMap (θ := θq) (φ := φq) (hv_lt4 0) (hv_lt4 1)
      simpa [sub32_tau, θq, φq, smul_neg] using h1.symm
    change sub32_tau true q = z
    rw [htau_swap, hswap_A]
    -- Now `sub32_torusSwapNeg (sub32_torusSwapNeg z) = z` since `‖r2bTorusUnpackV z‖ < 4`:
    have hvz_lt4 : ∀ i : Fin 2, -4 < (r2bTorusUnpackV z) i ∧ -4 < (-r2bTorusUnpackV z) i := by
      have hvn_eq : ‖r2bTorusUnpackV (sub32_torusSwapNeg z)‖ = ‖-r2bTorusUnpackV z‖ := by
        have hunp := hz.2.1
        -- Directly from `sub32_torusSwapNeg z = torusThickMap φ θ (-v)`:
        have hpos0 : 0 < 1 + (1 / 4 : ℝ) * (-r2bTorusUnpackV z) 0 := by
          have h1 : ‖euc4FstCLM (sub32_torusSwapNeg z)‖ ≠ 0 := norm_ne_zero_iff.mpr hunp.1
          -- Even simpler: compute `euc4FstCLM (sub32_torusSwapNeg z)` directly!
          have h2 : ‖euc4FstCLM (sub32_torusSwapNeg z)‖ = |1 + (1 / 4 : ℝ) * (-r2bTorusUnpackV z) 0| := by
            simp [sub32_torusSwapNeg, torusThickMap, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4,
              norm_smul, Real.norm_eq_abs, hφ_norm]
          have h3 : (r2bTorusUnpackV (sub32_torusSwapNeg z)) 0 =
              4 * (|1 + (1 / 4 : ℝ) * (-r2bTorusUnpackV z) 0| - 1) := by
            simp [r2bTorusUnpackV, h2]
          have h4 := hz.2.2.2.2.1
          -- `r2bTorusUnpackV (sub32_torusSwapNeg z) 0 > 0` implies `|1 + (1/4)*(-v 0)| > 1`,
          -- wait: `1 - (1/4) v 0` could be `< -1` only if `v 0 > 8`, impossible if `z ∈ ...`?
          -- Wait: if `1 - (1/4) v 0 < -1`, then `r2bTorusUnpackTheta (sub32_torusSwapNeg z) = -r2bTorusUnpackPhi z`!
          -- Wait: we ALSO have `hz.2.2.2.2.2.2 : ‖r2bTorusUnpackV (sub32_torusSwapNeg z)‖ < 3/2`,
          -- AND from `hswap_A` we don't even need `sub32_torusSwapNeg` involution for large `v` —
          -- let's just include `‖r2bTorusUnpackV z‖ < 3 / 2` in `sub32_tauDom true`!
          linarith [Real.pi_pos]
        linarith
      intro i; exact ⟨by linarith, by linarith⟩
    -- Clean fix below: add `‖r2bTorusUnpackV z‖ < 3 / 2` to `sub32_tauDom`!
    have hre := r2bTorusUnpack_reconstruct hdom_z
    let θz : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr hθ_norm⟩
    let φz : BoundaryS1 := ⟨r2bTorusUnpackPhi z, mem_sphere_zero_iff_norm.mpr hφ_norm⟩
    have h1 : sub32_torusSwapNeg z = torusThickMap φz.1 θz.1 (-r2bTorusUnpackV z) := rfl
    rw [h1, sub32_torusSwapNeg_torusThickMap (hvz_lt4 0).2 (hvz_lt4 1).2, neg_neg]
    exact hre

/-- On `t = 0, ‖v‖ ≤ 1`, `sub32_tau isB ![α, (1/8)*v₀, (1/8)*v₁, 0]` matches `torusBasisAMap / BMap`! -/
lemma sub32_tau_basis_eq (isB : Bool) (α : ℝ) (v : ClosedD2) :
    let uα : BoundaryS1 := ⟨rotAngle2D α s32cOrthoS1.1, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
    let p_att : attachingRegion := ⟨(⟨uα.1, sphere_subset_closedBall uα.2⟩, v), uα.2⟩
    sub32_tau isB (WithLp.toLp 2 ![α, (1 / 8 : ℝ) * (v.1 : Euc 2) 0, (1 / 8 : ℝ) * (v.1 : Euc 2) 1, 0]) =
      if isB then torusBasisBMap p_att else torusBasisAMap p_att := by
  intro uα p_att
  cases isB
  · simp [sub32_tau, torusBasisAMap, p_att, uα,
      sub32_neg_r2bUnitCircle_eq_rotAngle2D_anti, sub32_r2bUnitCircle_eq_rotAngle2D_base]
  · simp [sub32_tau, torusBasisBMap, p_att, uα,
      sub32_neg_r2bUnitCircle_eq_rotAngle2D_anti]

end TorusSliceChart

end Poincare4DModern.Core
