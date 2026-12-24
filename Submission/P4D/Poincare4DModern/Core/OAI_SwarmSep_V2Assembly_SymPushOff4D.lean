import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_SymPrep4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_LocalPert4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOffCore4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AmbientTransv4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18WholeCapThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# V2 Assembly — Symmetric Contraction with Exterior Push-Off (`OAI_SwarmSep_V2Assembly_SymPushOff4D`)

Implements BKKPR Proposition 17.6 (symmetric contraction of a `SmoothModelSurfaceStage4D` with
simultaneous push-off of an arbitrary finite family of external `SmoothCap4D`s avoiding a closed
obstacle `Z_keep`) on top of the hot compiled `.olean`s `SymPrep4D`, `LocalPert4D`,
`BKKPR17_18PushOffCore4D`, `BKKPR17_18PushOff4D`, `BKKPR17_18AmbientTransv4D`, and
`OAI_SwarmSep_ExteriorCollar4D`:

1. **Part 1 — Two-Segment Flat-Fiber Push-Off Diffeomorphism (`v2Asm_flatFiber_pushOff_diffeo`)**:
   Slides a flat normal fiber `{u₀} × D²_{13/16}` first along an embedded interior quadratic arc
   `γ₁` (`‖γ₁ t‖ ≤ r_mid < 1 - ρ₀ / Λ_s`) to `u_mid = r_mid • torusAntiE0`, then along the exact
   radial ray `γ₂` (`torusUnitAngle = 0` identically!) to `u_end = (1 - ρ₀ / (4 * Λ_s)) • torusAntiE0`,
   and finally pushes off `Δ` via `pushOff_CA_band_diffeo` (`side = false`) or
   `pushOff_CB_band_diffeo` (`side = true`).
2. **Part 2 — Single-Cap Multi-Hit Push-Off & Local Self-Transversality (`v2Asm_pushOff_singleCap_clean`)**:
   Straightens `D.core` at finitely many simple transverse hits, applies Part 1 independently on
   pairwise-disjoint interior balls via `SmoothCap4D.replaceOnDisjointBalls`, and restores global
   self-transversality via `v2Asm_localBalls_selfTransverse`.
3. **Part 3 — Master Theorem (`v2Asm_symContract_with_pushOff_4d`)**:
   Full perturbation, exterior collar standardization, simultaneous `thinNormal`, sharp symmetric
   contraction `Δ`, and simultaneous `V_room`-localized, `Z_keep`-avoiding push-off of any finite
   family `D : ∀ t : Fin m, SmoothCap4D (b_D t)`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology Manifold ContDiff BigOperators

/-! ## Part 1 — Scaled Quadratic Arc, Radial Ray & Flat-Fiber Push-Off Diffeomorphism -/

section FlatFiberPushOff

lemma v2Asm_norm_torusAntiE0 : ‖torusAntiE0‖ = 1 := by
  have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
  nlinarith only [hsq, norm_nonneg torusAntiE0]

lemma v2Asm_torusUnitAngle_antiE0 : torusUnitAngle torusAntiE0 = 0 := by
  have h := torusUnitAngle_rotAngle2D (α := 0) (by rw [abs_zero]; exact Real.pi_pos)
  rwa [rotAngle2D_zero] at h

/-- Scaled embedded quadratic arc in `closedBall 0 R` (`0 < R`) from `u₀` (`‖u₀‖ < R`) to
`R • torusAntiE0`, avoiding any finite set `F` with `u₀ ∉ F` and `R • torusAntiE0 ∉ F`. -/
lemma v2Asm_scaled_quad_arc {R : ℝ} (hR0 : 0 < R) {u₀ : Euc2} (hu₀ : ‖u₀‖ < R)
    {F : Set Euc2} (hF_fin : F.Finite) (hu₀F : u₀ ∉ F) (hendF : R • torusAntiE0 ∉ F) :
    ∃ γ : ℝ → Euc2,
      ContDiff ℝ ∞ γ ∧
      γ 0 = u₀ ∧ γ 1 = R • torusAntiE0 ∧
      Function.Injective γ ∧
      (∀ t : ℝ, deriv γ t ≠ 0) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ‖γ t‖ < R) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ R) ∧
      Disjoint (γ '' Set.Icc (0 : ℝ) 1) F := by
  let v₀ : Euc2 := R⁻¹ • u₀
  have hv₀ : ‖v₀‖ < 1 := by
    dsimp only [v₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0,
      inv_mul_lt_iff₀ hR0, mul_one]; exact hu₀
  let F' : Set Euc2 := (fun x : Euc2 => R⁻¹ • x) '' F
  have hF'_fin : F'.Finite := hF_fin.image _
  have hv₀F : v₀ ∉ F' := by
    rintro ⟨x, hxF, hxEq⟩
    exact hu₀F (smul_right_injective Euc2 (inv_ne_zero hR0.ne') hxEq ▸ hxF)
  have hendF' : torusAntiE0 ∉ F' := by
    rintro ⟨x, hxF, hxEq⟩
    have : x = R • torusAntiE0 := by
      have h1 := congrArg (fun y : Euc2 => R • y) hxEq
      dsimp only at h1; rwa [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul] at h1
    exact hendF (this ▸ hxF)
  obtain ⟨γ0, _, _, hcd0, h0, h1, hinj0, himm0, hlt0, _, hdisj0⟩ :=
    exists_2d_quad_arc_avoiding_fin hv₀ v2Asm_norm_torusAntiE0 hF'_fin hv₀F hendF'
  let γ : ℝ → Euc2 := fun t => R • γ0 t
  refine ⟨γ, hcd0.const_smul R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [γ, v₀] at h0 ⊢; rw [h0, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
  · dsimp only [γ]; rw [h1]
  · intro t₁ t₂ hEq; exact hinj0 (smul_right_injective Euc2 hR0.ne' hEq)
  · intro t hdt
    have hd : HasDerivAt γ (R • deriv γ0 t) t :=
      (hcd0.differentiable (by simp) t).hasDerivAt.const_smul R
    rw [hd.deriv] at hdt
    exact himm0 t (smul_right_injective Euc2 hR0.ne' (hdt.trans (smul_zero R).symm))
  · intro t ht; dsimp only [γ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
    nlinarith [hlt0 t ht]
  · intro t ht; rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · dsimp only [γ]; rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, v2Asm_norm_torusAntiE0, mul_one]
    · dsimp only [γ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0]; nlinarith [hlt0 t ⟨ht.1, hlt⟩]
  · rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ hxF
    refine Set.disjoint_left.mp hdisj0 ⟨t, ht, rfl⟩ ⟨R • γ0 t, hxF, ?_⟩
    dsimp only; rw [smul_smul, inv_mul_cancel₀ hR0.ne', one_smul]

/-- Explicit straight radial segment `γ₂(t) = ((1 - t) * r₁ + t * r₂) • torusAntiE0` (`0 < r₁ < r₂`). -/
def v2AsmRadialRay (r₁ r₂ t : ℝ) : Euc2 :=
  ((1 - t) * r₁ + t * r₂) • torusAntiE0

lemma v2AsmRadialRay_props {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ContDiff ℝ ∞ (v2AsmRadialRay r₁ r₂) ∧
    v2AsmRadialRay r₁ r₂ 0 = r₁ • torusAntiE0 ∧
    v2AsmRadialRay r₁ r₂ 1 = r₂ • torusAntiE0 ∧
    Function.Injective (v2AsmRadialRay r₁ r₂) ∧
    (∀ t : ℝ, deriv (v2AsmRadialRay r₁ r₂) t ≠ 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖v2AsmRadialRay r₁ r₂ t‖ = (1 - t) * r₁ + t * r₂ ∧
      r₁ ≤ ‖v2AsmRadialRay r₁ r₂ t‖ ∧ ‖v2AsmRadialRay r₁ r₂ t‖ ≤ r₂ ∧
      ‖v2AsmRadialRay r₁ r₂ t‖⁻¹ • v2AsmRadialRay r₁ r₂ t = torusAntiE0) := by
  have hdiff : r₂ - r₁ ≠ 0 := by linarith
  have hanti_ne : torusAntiE0 ≠ 0 := norm_ne_zero_iff.mp (by rw [v2Asm_norm_torusAntiE0]; norm_num)
  refine ⟨(((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const)).smul contDiff_const,
    by simp [v2AsmRadialRay], by simp [v2AsmRadialRay], ?_, ?_, ?_⟩
  · intro t₁ t₂ hEq
    have hs := smul_left_injective ℝ hanti_ne hEq
    nlinarith only [hs, hr₁₂]
  · intro t hd0
    have h1 : HasDerivAt (fun τ : ℝ => (1 - τ) * r₁ + τ * r₂) (r₂ - r₁) t := by
      have ha := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const r₁
      have hb := (hasDerivAt_id t).mul_const r₂
      exact (ha.add hb).congr_deriv (by ring)
    have h2 : HasDerivAt (v2AsmRadialRay r₁ r₂) ((r₂ - r₁) • torusAntiE0) t := h1.smul_const torusAntiE0
    rw [h2.deriv] at hd0
    exact hdiff (smul_left_injective ℝ hanti_ne (hd0.trans (zero_smul ℝ _).symm))
  · intro t ⟨ht0, ht1⟩
    have hpos : 0 < (1 - t) * r₁ + t * r₂ := by nlinarith
    have hn : ‖v2AsmRadialRay r₁ r₂ t‖ = (1 - t) * r₁ + t * r₂ := by
      unfold v2AsmRadialRay
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, v2Asm_norm_torusAntiE0, mul_one]
    refine ⟨hn, by nlinarith, by nlinarith, ?_⟩
    rw [hn]; unfold v2AsmRadialRay; rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- **Helper**: On a standardized exterior collar `extBasisModel4D side (collarLinMap Λ (u, w))`,
`‖u‖ ∈ [3/4, 1]`, `Λ ∈ (0, 1/2]`, `Λ * (1 - ‖u‖) ≤ ρ_big`, the image lies inside `W_big`. -/
lemma v2Asm_extBasis_mem_Wbig {W_big : Set Euc4} {ρ_big : ℝ}
    (hcov_th : ∀ (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
      |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ_big → torusThickMap θ φ v ∈ W_big)
    (hcov_ph : ∀ (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ_big → torusThickMap θ φ v ∈ W_big)
    (side : Bool) {Λ : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1 / 2)
    {u w : Euc2} (hu_lo : 3 / 4 ≤ ‖u‖) (hu_hi : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hr_le : Λ * (1 - ‖u‖) ≤ ρ_big) :
    extBasisModel4D side (collarLinMap Λ (euc2ProdToEuc4 (u, w))) ∈ W_big := by
  have hb := v2Asm_extBasis_collar_bounds side hΛ0 hΛ1 hu_lo hu_hi hw
  set z := extBasisModel4D side (collarLinMap Λ (euc2ProdToEuc4 (u, w)))
  have hrec : torusThickMap (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) = z := by
    have hu_pos : 0 < ‖u‖ := by linarith
    have hcl_n : ‖(euc4ToEuc2Prod (collarLinMap Λ (euc2ProdToEuc4 (u, w)))).1‖ = 1 - Λ * (1 - ‖u‖) := by
      have h1 : 0 < 1 - Λ * (1 - ‖u‖) := by nlinarith
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using collarLinMap_norm_fst (Λ := Λ) (z := euc2ProdToEuc4 (u, w))
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu_pos)
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h1)
    have hcl_s : (euc4ToEuc2Prod (collarLinMap Λ (euc2ProdToEuc4 (u, w)))).2 = w := by
      rw [collarLinMap_snd, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcl_d : ‖(euc4ToEuc2Prod (collarLinMap Λ (euc2ProdToEuc4 (u, w)))).1‖⁻¹ •
        (euc4ToEuc2Prod (collarLinMap Λ (euc2ProdToEuc4 (u, w)))).1 = ‖u‖⁻¹ • u := by
      have h1 : 0 < 1 - Λ * (1 - ‖u‖) := by nlinarith
      rw [hcl_n]; unfold collarLinMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
      rw [← mul_assoc, inv_mul_cancel₀ h1.ne', one_mul]
    rw [hb.2.1, hb.2.2.1, hb.2.2.2.1]
    dsimp only [z, extBasisModel4D]
    rw [hcl_s, hcl_d, hcl_n]
    congr 1; ring_nf
  rw [← hrec]
  have hθn : ‖torusThickInvTheta z‖ = 1 := by
    have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hb.1.1]
    unfold torusThickInvTheta; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hφn : ‖torusThickInvPhi z‖ = 1 := by
    have hpos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hb.1.2.2.1]
    unfold torusThickInvPhi; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hvn : ‖torusThickInvV z‖ ≤ 1 + ρ_big := by rw [hb.2.2.2.2.1]; linarith
  have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw
  have hcross0 : (rotAngle2D (w 0 / 8) torusAntiE0) 0 < 1 := by
    simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    have hc : 0 < Real.cos (w 0 / 8) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_le.mp hw0).1, Real.pi_gt_d2], by linarith [(abs_le.mp hw0).2, Real.pi_gt_d2]⟩
    linarith
  have hcross_ang : |torusUnitAngle (if side then torusThickInvTheta z else torusThickInvPhi z)| ≤ 1 / 4 := by
    rw [hb.2.2.2.2.2.2.1, abs_mul, abs_of_pos (by norm_num)]; linarith
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcross_ang
    exact hcov_ph _ _ _ hθn hφn (by rw [hb.2.2.1]; simpa using hcross0) hcross_ang hvn
  · simp only [↓reduceIte] at hcross_ang
    exact hcov_th _ _ _ hθn hφn (by rw [hb.2.1]; simpa using hcross0) hcross_ang hvn

set_option maxHeartbeats 1600000 in
/-- **Two-Segment Flat-Fiber Push-Off Diffeomorphism (`v2Asm_flatFiber_pushOff_diffeo`)**:
Given a standardized, thinned handle cap `C_self` (`side = false` = A, `side = true` = B) with dual
`C_other` on `(S, j)`, a sharp symmetric contraction `Δ` whose range inside `S.torusMap j '' W_big`
satisfies the `SymTorusInvariant R_tube ∧ B_wall` + `symBand` exclusion, an open tube embedding
`(W_tube, C_self.disc.extMap, inv_tube)` covering `(U_arc ∩ ClosedD2) × ClosedD2` with zero
other-sheet collisions against `C_self`, an interior arc `γ₁` from `u₀` to `r_mid • torusAntiE0`,
and the radial ray `γ₂` from `r_mid • torusAntiE0` to `(1 - ρ₀ / (4 * Λ_s)) • torusAntiE0`,
produces a global `SmoothDiffeo4D M` `Φ_push` supported in `(C_self '' (U_supp × {‖w‖ < 7/8})) ∪
(S.torusMap j '' {w ∈ W_big | ‖v‖ < 1 + ρ₀})` that pushes the **ENTIRE** flat fiber
`{C_self.disc.extMap (u₀, w) | ‖w‖ ≤ 1}` strictly off `Set.range Δ.disc.framing`! -/
theorem v2Asm_flatFiber_pushOff_diffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_s b_o : FramedDiskBoundary M K}
    (C_self : SmoothCap4D b_s) (C_other : SmoothCap4D b_o)
    {r_col_s Λ_s r_col_o Λ_o : ℝ}
    (hrcs_lo : 3 / 4 ≤ r_col_s) (hrcs_lt : r_col_s < 1)
    (hΛs0 : 0 < Λ_s) (hΛs1 : Λ_s ≤ 1 / 2)
    (hrco_lo : 3 / 4 ≤ r_col_o)
    (hΛo0 : 0 < Λ_o) (hΛo1 : Λ_o ≤ 1 / 2)
    (hCs_col : ∀ p : StandardHandle, r_col_s ≤ ‖(p.1 : Euc2)‖ →
      C_self.disc.framing p = S.torusMap j (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p))))
    (hCo_col : ∀ p : StandardHandle, r_col_o ≤ ‖(p.1 : Euc2)‖ →
      C_other.disc.framing p = S.torusMap j (extBasisModel4D (!side) (collarLinMap Λ_o (handleToEuc4 p))))
    -- Open torus embedding `(W_big, S.torusMap j, inv_big)`
    {W_big : Set Euc4} {inv_big : M → Euc4} {ρ₀ R_tube : ℝ}
    (hW_open : IsOpen W_big) (hW_dom : W_big ⊆ S.torusOpenDom j)
    (hW_tdom : W_big ⊆ torusThickOpenDom) (hFW_open : IsOpen (S.torusMap j '' W_big))
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_big (S.torusMap j '' W_big))
    (hleft : ∀ z ∈ W_big, inv_big (S.torusMap j z) = z)
    (hright : ∀ y ∈ S.torusMap j '' W_big, S.torusMap j (inv_big y) = y)
    (hbase_av : ∀ w ∈ W_big, ((torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ 0) →
      S.torusMap j w ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))
    (hcov_th : ∀ (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
      |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀ → torusThickMap θ φ v ∈ W_big)
    (hcov_ph : ∀ (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀ → torusThickMap θ φ v ∈ W_big)
    (hR0 : 0 < R_tube) (hR1024 : R_tube ≤ 1 / 1024)
    (hρ0 : 0 < ρ₀) (hρ16 : ρ₀ ≤ 1 / 16)
    (hρ_col_s : ρ₀ ≤ (1 / 2) * Λ_s * (1 - r_col_s))
    -- Interior parts of `C_self` and `C_other` avoid the `ρ₀`-shell around `S.torusMap j`
    (hCs_in_av : Disjoint (C_self.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_col_s})
      (S.torusMap j '' {w : Euc4 | w ∈ W_big ∧ ‖torusThickInvV w‖ < 1 + ρ₀}))
    (hCo_in_av : Disjoint (C_other.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_col_o})
      (S.torusMap j '' {w : Euc4 | w ∈ W_big ∧ ‖torusThickInvV w‖ < 1 + ρ₀}))
    (hCs_col_W : ∀ u w : Euc2, r_col_s ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
      extBasisModel4D side (collarLinMap Λ_s (euc2ProdToEuc4 (u, w))) ∈ W_big)
    (hCo_col_W : ∀ u w : Euc2, r_col_o ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
      extBasisModel4D (!side) (collarLinMap Λ_o (euc2ProdToEuc4 (u, w))) ∈ W_big)
    -- Sharp contracted-cap `Δ` range decomposition
    (Δ_set : Set M)
    (hΔ_in_shell : ∀ w ∈ W_big, ‖torusThickInvV w‖ < 1 + ρ₀ → S.torusMap j w ∈ Δ_set →
      S.torusMap j w ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ∨
      (‖torusThickInvV w‖ < 1 + 3 * ρ₀ / 4 ∧ SymTorusInvariant R_tube w ∧
        (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
          |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))) ∨
      S.torusMap j w ∈ C_self.symBand ∨
      S.torusMap j w ∈ C_other.symBand)
    -- Open arc-tube embedding around `C_self`
    {W_tube : Set Euc4} {inv_tube : M → Euc4} {U_arc : Set Euc2}
    (hWt_open : IsOpen W_tube) (hFWt_open : IsOpen (C_self.disc.extMap '' W_tube))
    (hinvt_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tube (C_self.disc.extMap '' W_tube))
    (hleft_t : ∀ z ∈ W_tube, inv_tube (C_self.disc.extMap z) = z)
    (hright_t : ∀ y ∈ C_self.disc.extMap '' W_tube, C_self.disc.extMap (inv_tube y) = y)
    (hUarc_open : IsOpen U_arc)
    (hUarc_W : ∀ u ∈ U_arc, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → euc2ProdToEuc4 (u, w) ∈ W_tube)
    (hUarc_noself : ∀ z ∈ W_tube, (euc4ToEuc2Prod z).1 ∈ U_arc → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
      C_self.disc.extMap z = C_self.disc.framing p → handleToEuc4 p = z)
    (hΔ_in_tube : ∀ u ∈ U_arc, ‖u‖ < 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
      C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∉
        S.torusMap j '' {w' : Euc4 | w' ∈ W_big ∧ ‖torusThickInvV w'‖ < 1 + ρ₀} →
      C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ Δ_set →
      C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ C_self.symBand)
    -- Interior hit point `u₀` and quadratic arc `γ₁` to `r_mid • torusAntiE0`
    {u₀ : Euc2} (hu₀_lt : ‖u₀‖ < r_col_s)
    {γ₁ : ℝ → Euc2} (hγ₁_cd : ContDiff ℝ ∞ γ₁) (hγ₁_inj : Function.Injective γ₁)
    (hγ₁_imm : ∀ t : ℝ, deriv γ₁ t ≠ 0)
    (hγ₁_0 : γ₁ 0 = u₀)
    (hγ₁_1 : γ₁ 1 = ((r_col_s + (1 - ρ₀ / Λ_s)) / 2) • torusAntiE0)
    (hγ₁_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ₁ t‖ ≤ (r_col_s + (1 - ρ₀ / Λ_s)) / 2)
    (hγ₁_U : γ₁ '' Set.Icc (0 : ℝ) 1 ⊆ U_arc)
    (hray_U : ∀ r : ℝ, (r_col_s + (1 - ρ₀ / Λ_s)) / 2 ≤ r → r ≤ 1 → r • torusAntiE0 ∈ U_arc) :
    ∃ (Φ_push : SmoothDiffeo4D M) (U_supp : Set Euc2),
      IsOpen U_supp ∧ U_supp ⊆ U_arc ∧ U_supp ⊆ OpenD2 ∧
      (∀ x : M,
        x ∉ C_self.disc.extMap '' {z : Euc4 | z ∈ W_tube ∧ (euc4ToEuc2Prod z).1 ∈ U_supp ∧
              ‖(euc4ToEuc2Prod z).2‖ < 7 / 8} →
        x ∉ S.torusMap j '' {w : Euc4 | w ∈ W_big ∧ ‖torusThickInvV w‖ < 1 + ρ₀} →
        Φ_push x = x) ∧
      (∀ x : M,
        x ∈ C_self.disc.extMap '' {z : Euc4 | z ∈ W_tube ∧ (euc4ToEuc2Prod z).1 ∈ U_supp ∧
              ‖(euc4ToEuc2Prod z).2‖ < 7 / 8} ∨
        x ∈ S.torusMap j '' {w : Euc4 | w ∈ W_big ∧ ‖torusThickInvV w‖ < 1 + ρ₀} →
        Φ_push x ∈ C_self.disc.extMap '' {z : Euc4 | z ∈ W_tube ∧ (euc4ToEuc2Prod z).1 ∈ U_supp ∧
              ‖(euc4ToEuc2Prod z).2‖ < 7 / 8} ∨
        Φ_push x ∈ S.torusMap j '' {w : Euc4 | w ∈ W_big ∧ ‖torusThickInvV w‖ < 1 + ρ₀}) ∧
      (∀ w : Euc2, ‖w‖ ≤ 1 →
        Φ_push (C_self.disc.extMap (euc2ProdToEuc4 (u₀, w))) ∉ Δ_set) := by
  classical
  have hρ_div : ρ₀ / Λ_s ≤ (1 - r_col_s) / 2 := by
    rw [div_le_iff₀ hΛs0]; linarith
  let r_cut : ℝ := 1 - ρ₀ / Λ_s
  let r_mid : ℝ := (r_col_s + r_cut) / 2
  let ε_min : ℝ := ρ₀ / 16
  let r_end : ℝ := 1 - ρ₀ / (4 * Λ_s)
  let r_hi : ℝ := 1 - 2 * ε_min / Λ_s
  have hrc_gt : r_col_s < r_cut := by dsimp only [r_cut]; linarith
  have hrm_gt : r_col_s < r_mid := by dsimp only [r_mid]; linarith
  have hrm_lt : r_mid < r_cut := by dsimp only [r_mid]; linarith
  have hrend_gt : r_cut < r_end := by
    dsimp only [r_cut, r_end]
    have hpos : 0 < ρ₀ / Λ_s := div_pos hρ0 hΛs0
    have : ρ₀ / (4 * Λ_s) = (ρ₀ / Λ_s) / 4 := by field_simp [hΛs0.ne']
    linarith
  have hrend_lt : r_end < r_hi := by
    dsimp only [r_end, r_hi, ε_min]
    have hpos : 0 < ρ₀ / Λ_s := div_pos hρ0 hΛs0
    have h1 : ρ₀ / (4 * Λ_s) = (ρ₀ / Λ_s) / 4 := by field_simp [hΛs0.ne']
    have h2 : 2 * (ρ₀ / 16) / Λ_s = (ρ₀ / Λ_s) / 8 := by field_simp [hΛs0.ne']; ring
    linarith
  have hrhi_lt1 : r_hi < 1 := by
    dsimp only [r_hi, ε_min]
    have : 0 < 2 * (ρ₀ / 16) / Λ_s := by positivity
    linarith
  -- Step 1: Open strip `U₁ ⊆ U_arc ∩ {‖u‖ < r_cut}` around `γ₁([0, 1])`.
  let U₁ : Set Euc2 := U_arc ∩ {u : Euc2 | ‖u‖ < r_cut}
  have hU₁_open : IsOpen U₁ := hUarc_open.inter (isOpen_lt continuous_norm continuous_const)
  have hγ₁_U₁ : γ₁ '' Set.Icc (0 : ℝ) 1 ⊆ U₁ := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hγ₁_U ⟨t, ht, rfl⟩, lt_of_le_of_lt (hγ₁_le t ht) hrm_lt⟩
  -- Step 2: Open collar strip `U₂ ⊆ U_arc ∩ {r_col_s < ‖u‖ < r_hi, dir 0 < 1, |angle dir| < min (R_tube/16) (1/512)}`.
  let ang_lim : ℝ := min (R_tube / 16) (1 / 512)
  have hang_pos : 0 < ang_lim := lt_min (by positivity) (by norm_num)
  let U₂ : Set Euc2 := U_arc ∩ {u : Euc2 | r_col_s < ‖u‖ ∧ ‖u‖ < r_hi ∧
    (‖u‖⁻¹ • u) 0 < 1 ∧ |torusUnitAngle (‖u‖⁻¹ • u)| < ang_lim}
  have hU₂_open : IsOpen U₂ := by
    have hO0 : IsOpen {u : Euc2 | r_col_s < ‖u‖} := isOpen_lt continuous_const continuous_norm
    have hO1 : IsOpen {u : Euc2 | ‖u‖ < r_hi} := isOpen_lt continuous_norm continuous_const
    have hdir_cont : ContinuousOn (fun u : Euc2 => ‖u‖⁻¹ • u) {u : Euc2 | r_col_s < ‖u‖} :=
      (continuous_norm.continuousOn.inv₀ fun u hu => by
        change r_col_s < ‖u‖ at hu; exact (by linarith only [hu, hrcs_lo] : 0 < ‖u‖).ne').smul continuousOn_id
    have hO2 : IsOpen ({u : Euc2 | r_col_s < ‖u‖} ∩ {u : Euc2 | (‖u‖⁻¹ • u) 0 < 1}) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hdir_cont).isOpen_inter_preimage
        hO0 isOpen_Iio
    have hang_cont : ContinuousOn (fun u : Euc2 => |torusUnitAngle (‖u‖⁻¹ • u)|)
        ({u : Euc2 | r_col_s < ‖u‖} ∩ {u : Euc2 | (‖u‖⁻¹ • u) 0 < 1}) :=
      (contDiffOn_torusUnitAngle.continuousOn.comp (hdir_cont.mono inter_subset_left)
        (fun u hu => hu.2)).abs
    have hO3 : IsOpen (({u : Euc2 | r_col_s < ‖u‖} ∩ {u : Euc2 | (‖u‖⁻¹ • u) 0 < 1}) ∩
        {u : Euc2 | |torusUnitAngle (‖u‖⁻¹ • u)| < ang_lim}) :=
      hang_cont.isOpen_inter_preimage hO2 isOpen_Iio
    have hEq : U₂ = U_arc ∩ ({u : Euc2 | ‖u‖ < r_hi} ∩ (({u : Euc2 | r_col_s < ‖u‖} ∩ {u : Euc2 | (‖u‖⁻¹ • u) 0 < 1}) ∩
        {u : Euc2 | |torusUnitAngle (‖u‖⁻¹ • u)| < ang_lim})) := by
      ext u; simp only [U₂, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hEq]
    exact hUarc_open.inter (hO1.inter hO3)
  let γ₂ : ℝ → Euc2 := v2AsmRadialRay r_mid r_end
  obtain ⟨hγ₂_cd, hγ₂_0, hγ₂_1, hγ₂_inj, hγ₂_imm, hγ₂_bds⟩ :=
    v2AsmRadialRay_props (by linarith only [hrcs_lo, hrm_gt]) (lt_trans hrm_lt hrend_gt)
  have hγ₂_U₂ : γ₂ '' Set.Icc (0 : ℝ) 1 ⊆ U₂ := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hn, hlo, hhi, hdir⟩ := hγ₂_bds t ht
    refine ⟨?_, by linarith only [hlo, hrm_gt], by linarith only [hhi, hrend_lt], ?_, ?_⟩
    · exact hray_U ((1 - t) * r_mid + t * r_end) (by change r_mid ≤ _; linarith only [hn, hlo]) (by linarith only [hn, hhi, hrend_lt, hrhi_lt1])
    · rw [hdir]; simp [torusAntiE0]
    · rw [hdir, v2Asm_torusUnitAngle_antiE0, abs_zero]; exact hang_pos
  -- Step 3: Two flat-fiber arc slides `Φ₁` (`u₀ → r_mid • -e₀`) and `Φ₂` (`r_mid • -e₀ → r_end • -e₀`).
  have hF_t_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C_self.disc.extMap W_tube :=
    C_self.disc.contMDiff_extMap.contMDiffOn
  obtain ⟨Φ₁, hΦ₁_out, hΦ₁_w, hΦ₁_slide⟩ :=
    exists_flat_fiber_arc_slide_diffeo hWt_open hFWt_open hF_t_cd hinvt_cd hleft_t hright_t
      hγ₁_cd hγ₁_inj hγ₁_imm (r_in := 13 / 16) (r_out := 7 / 8) (by norm_num) (by norm_num)
      (fun t ht w hw => hUarc_W (γ₁ t) (hγ₁_U ⟨t, ht, rfl⟩) (by linarith [hγ₁_le t ht]) w (by linarith))
      hU₁_open hγ₁_U₁
  obtain ⟨Φ₂, hΦ₂_out, hΦ₂_w, hΦ₂_slide⟩ :=
    exists_flat_fiber_arc_slide_diffeo hWt_open hFWt_open hF_t_cd hinvt_cd hleft_t hright_t
      hγ₂_cd hγ₂_inj hγ₂_imm (r_in := 13 / 16) (r_out := 7 / 8) (by norm_num) (by norm_num)
      (fun t ht w hw => hUarc_W (γ₂ t) (hγ₂_U₂ ⟨t, ht, rfl⟩).1
        (by linarith [(hγ₂_bds t ht).2.2.1]) w (by linarith))
      hU₂_open hγ₂_U₂
  -- Step 4: Torus band push-off diffeomorphism `Φ_band` (for `side = false` or `side = true`).
  let U_supp : Set Euc2 := U₁ ∪ U₂
  have hUsupp_open : IsOpen U_supp := hU₁_open.union hU₂_open
  have hUsupp_arc : U_supp ⊆ U_arc := union_subset inter_subset_left inter_subset_left
  have hUsupp_D2 : U_supp ⊆ OpenD2 := by
    rintro u (⟨_, hlt⟩ | ⟨_, _, hlt, _, _⟩)
    · change ‖u‖ < r_cut at hlt
      rw [OpenD2, mem_ball_zero_iff]; linarith only [hlt, hrend_gt, hrend_lt, hrhi_lt1]
    · change ‖u‖ < r_hi at hlt
      rw [OpenD2, mem_ball_zero_iff]; linarith only [hlt, hrhi_lt1]
  -- Auxiliary exclusion helpers on `S.torusMap j '' {w ∈ W_big | ‖v‖ < 1 + ρ₀}`:
  have hsymSelf_bds : ∀ w ∈ W_big, ‖torusThickInvV w‖ < 1 + ρ₀ →
      S.torusMap j w ∈ C_self.symBand →
      1 ≤ ‖torusThickInvV w‖ ∧
      |(torusThickInvV w) 1| < 1 / 64 ∧
      |torusUnitAngle (if side then torusThickInvTheta w else torusThickInvPhi w)| ≤ 5 / 64 ∧
      (side = false → (15 / 16 : ℝ) < (torusThickInvV w) 0) ∧
      (side = true → (torusThickInvV w) 0 < -(15 / 16 : ℝ)) := by
    intro w hwW hvn ⟨p, ⟨hp58, hp116⟩, hEq⟩
    have hpr : r_col_s ≤ ‖(p.1 : Euc2)‖ := by
      by_contra hlt
      exact Set.disjoint_left.mp hCs_in_av ⟨p, le_of_not_ge hlt, rfl⟩ ⟨w, ⟨hwW, hvn⟩, hEq.symm⟩
    rw [hCs_col p hpr] at hEq
    have hpe : handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) := rfl
    rw [hpe] at hEq
    have hzW := hCs_col_W p.1.1 p.2.1 hpr (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
    have hweq : extBasisModel4D side (collarLinMap Λ_s (euc2ProdToEuc4 (p.1.1, p.2.1))) = w := by
      have := congrArg inv_big hEq; rwa [hleft _ hzW, hleft _ hwW] at this
    rw [← hweq]
    have hb := v2Asm_extBasis_collar_bounds side hΛs0 hΛs1 (le_trans hrcs_lo hpr)
      (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
    have hsb := hb.2.2.2.2.2.2.2.2.2 hp58 hp116
    refine ⟨?_, hsb.1, hsb.2.1, hsb.2.2.1, hsb.2.2.2⟩
    rw [hb.2.2.2.2.1]; nlinarith only [hΛs0, mem_closedBall_zero_iff.mp p.1.2]
  have hsymOther_bds : ∀ w ∈ W_big, ‖torusThickInvV w‖ < 1 + ρ₀ →
      S.torusMap j w ∈ C_other.symBand →
      1 ≤ ‖torusThickInvV w‖ ∧
      |(torusThickInvV w) 1| < 1 / 64 ∧
      (side = false → (torusThickInvV w) 0 < -(15 / 16 : ℝ)) ∧
      (side = true → (15 / 16 : ℝ) < (torusThickInvV w) 0) := by
    intro w hwW hvn ⟨p, ⟨hp58, hp116⟩, hEq⟩
    have hpr : r_col_o ≤ ‖(p.1 : Euc2)‖ := by
      by_contra hlt
      exact Set.disjoint_left.mp hCo_in_av ⟨p, le_of_not_ge hlt, rfl⟩ ⟨w, ⟨hwW, hvn⟩, hEq.symm⟩
    rw [hCo_col p hpr] at hEq
    have hpe : handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) := rfl
    rw [hpe] at hEq
    have hzW := hCo_col_W p.1.1 p.2.1 hpr (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
    have hweq : extBasisModel4D (!side) (collarLinMap Λ_o (euc2ProdToEuc4 (p.1.1, p.2.1))) = w := by
      have := congrArg inv_big hEq; rwa [hleft _ hzW, hleft _ hwW] at this
    rw [← hweq]
    have hb := v2Asm_extBasis_collar_bounds (!side) hΛo0 hΛo1 (le_trans hrco_lo hpr)
      (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
    have hsb := hb.2.2.2.2.2.2.2.2.2 hp58 hp116
    refine ⟨?_, hsb.1, fun hf => hsb.2.2.2 (by simp [hf]), fun ht => hsb.2.2.1 (by simp [ht])⟩
    rw [hb.2.2.2.2.1]; nlinarith only [hΛo0, mem_closedBall_zero_iff.mp p.1.2]
  -- Helper: any `u ∈ U_supp` with `C_self(u, w)` in the `ρ₀`-shell must lie in `U₂`!
  have hshell_forces_U2 : ∀ {u w : Euc2}, u ∈ U_supp → ‖w‖ ≤ 1 →
      C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∈
        S.torusMap j '' {w' : Euc4 | w' ∈ W_big ∧ ‖torusThickInvV w'‖ < 1 + ρ₀} →
      u ∈ U₂ := by
    intro u w hu hw hmem
    rcases hu with hu1 | hu2
    · exfalso
      have hu_lt : ‖u‖ < r_cut := hu1.2
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨w, mem_closedBall_zero_iff.mpr hw⟩)
      have heq : C_self.disc.extMap (euc2ProdToEuc4 (u, w)) = C_self.disc.framing p := C_self.disc.extMap_eq p
      rw [heq] at hmem
      by_cases hle : ‖u‖ ≤ r_col_s
      · exact Set.disjoint_left.mp hCs_in_av ⟨p, hle, rfl⟩ hmem
      · have hge : r_col_s ≤ ‖u‖ := le_of_not_ge hle
        rw [hCs_col p hge] at hmem
        rcases hmem with ⟨w', ⟨hw'W, hw'n⟩, hEq'⟩
        have hpe : handleToEuc4 p = euc2ProdToEuc4 (u, w) := rfl
        rw [hpe] at hEq'
        have hzW := hCs_col_W u w hge (by linarith only [hu_lt, hrend_gt, hrend_lt, hrhi_lt1]) hw
        have hweq : w' = extBasisModel4D side (collarLinMap Λ_s (euc2ProdToEuc4 (u, w))) := by
          have := congrArg inv_big hEq'; rwa [hleft _ hw'W, hleft _ hzW] at this
        have hb := v2Asm_extBasis_collar_bounds side hΛs0 hΛs1 (le_trans hrcs_lo hge) (by linarith) hw
        rw [hweq, hb.2.2.2.2.1] at hw'n
        have : ρ₀ / Λ_s < 1 - ‖u‖ := by dsimp only [r_cut] at hu_lt; linarith
        have : ρ₀ < Λ_s * (1 - ‖u‖) := (div_lt_iff₀ hΛs0).mp this |>.trans_eq (mul_comm _ _)
        linarith
    · exact hu2
  -- Helper: `C_self(u, w) ∉ C_self.symBand` whenever `u ∈ U_arc`, `‖u‖ ≤ 1`, `13/16 ≤ ‖w‖ ≤ 1`.
  have hwall_not_sym : ∀ {u w : Euc2}, u ∈ U_arc → ‖u‖ ≤ 1 → 13 / 16 ≤ ‖w‖ → ‖w‖ ≤ 1 →
      C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∉ C_self.symBand := by
    intro u w hu hu1 hw13 hw1 ⟨p, ⟨hp58, _⟩, hEq⟩
    have hzW := hUarc_W u hu hu1 w hw1
    have hpeq := hUarc_noself _ hzW (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu)
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu1)
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hw1) p hEq.symm
    have hw_eq : (p.2 : Euc2) = w := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).2) hpeq
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    rw [hw_eq] at hp58; linarith
  -- Track preservation of the slide support `S_tube := C_self '' {z ∈ W_tube | u ∈ U_supp ∧ ‖w‖ < 7/8}`:
  let S_tube : Set M := C_self.disc.extMap ''
    {z : Euc4 | z ∈ W_tube ∧ (euc4ToEuc2Prod z).1 ∈ U_supp ∧ ‖(euc4ToEuc2Prod z).2‖ < 7 / 8}
  let S_shell : Set M := S.torusMap j '' {w : Euc4 | w ∈ W_big ∧ ‖torusThickInvV w‖ < 1 + ρ₀}
  have hΦ₁_keep : ∀ x, x ∉ S_tube → Φ₁ x = x := fun x hx =>
    hΦ₁_out x fun ⟨z, ⟨hzW, hz1, hz2⟩, hEq⟩ => hx ⟨z, ⟨hzW, Or.inl hz1, hz2⟩, hEq⟩
  have hΦ₂_keep : ∀ x, x ∉ S_tube → Φ₂ x = x := fun x hx =>
    hΦ₂_out x fun ⟨z, ⟨hzW, hz1, hz2⟩, hEq⟩ => hx ⟨z, ⟨hzW, Or.inr hz1, hz2⟩, hEq⟩
  have hΦ₁_maps : ∀ x ∈ S_tube, Φ₁ x ∈ S_tube := fun x hx => by
    by_contra hnot
    have hfix : Φ₁ x = x := Φ₁.toHomeomorph.injective (hΦ₁_keep (Φ₁ x) hnot)
    exact hnot (hfix.symm ▸ hx)
  have hΦ₂_maps : ∀ x ∈ S_tube, Φ₂ x ∈ S_tube := fun x hx => by
    by_contra hnot
    have hfix : Φ₂ x = x := Φ₂.toHomeomorph.injective (hΦ₂_keep (Φ₂ x) hnot)
    exact hnot (hfix.symm ▸ hx)
  -- Helper: `Φ₂ (Φ₁ (C_self (u₀, w)))` stays in `C_self '' (U_supp × {w})` with the exact same `w`!
  have hslide_wall : ∀ w : Euc2, ‖w‖ < 7 / 8 →
      ∃ u' ∈ U_supp, Φ₂ (Φ₁ (C_self.disc.extMap (euc2ProdToEuc4 (u₀, w)))) =
        C_self.disc.extMap (euc2ProdToEuc4 (u', w)) := by
    intro w hw
    have hu0_U1 : u₀ ∈ U₁ := by rw [← hγ₁_0]; exact hγ₁_U₁ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hz0W : euc2ProdToEuc4 (u₀, w) ∈ W_tube :=
      hUarc_W u₀ hu0_U1.1 (by linarith only [hu₀_lt, hrcs_lt]) w (by linarith only [hw])
    have hx0_St : C_self.disc.extMap (euc2ProdToEuc4 (u₀, w)) ∈ S_tube :=
      ⟨_, ⟨hz0W, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact Or.inl hu0_U1,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw⟩, rfl⟩
    have hx2_St : Φ₂ (Φ₁ (C_self.disc.extMap (euc2ProdToEuc4 (u₀, w)))) ∈ S_tube :=
      hΦ₂_maps _ (hΦ₁_maps _ hx0_St)
    obtain ⟨z1, hz1W, hEq1, hw1⟩ := hΦ₁_w _ hz0W
    obtain ⟨z2, hz2W, hEq2, hw2⟩ := hΦ₂_w _ hz1W
    rcases hx2_St with ⟨z', ⟨hz'W, hz'u, _⟩, hEq'⟩
    have hzz : z' = z2 := by
      have := congrArg inv_tube (hEq'.trans (hEq1 ▸ hEq2))
      rwa [hleft_t _ hz'W, hleft_t _ hz2W] at this
    have hw_eq : (euc4ToEuc2Prod z2).2 = w := by
      rw [hw2, hw1, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨(euc4ToEuc2Prod z2).1, hzz ▸ hz'u, ?_⟩
    rw [hEq1, hEq2, ← hw_eq, euc2ProdToEuc4_euc4ToEuc2Prod]
  -- Helper: check `Φ_push` works for both `side = false` (`pushOff_CA_band_diffeo`) and `side = true` (`pushOff_CB_band_diffeo`).
  cases side
  · -- Case `side = false` (`C_A`)
    obtain ⟨Φ_b, hΦb_out, _, hΦb_taper, hΦb_act⟩ :=
      pushOff_CA_band_diffeo hW_open hW_tdom hFW_open ((S.contMDiffOn_torusMap j).mono hW_dom)
        hinv_cd hleft hright hR0 hR1024 hρ0 hρ16 (ε_min := ε_min) (by dsimp [ε_min]; positivity)
        (by dsimp [ε_min]; linarith) hcov_th
    let S_supp_b : Set M := S.torusMap j '' {w : Euc4 | w ∈ W_big ∧ (torusThickInvTheta w) 0 < 1 ∧
      |torusUnitAngle (torusThickInvTheta w)| < R_tube / 4 ∧ ‖torusThickInvV w‖ < 1 + ρ₀}
    have hSb_sub : S_supp_b ⊆ S_shell := fun _ ⟨w, hw, hEq⟩ => ⟨w, ⟨hw.1, hw.2.2.2⟩, hEq⟩
    have hΦb_keep_sh : ∀ x, x ∉ S_shell → Φ_b x = x := fun x hx => hΦb_out x fun hs => hx (hSb_sub hs)
    have hΦb_maps_sh : ∀ x ∈ S_shell, Φ_b x ∈ S_shell := fun x hx => by
      by_contra hnot
      have hfix : Φ_b x = x := Φ_b.toHomeomorph.injective (hΦb_keep_sh (Φ_b x) hnot)
      exact hnot (hfix.symm ▸ hx)
    have hΦb_not_base : ∀ w ∈ W_big, (torusThickInvTheta w) 0 < 1 →
        |torusUnitAngle (torusThickInvTheta w)| ≤ R_tube / 16 → ‖torusThickInvV w‖ < 1 + ρ₀ →
        ∀ w' ∈ W_big, Φ_b (S.torusMap j w) = S.torusMap j w' →
        S.torusMap j w' ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) := by
      intro w hwW hθ0 hα hvn w' hw'W hEq
      have hmem_b : S.torusMap j w ∈ S_supp_b := ⟨w, ⟨hwW, hθ0, by linarith only [hα, hR0], hvn⟩, rfl⟩
      have hmem_b' : S.torusMap j w' ∈ S_supp_b := by
        rw [← hEq]; by_contra hnot
        have hfix : Φ_b (S.torusMap j w) = S.torusMap j w := Φ_b.toHomeomorph.injective (hΦb_out _ hnot)
        exact hnot (hfix.symm ▸ hmem_b)
      rcases hmem_b' with ⟨w'', ⟨hw''W, hθ0'', hα'', _⟩, hEq''⟩
      have hww : w'' = w' := by have := congrArg inv_big hEq''; rwa [hleft _ hw''W, hleft _ hw'W] at this
      subst hww
      have hθn : ‖torusThickInvTheta w''‖ = 1 := by
        have hpos : 0 < ‖(euc4ToEuc2Prod w'').1‖ := by linarith [(hW_tdom hw''W).1]
        unfold torusThickInvTheta; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      exact hbase_av w'' hw''W (Or.inl (v2Asm_theta0_le_neg_half hθn hθ0'' (by linarith)))
    let Φ_push : SmoothDiffeo4D M := (Φ₁.trans Φ₂).trans Φ_b
    refine ⟨Φ_push, U_supp, hUsupp_open, hUsupp_arc, hUsupp_D2, ?_, ?_, ?_⟩
    · intro x hx1 hx2; change Φ_b (Φ₂ (Φ₁ x)) = x
      rw [hΦ₁_keep x hx1, hΦ₂_keep x hx1, hΦb_keep_sh x hx2]
    · intro x hx; change Φ_b (Φ₂ (Φ₁ x)) ∈ S_tube ∨ Φ_b (Φ₂ (Φ₁ x)) ∈ S_shell
      have h12 : Φ₂ (Φ₁ x) ∈ S_tube ∨ Φ₂ (Φ₁ x) ∈ S_shell := by
        rcases hx with ht | hs
        · exact Or.inl (hΦ₂_maps _ (hΦ₁_maps _ ht))
        · by_cases ht : x ∈ S_tube
          · exact Or.inl (hΦ₂_maps _ (hΦ₁_maps _ ht))
          · rw [hΦ₁_keep x ht, hΦ₂_keep x ht]; exact Or.inr hs
      rcases h12 with ht | hs
      · by_cases hs' : Φ₂ (Φ₁ x) ∈ S_shell
        · exact Or.inr (hΦb_maps_sh _ hs')
        · rw [hΦb_keep_sh _ hs']; exact Or.inl ht
      · exact Or.inr (hΦb_maps_sh _ hs)
    · intro w hw1; change Φ_b (Φ₂ (Φ₁ (C_self.disc.extMap (euc2ProdToEuc4 (u₀, w))))) ∉ Δ_set
      have hu0_U1 : u₀ ∈ U₁ := by rw [← hγ₁_0]; exact hγ₁_U₁ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      by_cases hw13 : ‖w‖ ≤ 13 / 16
      · -- Subcase 1: slid flat cap (`‖w‖ ≤ 13/16`)
        rw [← hγ₁_0, hΦ₁_slide w hw13, hγ₁_1, ← hγ₂_0, hΦ₂_slide w hw13, hγ₂_1]
        let u_e : Euc2 := r_end • torusAntiE0
        have hue_norm : ‖u_e‖ = r_end := by
          dsimp only [u_e]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), v2Asm_norm_torusAntiE0, mul_one]
        have hue_dir : ‖u_e‖⁻¹ • u_e = torusAntiE0 := by
          rw [hue_norm]; dsimp only [u_e]; rw [smul_smul, inv_mul_cancel₀ (by linarith : r_end ≠ 0), one_smul]
        let pe : StandardHandle := (⟨u_e, mem_closedBall_zero_iff.mpr (by linarith)⟩,
          ⟨w, mem_closedBall_zero_iff.mpr hw1⟩)
        have hpe : C_self.disc.extMap (euc2ProdToEuc4 (u_e, w)) =
            S.torusMap j (extBasisModel4D false (collarLinMap Λ_s (euc2ProdToEuc4 (u_e, w)))) :=
          (C_self.disc.extMap_eq pe).trans (hCs_col pe (by rw [show (pe.1 : Euc2) = u_e from rfl, hue_norm]; linarith only [hrc_gt, hrend_gt]))
        rw [hpe]
        set z := extBasisModel4D false (collarLinMap Λ_s (euc2ProdToEuc4 (u_e, w)))
        have hzW : z ∈ W_big := hCs_col_W u_e w (by rw [hue_norm]; linarith only [hrc_gt, hrend_gt])
          (by rw [hue_norm]; linarith only [hrend_lt, hrhi_lt1]) hw1
        have hb := v2Asm_extBasis_collar_bounds false hΛs0 hΛs1
          (by rw [hue_norm]; linarith only [hrcs_lo, hrc_gt, hrend_gt])
          (by rw [hue_norm]; linarith only [hrend_lt, hrhi_lt1]) hw1
        have hdir0 : (‖u_e‖⁻¹ • u_e) 0 < 1 := by rw [hue_dir]; simp [torusAntiE0]
        have hrv : ‖torusThickInvV z‖ = 1 + ρ₀ / 4 := by
          rw [hb.2.2.2.2.1, hue_norm]; dsimp only [r_end]; field_simp [hΛs0.ne']; ring
        have hα0 : torusUnitAngle (torusThickInvTheta z) = 0 := by
          rw [hb.2.1]; simp only [Bool.false_eq_true, ↓reduceIte, hue_dir, v2Asm_torusUnitAngle_antiE0]
        have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw1
        have hw1' : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw1
        obtain ⟨w', hw'W, hEq', hvn', hv0', _, hv1', hbig, _, hcap⟩ :=
          hΦb_act z hzW (hb.2.2.2.2.2.1 hdir0) (by rw [hα0, abs_zero]; positivity)
            (by have := hb.2.2.2.2.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte] at this; rw [this, abs_mul, abs_of_pos (by norm_num)]; linarith)
            (by rw [hb.2.2.2.2.2.2.2.1, abs_mul, abs_of_pos (by norm_num)]; linarith)
            (by rw [hrv]; dsimp [ε_min]; linarith) (by rw [hrv]; linarith)
        rw [hEq']; intro hΔ
        have hvn'_lt : ‖torusThickInvV w'‖ < 1 + ρ₀ := by linarith
        rcases hΔ_in_shell w' hw'W hvn'_lt hΔ with hbase | ⟨_, hSinv, _⟩ | hSelf | hOther
        · exact hΦb_not_base z hzW (by rw [hb.2.1]; simpa using hdir0) (by rw [hα0, abs_zero]; positivity)
            (by rw [hrv]; linarith) w' hw'W hEq' hbase
        · by_cases hv1 : (1 / 24 : ℝ) ≤ |(torusThickInvV z) 1|
          · exact (hbig hv1).1 hSinv
          · exact (hcap (not_le.mp hv1) (by rw [hrv]; linarith)).1 hSinv
        · have hs := hsymSelf_bds w' hw'W hvn'_lt hSelf
          by_cases hv1 : (1 / 24 : ℝ) ≤ |(torusThickInvV z) 1|
          · linarith [(hbig hv1).2, hs.2.1]
          · linarith [(hcap (not_le.mp hv1) (by rw [hrv]; linarith)).2, hs.1]
        · have ho := hsymOther_bds w' hw'W hvn'_lt hOther
          linarith [ho.2.2.1 rfl]
      · by_cases hw78 : ‖w‖ < 7 / 8
        · -- Subcase 2: stretched outer wall (`13/16 < ‖w‖ < 7/8`)
          obtain ⟨u', hu'S, hEq12⟩ := hslide_wall w hw78
          rw [hEq12]
          by_cases hsh : C_self.disc.extMap (euc2ProdToEuc4 (u', w)) ∈ S_shell
          · have hu'2 : u' ∈ U₂ := hshell_forces_U2 hu'S hw1 hsh
            have hu'_lo : r_col_s < ‖u'‖ := hu'2.2.1
            have hu'_hi : ‖u'‖ < r_hi := hu'2.2.2.1
            have hu'_d0 : (‖u'‖⁻¹ • u') 0 < 1 := hu'2.2.2.2.1
            have hu'_ang : |torusUnitAngle (‖u'‖⁻¹ • u')| < ang_lim := hu'2.2.2.2.2
            let pu : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr (by linarith)⟩,
              ⟨w, mem_closedBall_zero_iff.mpr hw1⟩)
            have hpu : C_self.disc.extMap (euc2ProdToEuc4 (u', w)) =
                S.torusMap j (extBasisModel4D false (collarLinMap Λ_s (euc2ProdToEuc4 (u', w)))) :=
              (C_self.disc.extMap_eq pu).trans (hCs_col pu hu'_lo.le)
            rw [hpu]
            set z := extBasisModel4D false (collarLinMap Λ_s (euc2ProdToEuc4 (u', w)))
            have hzW : z ∈ W_big := hCs_col_W u' w hu'_lo.le (by linarith only [hu'_hi, hrhi_lt1]) hw1
            have hb := v2Asm_extBasis_collar_bounds false hΛs0 hΛs1 (u := u') (w := w)
              (by linarith only [hrcs_lo, hu'_lo]) (by linarith only [hu'_hi, hrhi_lt1]) hw1
            have hvn_lt : ‖torusThickInvV z‖ < 1 + ρ₀ := by
              rw [hpu] at hsh; rcases hsh with ⟨w0, ⟨hw0W, hw0n⟩, hEq0⟩
              have : w0 = z := by have := congrArg inv_big hEq0; rwa [hleft _ hw0W, hleft _ hzW] at this
              rwa [← this]
            have hvn_ge : 1 + 2 * ε_min ≤ ‖torusThickInvV z‖ := by
              rw [hb.2.2.2.2.1]
              have h1 : 2 * ε_min / Λ_s ≤ 1 - ‖u'‖ := by dsimp only [r_hi] at hu'_hi; linarith
              have h2 : 2 * ε_min ≤ Λ_s * (1 - ‖u'‖) := (div_le_iff₀ hΛs0).mp h1 |>.trans_eq (mul_comm _ _)
              linarith
            have hα_le : |torusUnitAngle (torusThickInvTheta z)| ≤ R_tube / 16 := by
              rw [hb.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact hu'_ang.le.trans (min_le_left _ _)
            have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw1
            have hw1' : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw1
            have hβ_le : |torusUnitAngle (torusThickInvPhi z)| ≤ 3 / 16 := by
              have := hb.2.2.2.2.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte] at this
              rw [this, abs_mul, abs_of_pos (by norm_num)]; linarith
            have hγ_le : |Real.arctan ((torusThickInvV z) 1 / (torusThickInvV z) 0)| ≤ 3 / 16 := by
              rw [hb.2.2.2.2.2.2.2.1, abs_mul, abs_of_pos (by norm_num)]; linarith
            have hwall_disj : (1 / 22 : ℝ) ≤ |(torusThickInvV z) 1| ∨
                (88 / 1024 : ℝ) ≤ |torusUnitAngle (torusThickInvPhi z)| := by
              simpa using hb.2.2.2.2.2.2.2.2.1 (le_of_not_ge hw13)
            by_cases htap : 1 + 3 * ρ₀ / 4 ≤ ‖torusThickInvV z‖
            · -- Taper zone
              obtain ⟨w', hw'W, hEq', hvn', hv0', hv1', _, hβmono⟩ :=
                hΦb_taper z hzW (hb.2.2.2.2.2.1 hu'_d0) hα_le hβ_le hγ_le htap hvn_lt
              rw [hEq']; intro hΔ
              have hvn'_lt : ‖torusThickInvV w'‖ < 1 + ρ₀ := by linarith
              rcases hΔ_in_shell w' hw'W hvn'_lt hΔ with hbase | ⟨hlt34, _, _⟩ | hSelf | hOther
              · exact hΦb_not_base z hzW (by rw [hb.2.1]; simpa using hu'_d0) hα_le hvn_lt w' hw'W hEq' hbase
              · linarith
              · have hs := hsymSelf_bds w' hw'W hvn'_lt hSelf
                simp only [Bool.false_eq_true, ↓reduceIte] at hs
                rcases hwall_disj with h1 | h2
                · rw [← hv1'] at h1; linarith [hs.2.1]
                · linarith [hs.2.2.1]
              · have ho := hsymOther_bds w' hw'W hvn'_lt hOther
                linarith [ho.2.2.1 rfl]
            · -- Active zone
              obtain ⟨w', hw'W, hEq', hvn', hv0', _, hv1', hbig, hmid, _⟩ :=
                hΦb_act z hzW (hb.2.2.2.2.2.1 hu'_d0) hα_le hβ_le hγ_le hvn_ge (not_le.mp htap)
              rw [hEq']; intro hΔ
              have hvn'_lt : ‖torusThickInvV w'‖ < 1 + ρ₀ := by linarith
              rcases hΔ_in_shell w' hw'W hvn'_lt hΔ with hbase | ⟨_, hSinv, _⟩ | hSelf | hOther
              · exact hΦb_not_base z hzW (by rw [hb.2.1]; simpa using hu'_d0) hα_le hvn_lt w' hw'W hEq' hbase
              · by_cases hv1 : (1 / 24 : ℝ) ≤ |(torusThickInvV z) 1|
                · exact (hbig hv1).1 hSinv
                · have hβ88 : (88 / 1024 : ℝ) ≤ |torusUnitAngle (torusThickInvPhi z)| :=
                    hwall_disj.resolve_left (by linarith [not_le.mp hv1])
                  exact (hmid (not_le.mp hv1) (by linarith)).1 hSinv
              · have hs := hsymSelf_bds w' hw'W hvn'_lt hSelf
                simp only [Bool.false_eq_true, ↓reduceIte] at hs
                by_cases hv1 : (1 / 24 : ℝ) ≤ |(torusThickInvV z) 1|
                · linarith [(hbig hv1).2, hs.2.1]
                · have hβ88 : (88 / 1024 : ℝ) ≤ |torusUnitAngle (torusThickInvPhi z)| :=
                    hwall_disj.resolve_left (by linarith [not_le.mp hv1])
                  linarith [(hmid (not_le.mp hv1) (by linarith)).2.2, hs.2.2.1]
              · have ho := hsymOther_bds w' hw'W hvn'_lt hOther
                linarith [ho.2.2.1 rfl]
          · -- Outside `S_shell`: `Φ_b` fixes it identically
            rw [hΦb_keep_sh _ hsh]; intro hΔ
            have hu'lt1 : ‖u'‖ < 1 := mem_ball_zero_iff.mp (hUsupp_D2 hu'S)
            exact hwall_not_sym (hUsupp_arc hu'S) hu'lt1.le (le_of_not_ge hw13) hw1
              (hΔ_in_tube u' (hUsupp_arc hu'S) hu'lt1 w hw1 hsh hΔ)
        · -- Subcase 3: `7/8 ≤ ‖w‖ ≤ 1`, fixed identically by `Φ₁, Φ₂, Φ_b`!
          have hnot_St : C_self.disc.extMap (euc2ProdToEuc4 (u₀, w)) ∉ S_tube := by
            rintro ⟨z, ⟨hzW, hzu, hzw⟩, hEq⟩
            let p0 : StandardHandle := (⟨u₀, mem_closedBall_zero_iff.mpr (by linarith)⟩,
              ⟨w, mem_closedBall_zero_iff.mpr hw1⟩)
            have hEq' : C_self.disc.extMap z = C_self.disc.framing p0 := hEq.trans (C_self.disc.extMap_eq p0)
            have hpeq := hUarc_noself z hzW (hUsupp_arc hzu)
              (mem_ball_zero_iff.mp (hUsupp_D2 hzu)).le (by linarith) p0 hEq'
            have hweq : w = (euc4ToEuc2Prod z).2 := by
              have := congrArg (fun q => (euc4ToEuc2Prod q).2) hpeq
              simpa [p0, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
            linarith [not_lt.mp hw78, hweq ▸ hzw]
          have hnot_Sh : C_self.disc.extMap (euc2ProdToEuc4 (u₀, w)) ∉ S_shell := by
            let p0 : StandardHandle := (⟨u₀, mem_closedBall_zero_iff.mpr (by linarith only [hu₀_lt, hrcs_lt])⟩,
              ⟨w, mem_closedBall_zero_iff.mpr hw1⟩)
            show C_self.disc.extMap (handleToEuc4 p0) ∉ S_shell
            rw [C_self.disc.extMap_eq p0]
            exact Set.disjoint_left.mp hCs_in_av ⟨p0, hu₀_lt.le, rfl⟩
          rw [hΦ₁_keep _ hnot_St, hΦ₂_keep _ hnot_St, hΦb_keep_sh _ hnot_Sh]
          intro hΔ
          exact hwall_not_sym hu0_U1.1 (by linarith) (by linarith [not_lt.mp hw78]) hw1
            (hΔ_in_tube u₀ hu0_U1.1 (by linarith) w hw1 hnot_Sh hΔ)
  · -- Case `side = true` (`C_B`)
    obtain ⟨Φ_b, hΦb_out, _, hΦb_taper, hΦb_act⟩ :=
      pushOff_CB_band_diffeo hW_open hW_tdom hFW_open ((S.contMDiffOn_torusMap j).mono hW_dom)
        hinv_cd hleft hright hR0 hR1024 hρ0 hρ16 (ε_min := ε_min) (by dsimp [ε_min]; positivity)
        (by dsimp [ε_min]; linarith) hcov_ph
    let S_supp_b : Set M := S.torusMap j '' {w : Euc4 | w ∈ W_big ∧ (torusThickInvPhi w) 0 < 1 ∧
      |torusUnitAngle (torusThickInvPhi w)| < 1 / 128 ∧ ‖torusThickInvV w‖ < 1 + ρ₀}
    have hSb_sub : S_supp_b ⊆ S_shell := fun _ ⟨w, hw, hEq⟩ => ⟨w, ⟨hw.1, hw.2.2.2⟩, hEq⟩
    have hΦb_keep_sh : ∀ x, x ∉ S_shell → Φ_b x = x := fun x hx => hΦb_out x fun hs => hx (hSb_sub hs)
    have hΦb_maps_sh : ∀ x ∈ S_shell, Φ_b x ∈ S_shell := fun x hx => by
      by_contra hnot
      have hfix : Φ_b x = x := Φ_b.toHomeomorph.injective (hΦb_keep_sh (Φ_b x) hnot)
      exact hnot (hfix.symm ▸ hx)
    have hΦb_not_base : ∀ w ∈ W_big, (torusThickInvPhi w) 0 < 1 →
        |torusUnitAngle (torusThickInvPhi w)| ≤ 1 / 512 → ‖torusThickInvV w‖ < 1 + ρ₀ →
        ∀ w' ∈ W_big, Φ_b (S.torusMap j w) = S.torusMap j w' →
        S.torusMap j w' ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) := by
      intro w hwW hφ0 hβ hvn w' hw'W hEq
      have hmem_b : S.torusMap j w ∈ S_supp_b := ⟨w, ⟨hwW, hφ0, by linarith only [hβ], hvn⟩, rfl⟩
      have hmem_b' : S.torusMap j w' ∈ S_supp_b := by
        rw [← hEq]; by_contra hnot
        have hfix : Φ_b (S.torusMap j w) = S.torusMap j w := Φ_b.toHomeomorph.injective (hΦb_out _ hnot)
        exact hnot (hfix.symm ▸ hmem_b)
      rcases hmem_b' with ⟨w'', ⟨hw''W, hφ0'', hβ'', _⟩, hEq''⟩
      have hww : w'' = w' := by have := congrArg inv_big hEq''; rwa [hleft _ hw''W, hleft _ hw'W] at this
      subst hww
      have hφn : ‖torusThickInvPhi w''‖ = 1 := by
        have hpos : 0 < ‖(euc4ToEuc2Prod w'').2‖ := by linarith [(hW_tdom hw''W).2.2.1]
        unfold torusThickInvPhi; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      exact hbase_av w'' hw''W (Or.inr (by linarith [v2Asm_theta0_le_neg_half hφn hφ0'' (by linarith)]))
    let Φ_push : SmoothDiffeo4D M := (Φ₁.trans Φ₂).trans Φ_b
    refine ⟨Φ_push, U_supp, hUsupp_open, hUsupp_arc, hUsupp_D2, ?_, ?_, ?_⟩
    · intro x hx1 hx2; change Φ_b (Φ₂ (Φ₁ x)) = x
      rw [hΦ₁_keep x hx1, hΦ₂_keep x hx1, hΦb_keep_sh x hx2]
    · intro x hx; change Φ_b (Φ₂ (Φ₁ x)) ∈ S_tube ∨ Φ_b (Φ₂ (Φ₁ x)) ∈ S_shell
      have h12 : Φ₂ (Φ₁ x) ∈ S_tube ∨ Φ₂ (Φ₁ x) ∈ S_shell := by
        rcases hx with ht | hs
        · exact Or.inl (hΦ₂_maps _ (hΦ₁_maps _ ht))
        · by_cases ht : x ∈ S_tube
          · exact Or.inl (hΦ₂_maps _ (hΦ₁_maps _ ht))
          · rw [hΦ₁_keep x ht, hΦ₂_keep x ht]; exact Or.inr hs
      rcases h12 with ht | hs
      · by_cases hs' : Φ₂ (Φ₁ x) ∈ S_shell
        · exact Or.inr (hΦb_maps_sh _ hs')
        · rw [hΦb_keep_sh _ hs']; exact Or.inl ht
      · exact Or.inr (hΦb_maps_sh _ hs)
    · intro w hw1; change Φ_b (Φ₂ (Φ₁ (C_self.disc.extMap (euc2ProdToEuc4 (u₀, w))))) ∉ Δ_set
      have hu0_U1 : u₀ ∈ U₁ := by rw [← hγ₁_0]; exact hγ₁_U₁ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      by_cases hw13 : ‖w‖ ≤ 13 / 16
      · -- Subcase 1: slid flat cap (`‖w‖ ≤ 13/16`)
        rw [← hγ₁_0, hΦ₁_slide w hw13, hγ₁_1, ← hγ₂_0, hΦ₂_slide w hw13, hγ₂_1]
        let u_e : Euc2 := r_end • torusAntiE0
        have hue_norm : ‖u_e‖ = r_end := by
          dsimp only [u_e]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), v2Asm_norm_torusAntiE0, mul_one]
        have hue_dir : ‖u_e‖⁻¹ • u_e = torusAntiE0 := by
          rw [hue_norm]; dsimp only [u_e]; rw [smul_smul, inv_mul_cancel₀ (by linarith : r_end ≠ 0), one_smul]
        let pe : StandardHandle := (⟨u_e, mem_closedBall_zero_iff.mpr (by linarith)⟩,
          ⟨w, mem_closedBall_zero_iff.mpr hw1⟩)
        have hpe : C_self.disc.extMap (euc2ProdToEuc4 (u_e, w)) =
            S.torusMap j (extBasisModel4D true (collarLinMap Λ_s (euc2ProdToEuc4 (u_e, w)))) :=
          (C_self.disc.extMap_eq pe).trans (hCs_col pe (by rw [show (pe.1 : Euc2) = u_e from rfl, hue_norm]; linarith only [hrc_gt, hrend_gt]))
        rw [hpe]
        set z := extBasisModel4D true (collarLinMap Λ_s (euc2ProdToEuc4 (u_e, w)))
        have hzW : z ∈ W_big := hCs_col_W u_e w (by rw [hue_norm]; linarith only [hrc_gt, hrend_gt])
          (by rw [hue_norm]; linarith only [hrend_lt, hrhi_lt1]) hw1
        have hb := v2Asm_extBasis_collar_bounds true hΛs0 hΛs1
          (by rw [hue_norm]; linarith only [hrcs_lo, hrc_gt, hrend_gt])
          (by rw [hue_norm]; linarith only [hrend_lt, hrhi_lt1]) hw1
        have hdir0 : (‖u_e‖⁻¹ • u_e) 0 < 1 := by rw [hue_dir]; simp [torusAntiE0]
        have hrv : ‖torusThickInvV z‖ = 1 + ρ₀ / 4 := by
          rw [hb.2.2.2.2.1, hue_norm]; dsimp only [r_end]; field_simp [hΛs0.ne']; ring
        have hβ0 : torusUnitAngle (torusThickInvPhi z) = 0 := by
          rw [hb.2.2.1]; simp only [↓reduceIte, hue_dir, v2Asm_torusUnitAngle_antiE0]
        have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw1
        have hw1' : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw1
        obtain ⟨w', hw'W, hEq', hvn', hv0', _, hv1', hbig, _, hcap⟩ :=
          hΦb_act z hzW (hb.2.2.2.2.2.1 hdir0) (by rw [hβ0, abs_zero]; norm_num)
            (by have := hb.2.2.2.2.2.2.1; simp only [↓reduceIte] at this; rw [this, abs_mul, abs_of_pos (by norm_num)]; linarith)
            (by rw [hb.2.2.2.2.2.2.2.1, abs_mul, abs_of_pos (by norm_num)]; linarith)
            (by rw [hrv]; dsimp [ε_min]; linarith) (by rw [hrv]; linarith)
        rw [hEq']; intro hΔ
        have hvn'_lt : ‖torusThickInvV w'‖ < 1 + ρ₀ := by linarith
        rcases hΔ_in_shell w' hw'W hvn'_lt hΔ with hbase | ⟨_, hSinv, _⟩ | hSelf | hOther
        · exact hΦb_not_base z hzW (by rw [hb.2.2.1]; simpa using hdir0) (by rw [hβ0, abs_zero]; norm_num)
            (by rw [hrv]; linarith) w' hw'W hEq' hbase
        · by_cases hv1 : (1 / 24 : ℝ) ≤ |(torusThickInvV z) 1|
          · exact (hbig hv1).1 hSinv
          · exact (hcap (not_le.mp hv1) (by rw [hrv]; linarith)).1 hSinv
        · have hs := hsymSelf_bds w' hw'W hvn'_lt hSelf
          by_cases hv1 : (1 / 24 : ℝ) ≤ |(torusThickInvV z) 1|
          · linarith [(hbig hv1).2, hs.2.1]
          · linarith [(hcap (not_le.mp hv1) (by rw [hrv]; linarith)).2, hs.1]
        · have ho := hsymOther_bds w' hw'W hvn'_lt hOther
          linarith [ho.2.2.2 rfl]
      · by_cases hw78 : ‖w‖ < 7 / 8
        · -- Subcase 2: stretched outer wall (`13/16 < ‖w‖ < 7/8`)
          obtain ⟨u', hu'S, hEq12⟩ := hslide_wall w hw78
          rw [hEq12]
          by_cases hsh : C_self.disc.extMap (euc2ProdToEuc4 (u', w)) ∈ S_shell
          · have hu'2 : u' ∈ U₂ := hshell_forces_U2 hu'S hw1 hsh
            have hu'_lo : r_col_s < ‖u'‖ := hu'2.2.1
            have hu'_hi : ‖u'‖ < r_hi := hu'2.2.2.1
            have hu'_d0 : (‖u'‖⁻¹ • u') 0 < 1 := hu'2.2.2.2.1
            have hu'_ang : |torusUnitAngle (‖u'‖⁻¹ • u')| < ang_lim := hu'2.2.2.2.2
            let pu : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr (by linarith)⟩,
              ⟨w, mem_closedBall_zero_iff.mpr hw1⟩)
            have hpu : C_self.disc.extMap (euc2ProdToEuc4 (u', w)) =
                S.torusMap j (extBasisModel4D true (collarLinMap Λ_s (euc2ProdToEuc4 (u', w)))) :=
              (C_self.disc.extMap_eq pu).trans (hCs_col pu hu'_lo.le)
            rw [hpu]
            set z := extBasisModel4D true (collarLinMap Λ_s (euc2ProdToEuc4 (u', w)))
            have hzW : z ∈ W_big := hCs_col_W u' w hu'_lo.le (by linarith only [hu'_hi, hrhi_lt1]) hw1
            have hb := v2Asm_extBasis_collar_bounds true hΛs0 hΛs1 (u := u') (w := w)
              (by linarith only [hrcs_lo, hu'_lo]) (by linarith only [hu'_hi, hrhi_lt1]) hw1
            have hvn_lt : ‖torusThickInvV z‖ < 1 + ρ₀ := by
              rw [hpu] at hsh; rcases hsh with ⟨w0, ⟨hw0W, hw0n⟩, hEq0⟩
              have : w0 = z := by have := congrArg inv_big hEq0; rwa [hleft _ hw0W, hleft _ hzW] at this
              rwa [← this]
            have hvn_ge : 1 + 2 * ε_min ≤ ‖torusThickInvV z‖ := by
              rw [hb.2.2.2.2.1]
              have h1 : 2 * ε_min / Λ_s ≤ 1 - ‖u'‖ := by dsimp only [r_hi] at hu'_hi; linarith
              have h2 : 2 * ε_min ≤ Λ_s * (1 - ‖u'‖) := (div_le_iff₀ hΛs0).mp h1 |>.trans_eq (mul_comm _ _)
              linarith
            have hβ_le : |torusUnitAngle (torusThickInvPhi z)| ≤ 1 / 512 := by
              rw [hb.2.2.1]; simp only [↓reduceIte]
              exact hu'_ang.le.trans (min_le_right _ _)
            have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw1
            have hw1' : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw1
            have hα_le : |torusUnitAngle (torusThickInvTheta z)| ≤ 3 / 16 := by
              have := hb.2.2.2.2.2.2.1; simp only [↓reduceIte] at this
              rw [this, abs_mul, abs_of_pos (by norm_num)]; linarith
            have hγ_le : |Real.arctan ((torusThickInvV z) 1 / (torusThickInvV z) 0)| ≤ 3 / 16 := by
              rw [hb.2.2.2.2.2.2.2.1, abs_mul, abs_of_pos (by norm_num)]; linarith
            have hwall_disj : (1 / 22 : ℝ) ≤ |(torusThickInvV z) 1| ∨
                (88 / 1024 : ℝ) ≤ |torusUnitAngle (torusThickInvTheta z)| := by
              simpa using hb.2.2.2.2.2.2.2.2.1 (le_of_not_ge hw13)
            by_cases htap : 1 + 3 * ρ₀ / 4 ≤ ‖torusThickInvV z‖
            · -- Taper zone
              obtain ⟨w', hw'W, hEq', hvn', hv0', hv1', _, hαmono⟩ :=
                hΦb_taper z hzW (hb.2.2.2.2.2.1 hu'_d0) hβ_le hα_le hγ_le htap hvn_lt
              rw [hEq']; intro hΔ
              have hvn'_lt : ‖torusThickInvV w'‖ < 1 + ρ₀ := by linarith
              rcases hΔ_in_shell w' hw'W hvn'_lt hΔ with hbase | ⟨hlt34, _, _⟩ | hSelf | hOther
              · exact hΦb_not_base z hzW (by rw [hb.2.2.1]; simpa using hu'_d0) hβ_le hvn_lt w' hw'W hEq' hbase
              · linarith
              · have hs := hsymSelf_bds w' hw'W hvn'_lt hSelf
                simp only [↓reduceIte] at hs
                rcases hwall_disj with h1 | h2
                · rw [← hv1'] at h1; linarith [hs.2.1]
                · linarith [hs.2.2.1]
              · have ho := hsymOther_bds w' hw'W hvn'_lt hOther
                linarith [ho.2.2.2 rfl]
            · -- Active zone
              obtain ⟨w', hw'W, hEq', hvn', hv0', _, hv1', hbig, hmid, _⟩ :=
                hΦb_act z hzW (hb.2.2.2.2.2.1 hu'_d0) hβ_le hα_le hγ_le hvn_ge (not_le.mp htap)
              rw [hEq']; intro hΔ
              have hvn'_lt : ‖torusThickInvV w'‖ < 1 + ρ₀ := by linarith
              rcases hΔ_in_shell w' hw'W hvn'_lt hΔ with hbase | ⟨_, hSinv, hBwall⟩ | hSelf | hOther
              · exact hΦb_not_base z hzW (by rw [hb.2.2.1]; simpa using hu'_d0) hβ_le hvn_lt w' hw'W hEq' hbase
              · by_cases hv1 : (1 / 24 : ℝ) ≤ |(torusThickInvV z) 1|
                · exact (hbig hv1).1 hSinv
                · have hα88 : (88 / 1024 : ℝ) ≤ |torusUnitAngle (torusThickInvTheta z)| :=
                    hwall_disj.resolve_left (by linarith [not_le.mp hv1])
                  exact (hmid (not_le.mp hv1) (by linarith)).1 hBwall
              · have hs := hsymSelf_bds w' hw'W hvn'_lt hSelf
                simp only [↓reduceIte] at hs
                by_cases hv1 : (1 / 24 : ℝ) ≤ |(torusThickInvV z) 1|
                · linarith [(hbig hv1).2, hs.2.1]
                · have hα88 : (88 / 1024 : ℝ) ≤ |torusUnitAngle (torusThickInvTheta z)| :=
                    hwall_disj.resolve_left (by linarith [not_le.mp hv1])
                  linarith [(hmid (not_le.mp hv1) (by linarith)).2.2, hs.2.2.1]
              · have ho := hsymOther_bds w' hw'W hvn'_lt hOther
                linarith [ho.2.2.2 rfl]
          · -- Outside `S_shell`: `Φ_b` fixes it identically
            rw [hΦb_keep_sh _ hsh]; intro hΔ
            have hu'lt1 : ‖u'‖ < 1 := mem_ball_zero_iff.mp (hUsupp_D2 hu'S)
            exact hwall_not_sym (hUsupp_arc hu'S) hu'lt1.le (le_of_not_ge hw13) hw1
              (hΔ_in_tube u' (hUsupp_arc hu'S) hu'lt1 w hw1 hsh hΔ)
        · -- Subcase 3: `7/8 ≤ ‖w‖ ≤ 1`
          have hnot_St : C_self.disc.extMap (euc2ProdToEuc4 (u₀, w)) ∉ S_tube := by
            rintro ⟨z, ⟨hzW, hzu, hzw⟩, hEq⟩
            let p0 : StandardHandle := (⟨u₀, mem_closedBall_zero_iff.mpr (by linarith)⟩,
              ⟨w, mem_closedBall_zero_iff.mpr hw1⟩)
            have hEq' : C_self.disc.extMap z = C_self.disc.framing p0 := hEq.trans (C_self.disc.extMap_eq p0)
            have hpeq := hUarc_noself z hzW (hUsupp_arc hzu)
              (mem_ball_zero_iff.mp (hUsupp_D2 hzu)).le (by linarith) p0 hEq'
            have hweq : w = (euc4ToEuc2Prod z).2 := by
              have := congrArg (fun q => (euc4ToEuc2Prod q).2) hpeq
              simpa [p0, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
            linarith [not_lt.mp hw78, hweq ▸ hzw]
          have hnot_Sh : C_self.disc.extMap (euc2ProdToEuc4 (u₀, w)) ∉ S_shell := by
            let p0 : StandardHandle := (⟨u₀, mem_closedBall_zero_iff.mpr (by linarith only [hu₀_lt, hrcs_lt])⟩,
              ⟨w, mem_closedBall_zero_iff.mpr hw1⟩)
            show C_self.disc.extMap (handleToEuc4 p0) ∉ S_shell
            rw [C_self.disc.extMap_eq p0]
            exact Set.disjoint_left.mp hCs_in_av ⟨p0, hu₀_lt.le, rfl⟩
          rw [hΦ₁_keep _ hnot_St, hΦ₂_keep _ hnot_St, hΦb_keep_sh _ hnot_Sh]
          intro hΔ
          exact hwall_not_sym hu0_U1.1 (by linarith) (by linarith [not_lt.mp hw78]) hw1
            (hΔ_in_tube u₀ hu0_U1.1 (by linarith) w hw1 hnot_Sh hΔ)

end FlatFiberPushOff

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.v2Asm_flatFiber_pushOff_diffeo
