import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A2_PhaseBCTaylor4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 02A3: Full Euclidean Seam-Crossing Bridge Model
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A3_SeamBridgeModel4D`)

Combines Phase A (width shrink, `GL⁺(2, ℝ)` rotation, center slide, star-shaped contraction) with
Phase-BC (`ChildBAnn_02A2_PhaseBCTaylor4D`) into a `C^∞`, `fderiv`-bijective, injective 4D annulus
model `Φ_seam` on `cdx25B_annulus` bridging `(a_exit + δ_out • tgReflY2D flipW w, R_out • u)` at
`‖u‖ = 1` to `T (q_ex + δ_tor • L_end w, r_end • u)` at `‖u‖ = 3/2`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SeamBridgeModel

/-- Linear radial inversion `u ↦ ((R_out - 2 (R_out - r_end) (‖u‖ - 1)) / ‖u‖) • u` on `Euc 2`. -/
lemma childBAnn_radialReverse2D_regular {r_end R_out : ℝ} (hrend : 0 < r_end) (hlt : r_end < R_out) :
    let r_of : ℝ → ℝ := fun s => R_out - 2 * (R_out - r_end) * (s - 1)
    let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
    let U : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
    IsOpen U ∧
    {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U ∧
    ContDiffOn ℝ ∞ ρ U ∧
    (∀ u ∈ U, Function.Bijective (fderiv ℝ ρ u)) ∧
    Set.InjOn ρ {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ∧
    (∀ u : Euc 2, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 / 2 → ‖ρ u‖ = r_of ‖u‖) := by
  intro r_of ρ U
  have hslope : 0 < 2 * (R_out - r_end) := by linarith
  have hr_cont : Continuous (fun u : Euc 2 => r_of ‖u‖) :=
    continuous_const.sub (continuous_const.mul (continuous_norm.sub continuous_const))
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const hr_cont)
  have hU_sub : {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U := fun u hu => ⟨by linarith [hu.1], by dsimp only [r_of]; nlinarith only [hu.1, hu.2, hrend, hlt]⟩
  have hρ_cd : ContDiffOn ℝ ∞ ρ U := fun u hu => by
    have hu0 : u ≠ 0 := by intro h0; have h1 := hu.1; rw [h0, norm_zero] at h1; linarith
    have hnorm_cd := (childBAnn_norm_euc2_fderiv_bound hu0).1
    exact (((contDiffAt_const.sub (contDiffAt_const.mul (hnorm_cd.sub contDiffAt_const))).div
      hnorm_cd (norm_pos_iff.mpr hu0).ne').smul contDiffAt_id).contDiffWithinAt
  have hρ_bij : ∀ u ∈ U, Function.Bijective (fderiv ℝ ρ u) := fun u hu => by
    suffices hinj : Function.Injective (fderiv ℝ ρ u) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hu_pos : 0 < ‖u‖ := by linarith [hu.1]
    have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
    have hnd : HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
      have hsq_d : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
        rw [show (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => inner ℝ x x from funext fun x => (real_inner_self_eq_norm_sq x).symm]
        exact ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv (by ext h; simp [real_inner_comm, two_smul])
      rw [show (fun x : Euc 2 => ‖x‖) = fun x => Real.sqrt (‖x‖ ^ 2) from funext fun x => (Real.sqrt_sq (norm_nonneg x)).symm]
      refine ((Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt u hsq_d).congr_fderiv ?_
      rw [Real.sqrt_sq hu_pos.le, smul_smul]; congr 1; field_simp [hu_pos.ne']
    have hcoeff_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖ / ‖x‖)
        (((-(2 * (R_out - r_end)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u) u := by
      have hr_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖) ((-(2 * (R_out - r_end)) * ‖u‖⁻¹) • innerSL ℝ u) u := by
        have h1 := (hasFDerivAt_const R_out u).sub ((hnd.sub_const 1).const_mul (2 * (R_out - r_end)))
        refine h1.congr_fderiv ?_; ext h; simp [smul_apply]; ring
      have hinv_d := (hasDerivAt_inv hu_pos.ne').comp_hasFDerivAt u hnd
      rw [show (fun x : Euc 2 => r_of ‖x‖ / ‖x‖) = fun x => r_of ‖x‖ * ‖x‖⁻¹ from funext fun x => div_eq_mul_inv _ _]
      refine (hr_d.mul hinv_d).congr_fderiv ?_
      ext h; simp only [add_apply, smul_apply, neg_smul, neg_apply, smul_eq_mul, innerSL_apply_apply, Function.comp_apply]
      field_simp [hu_pos.ne']; ring
    have hρ_d : HasFDerivAt ρ ((r_of ‖u‖ / ‖u‖) • ContinuousLinearMap.id ℝ (Euc 2) +
        ((((-(2 * (R_out - r_end)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u).smulRight u)) u :=
      (hcoeff_d.smul (hasFDerivAt_id u)).congr_fderiv (by ext h; simp)
    rw [injective_iff_map_eq_zero]; intro h hh
    rw [hρ_d.fderiv] at hh
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul] at hh
    have hinn : inner ℝ u ((r_of ‖u‖ / ‖u‖) • h +
        ((-(2 * (R_out - r_end)) * ‖u‖ - r_of ‖u‖) / ‖u‖ ^ 2 * ‖u‖⁻¹ * inner ℝ u h) • u) = 0 := by
      rw [hh, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
    have hsimpl : (r_of ‖u‖ / ‖u‖) * inner ℝ u h +
        ((-(2 * (R_out - r_end)) * ‖u‖ - r_of ‖u‖) / ‖u‖ ^ 2 * ‖u‖⁻¹ * inner ℝ u h) * ‖u‖ ^ 2 =
        (-(2 * (R_out - r_end))) * inner ℝ u h := by
      field_simp [hu_pos.ne']; ring
    rw [hsimpl] at hinn
    have huh0 : inner ℝ u h = 0 := by
      rcases mul_eq_zero.mp hinn with h0 | h0
      · linarith
      · exact h0
    rw [huh0, mul_zero, zero_smul, add_zero] at hh
    have hcoeff_ne : r_of ‖u‖ / ‖u‖ ≠ 0 := (div_pos hu.2 hu_pos).ne'
    exact (smul_eq_zero.mp hh).resolve_left hcoeff_ne
  have hnorm_eq : ∀ u : Euc 2, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 / 2 → ‖ρ u‖ = r_of ‖u‖ := fun u hu1 hu2 => by
    have hu_pos : 0 < ‖u‖ := by linarith
    have hr_pos : 0 < r_of ‖u‖ := (hU_sub ⟨hu1, hu2⟩).2
    dsimp only [ρ]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
  have hρ_inj : Set.InjOn ρ {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} := fun u₁ hu₁ u₂ hu₂ hEq => by
    have h1 : r_of ‖u₁‖ = r_of ‖u₂‖ := by rw [← hnorm_eq u₁ hu₁.1 hu₁.2, ← hnorm_eq u₂ hu₂.1 hu₂.2, hEq]
    have hnu : ‖u₁‖ = ‖u₂‖ := by dsimp only [r_of] at h1; nlinarith only [h1, hslope]
    dsimp only [ρ] at hEq; rw [hnu] at hEq
    exact smul_right_injective (Euc 2) (div_pos (hU_sub hu₂).2 (by linarith [hu₂.1])).ne' hEq
  exact ⟨hU_open, hU_sub, hρ_cd, hρ_bij, hρ_inj, hnorm_eq⟩

/-- Block-triangular 4D map `(w, v) ↦ (c(v) + B(v) w, v)` is `fderiv`-bijective wherever `B(v)` is bijective. -/
lemma childBAnn_affineFiber4D_bij {c : Euc 2 → Euc 2} {B : Euc 2 → (Euc 2 →L[ℝ] Euc 2)}
    {w v : Euc 2} (hc : DifferentiableAt ℝ c v) (hB : DifferentiableAt ℝ B v)
    (hB_bij : Function.Bijective (B v)) :
    Function.Bijective (fderiv ℝ (fun z : Euc4 => euc2ProdToEuc4 (c (euc4SndCLM z) + B (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z))
      (euc2ProdToEuc4 (w, v))) := by
  let F : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (c (euc4SndCLM z) + B (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z)
  suffices hinj : Function.Injective (fderiv ℝ F (euc2ProdToEuc4 (w, v))) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hc' : DifferentiableAt ℝ c (euc4SndCLM (euc2ProdToEuc4 (w, v))) := by rwa [childBAnn_euc4Snd_mk]
  have hB' : DifferentiableAt ℝ B (euc4SndCLM (euc2ProdToEuc4 (w, v))) := by rwa [childBAnn_euc4Snd_mk]
  have hFc_d : DifferentiableAt ℝ (fun z : Euc4 => c (euc4SndCLM z)) (euc2ProdToEuc4 (w, v)) :=
    hc'.comp _ euc4SndCLM.differentiableAt
  have hFB_d : DifferentiableAt ℝ (fun z : Euc4 => B (euc4SndCLM z) (euc4FstCLM z)) (euc2ProdToEuc4 (w, v)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc 2) (F := Euc 2)).differentiableAt _).comp _
      ((hB'.comp _ euc4SndCLM.differentiableAt).prodMk euc4FstCLM.differentiableAt)
  have hF_d : DifferentiableAt ℝ F (euc2ProdToEuc4 (w, v)) :=
    euc2ProdToEuc4CLM.differentiableAt.comp _ ((hFc_d.add hFB_d).prodMk euc4SndCLM.differentiableAt)
  have hSnd_d : HasFDerivAt (fun z => euc4SndCLM (F z)) euc4SndCLM (euc2ProdToEuc4 (w, v)) := by
    rw [show (fun z => euc4SndCLM (F z)) = euc4SndCLM from funext fun z => childBAnn_euc4Snd_mk _ _]; exact euc4SndCLM.hasFDerivAt
  have hInl_d : HasFDerivAt (fun x : Euc 2 => euc4FstCLM (F (euc2ProdToEuc4 (x, v)))) (B v) w := by
    rw [show (fun x : Euc 2 => euc4FstCLM (F (euc2ProdToEuc4 (x, v)))) = fun x => c v + B v x from
      funext fun x => by dsimp only [F]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, childBAnn_euc4Fst_mk]]
    exact (B v).hasFDerivAt.const_add (c v)
  rw [injective_iff_map_eq_zero]; intro h hh
  have hsnd0 : euc4SndCLM h = 0 := by
    have := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h) ((euc4SndCLM.hasFDerivAt.comp _ hF_d.hasFDerivAt).unique hSnd_d)
    simp only [ContinuousLinearMap.comp_apply, hh, map_zero] at this; exact this.symm
  have hh_inl : h = childBAnnInl4 (euc4FstCLM h) := by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = _; rw [hsnd0]; rfl
  have hfst0 : B v (euc4FstCLM h) = 0 := by
    have hF_inl := hF_d.hasFDerivAt.comp w (by simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v w)
    have := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L (euc4FstCLM h)) ((euc4FstCLM.hasFDerivAt.comp w hF_inl).unique hInl_d)
    simp only [ContinuousLinearMap.comp_apply] at this; rw [← hh_inl, hh, map_zero] at this; exact this.symm
  rw [hh_inl, (injective_iff_map_eq_zero _).mp hB_bij.1 _ hfst0, map_zero]

set_option maxHeartbeats 600000 in
/-- **Full Euclidean 4D Seam-Crossing Bridge Model (`childBAnn_seamBridge_model4D`)**:
Constructs a single `C^∞`, `fderiv`-bijective, globally injective 4D annulus map `Φ` on
`cdx25B_annulus` bridging `(a_exit + δ_out • tgReflY2D flipW w, R_out • u)` at `‖u‖ = 1`
to exact `T (q_ex + δ_tor • L_end w, r_end • u)` at `‖u‖ = 3/2`. -/
theorem childBAnn_seamBridge_model4D
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 q_ex a_exit : Euc 2} {δ_0 ε_0 c_A M_T M_st r_end r_mid_1 r_mid R_out δ_out δ_tor : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hcA : 0 < c_A) (hMT1 : 1 ≤ M_T)
    (hMst1 : 1 ≤ M_st) (hMst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st)
    (hqex : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2))
    (hδout0 : 0 < δ_out) (hδtor0 : 0 < δ_tor) (hδtor_le : δ_tor ≤ δ_0 / 4)
    (hrend : 1 < r_end) (hrm1 : r_end < r_mid_1) (hrm : r_mid_1 < r_mid)
    (hRout : r_mid < R_out) (hRout_le : R_out ≤ 1 + ε_0)
    (hBox_est : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)) ∧
      ‖fderiv ℝ T q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T)
    (hDeriv_bd : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) -
        ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v‖ ≤
        2 * M_T * (‖q_ex - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2))
    (hSmall_B1 : M_T * (‖q_ex - p_0‖ + (r_mid - 1)) ≤ min (1 / 8) (c_A / (32 * M_T)))
    (hSmall_B2 : (2 * M_st / (r_mid - r_mid_1)) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8)
    (hSmall_δ1 : M_T * δ_tor ≤ min (c_A / 4) (min (1 / 16) ((r_mid - r_mid_1) / 4)))
    (hSmall_δ2 : (2 * M_st / (r_mid_1 - r_end)) * (M_T * δ_tor) ≤ 1 / 8)
    (hSmall_δ3 : (3 + 2 * M_st / (r_mid_1 - r_end) * δ_tor) * (M_T * δ_tor) ≤ c_A / (32 * M_T))
    (flipW : Bool) (L_end : Euc 2 →L[ℝ] Euc 2)
    (hLend_bij : Function.Bijective L_end) (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖)
    (hDet_pos : 0 < LinearMap.det ((euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, 0))).comp childBAnnInl4)).comp
      (L_end.comp (tgReflY2D flipW))).toLinearMap) :
    ∃ (U_4 : Set Euc4) (Φ : Euc4 → Euc4),
      IsOpen U_4 ∧ cdx25B_annulus ⊆ U_4 ∧
      ContDiffOn ℝ ∞ Φ U_4 ∧
      (∀ z ∈ U_4, Function.Bijective (fderiv ℝ Φ z)) ∧
      Set.InjOn Φ cdx25B_annulus ∧
      (∀ q : attachingRegion,
        Φ (handleToEuc4 q.1) =
          euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        let r_z := R_out - 2 * (R_out - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)
        let v_z := (r_z / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1
        let p := euc4ToEuc2Prod (Φ z)
        ‖p.2‖ ≤ R_out ∧
        (r_mid + (R_out - r_mid) / 3 ≤ r_z →
          p.1 ∈ Metric.closedBall a_exit δ_out ∧ p.2 = v_z) ∧
        (r_mid ≤ r_z → r_z ≤ r_mid + (R_out - r_mid) / 3 →
          (∃ c ∈ segment ℝ a_exit (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))),
            ‖p.1 - c‖ ≤ M_T * δ_tor) ∧ p.2 = v_z) ∧
        (r_z ≤ r_mid →
          ‖p.1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * M_T * δ_tor ∧
          ‖p.2 - v_z‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor) ∧
        (r_z ≤ r_end + (r_mid_1 - r_end) / 4 →
          Φ z = T (euc2ProdToEuc4 (q_ex + δ_tor • L_end (euc4ToEuc2Prod z).2, v_z)))) := by
  have hrm_le : r_mid ≤ 1 + ε_0 := by linarith
  let Δ_B := r_mid - r_mid_1; let Δ_C := r_mid_1 - r_end; let Δ_A := (R_out - r_mid) / 3
  have hΔB : 0 < Δ_B := sub_pos.mpr hrm; have hΔC : 0 < Δ_C := sub_pos.mpr hrm1
  have hΔA : 0 < Δ_A := by dsimp only [Δ_A]; linarith
  let r_a1 := r_mid + Δ_A; let r_a2 := r_mid + 2 * Δ_A
  let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
    euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
  have hBC : ∃ (Ψ_BC_fn : Euc4 → Euc4) (U_BC : Set Euc4),
      IsOpen U_BC ∧ childBAnnProdBox 0 δ_tor r_mid ⊆ U_BC ∧ ContDiffOn ℝ ∞ Ψ_BC_fn U_BC ∧
      (∀ z ∈ U_BC, Function.Bijective (fderiv ℝ Ψ_BC_fn z)) ∧ Set.InjOn Ψ_BC_fn (childBAnnProdBox 0 δ_tor r_mid) ∧
      (∀ ξ v : Euc 2, r_mid - Δ_B / 4 ≤ ‖v‖ → Ψ_BC_fn (euc2ProdToEuc4 (ξ, v)) = euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ, v)) ∧
      (∀ ξ v : Euc 2, ‖v‖ ≤ r_end + Δ_C / 4 → Ψ_BC_fn (euc2ProdToEuc4 (ξ, v)) = T (euc2ProdToEuc4 (q_ex + ξ, v))) ∧
      (∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
        ‖euc4FstCLM (Ψ_BC_fn (euc2ProdToEuc4 (ξ, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))‖ ≤ 2 * M_T * δ_tor ∧
        ‖euc4SndCLM (Ψ_BC_fn (euc2ProdToEuc4 (ξ, v))) - v‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor ∧
        (‖v‖ < r_mid → ‖euc4SndCLM (Ψ_BC_fn (euc2ProdToEuc4 (ξ, v)))‖ < r_mid)) :=
    ⟨_, childBAnn_seamTransition_phaseBC_regular T hWt_open hT_cd hBox_sub hδ0 hε0 hcA hMT1
      hMst1 hMst hqex hδtor0 hδtor_le hrend hrm1 hrm hrm_le
      (fun q hq => ⟨(hBox_est q hq).1, (hBox_est q hq).2.2.1, (hBox_est q hq).2.2.2⟩)
      hDeriv_bd hSmall_B1 hSmall_B2 hSmall_δ1 hSmall_δ2 hSmall_δ3⟩
  obtain ⟨Ψ_BC_fn, U_BC, hUBC_open, hBox_UBC, hΨBC_cd, hΨBC_bij, hΨBC_inj, hΨBC_hi, hΨBC_lo, hΨBC_err⟩ := hBC
  let M_gl : Euc 2 →L[ℝ] Euc 2 := (A_T 0).comp (L_end.comp (tgReflY2D flipW))
  obtain ⟨γ_GL, C_GL, hCGL1, hγ_cd, hγ_0, hγ_1, hγ_bij, hγ_bd⟩ := childBAnn_exists_gl2_pos_path M_gl hDet_pos
  let δ_gl : ℝ := min (δ_out / (2 * C_GL)) δ_tor
  have hδgl0 : 0 < δ_gl := lt_min (by positivity) hδtor0
  have hδgl_out : δ_gl ≤ δ_out := (min_le_left _ _).trans (div_le_self hδout0.le (by linarith))
  have hδgl_CGL : δ_gl * C_GL ≤ δ_out := by
    have h2 := mul_le_mul_of_nonneg_right (min_le_left (δ_out / (2 * C_GL)) δ_tor) (by linarith : (0 : ℝ) ≤ C_GL)
    rw [show δ_out / (2 * C_GL) * C_GL = δ_out / 2 by field_simp [show C_GL ≠ 0 by linarith]] at h2; linarith
  have hδgl_tor : δ_gl ≤ δ_tor := min_le_right _ _
  let s_1 : Euc 2 → ℝ := fun v => Real.smoothTransition ((‖v‖ - (r_a2 + Δ_A / 8)) / (3 * Δ_A / 4))
  let s_2 : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_a1 + Δ_A / 4)) / (Δ_A / 2))
  let s_3 : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_mid + Δ_A / 4)) / (Δ_A / 2))
  have hs1_aux := childBAnn_radialCutoff_props (r_a := r_a2 + Δ_A / 8) (r_b := R_out - Δ_A / 8) (M_st := M_st)
    (by dsimp only [r_a2]; linarith) (by dsimp only [r_a2, Δ_A]; linarith) hMst (by linarith)
  rw [show (R_out - Δ_A / 8) - (r_a2 + Δ_A / 8) = 3 * Δ_A / 4 by dsimp only [r_a2, Δ_A]; ring] at hs1_aux
  have hs1_cd : ContDiff ℝ ∞ s_1 := by
    rw [show s_1 = fun v => 1 - (1 - Real.smoothTransition ((‖v‖ - (r_a2 + Δ_A / 8)) / (3 * Δ_A / 4))) by funext v; dsimp only [s_1]; ring]
    exact contDiff_const.sub hs1_aux.1
  have hs1_01 : ∀ v, 0 ≤ s_1 v ∧ s_1 v ≤ 1 := fun v => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hs1_0 : ∀ v, ‖v‖ ≤ r_a2 + Δ_A / 8 → s_1 v = 0 := fun v hv => by have := hs1_aux.2.2.1 v hv; dsimp only [s_1]; linarith
  have hs1_1 : ∀ v, R_out - Δ_A / 8 ≤ ‖v‖ → s_1 v = 1 := fun v hv => by have := hs1_aux.2.2.2.1 v hv; dsimp only [s_1]; linarith
  have hs2 := childBAnn_radialCutoff_props (r_a := r_a1 + Δ_A / 4) (r_b := r_a2 - Δ_A / 4) (M_st := M_st)
    (by dsimp only [r_a1]; linarith) (by dsimp only [r_a1, r_a2]; linarith) hMst (by linarith)
  rw [show (r_a2 - Δ_A / 4) - (r_a1 + Δ_A / 4) = Δ_A / 2 by dsimp only [r_a1, r_a2]; ring] at hs2
  change ContDiff ℝ ∞ s_2 ∧ (∀ v, 0 ≤ s_2 v ∧ s_2 v ≤ 1) ∧ (∀ v, ‖v‖ ≤ r_a1 + Δ_A / 4 → s_2 v = 1) ∧
    (∀ v, r_a2 - Δ_A / 4 ≤ ‖v‖ → s_2 v = 0) ∧ (∀ v, ‖fderiv ℝ s_2 v‖ ≤ M_st / (Δ_A / 2)) at hs2
  have hs3 := childBAnn_radialCutoff_props (r_a := r_mid + Δ_A / 4) (r_b := r_a1 - Δ_A / 4) (M_st := M_st)
    (by linarith) (by dsimp only [r_a1]; linarith) hMst (by linarith)
  rw [show (r_a1 - Δ_A / 4) - (r_mid + Δ_A / 4) = Δ_A / 2 by dsimp only [r_a1]; ring] at hs3
  change ContDiff ℝ ∞ s_3 ∧ (∀ v, 0 ≤ s_3 v ∧ s_3 v ≤ 1) ∧ (∀ v, ‖v‖ ≤ r_mid + Δ_A / 4 → s_3 v = 1) ∧
    (∀ v, r_a1 - Δ_A / 4 ≤ ‖v‖ → s_3 v = 0) ∧ (∀ v, ‖fderiv ℝ s_3 v‖ ≤ M_st / (Δ_A / 2)) at hs3
  let ρ_A : Euc 2 → ℝ := fun v => δ_gl + (δ_out - δ_gl) * s_1 v + (δ_tor - δ_gl) * s_3 v
  have hρA_cd : ContDiff ℝ ∞ ρ_A :=
    (contDiff_const.add (contDiff_const.mul hs1_cd)).add (contDiff_const.mul hs3.1)
  have hρA_pos : ∀ v, 0 < ρ_A v := fun v => by
    dsimp only [ρ_A]; nlinarith only [hδgl0, hδgl_out, hδgl_tor, (hs1_01 v).1, (hs3.2.1 v).1]
  let c_A : Euc 2 → Euc 2 := fun v => (1 - s_3 v) • a_exit + s_3 v • euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))
  let B_A : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
    if r_a1 ≤ ‖v‖ then ρ_A v • ((γ_GL (s_2 v)).comp (tgReflY2D flipW))
    else ρ_A v • ((A_T (s_3 v • v)).comp L_end)
  have hBA_match : ∀ x : Euc 2, r_a1 - Δ_A / 4 ≤ ‖x‖ → ‖x‖ ≤ r_a1 + Δ_A / 4 →
      ρ_A x • ((γ_GL (s_2 x)).comp (tgReflY2D flipW)) = ρ_A x • ((A_T (s_3 x • x)).comp L_end) := fun x h1 h2 => by
    rw [hs2.2.2.1 x h2, hγ_1 1 le_rfl, hs3.2.2.2.1 x h1, zero_smul]
    congr 1; ext w; simp only [M_gl, ContinuousLinearMap.comp_apply, tgReflY2D_invol]
  have hBA_eq_hi : ∀ v : Euc 2, r_a1 - Δ_A / 4 < ‖v‖ →
      B_A =ᶠ[𝓝 v] fun x => ρ_A x • ((γ_GL (s_2 x)).comp (tgReflY2D flipW)) := fun v hv =>
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hv) fun x hx => by
      dsimp only [B_A]; split_ifs with hge
      · rfl
      · exact (hBA_match x hx.le (by linarith)).symm
  have hBA_eq_lo : ∀ v : Euc 2, ‖v‖ < r_a1 + Δ_A / 4 →
      B_A =ᶠ[𝓝 v] fun x => ρ_A x • ((A_T (s_3 x • x)).comp L_end) := fun v hv =>
    Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hv) fun x hx => by
      dsimp only [B_A]; split_ifs with hge
      · exact hBA_match x (by linarith) hx.le
      · rfl
  let U_vA : Set (Euc 2) := Metric.ball (0 : Euc 2) (1 + 2 * ε_0)
  have hTfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (m := ∞) (by simp)
  have hAT_cd : ContDiffOn ℝ ∞ A_T U_vA :=
    ((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 (Euc 2)) euc4FstCLM).contDiff.comp_contDiffOn
      (((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 Euc4).flip childBAnnInl4).contDiff.comp_contDiffOn
        (hTfd_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
          fun v hv => hBox_sub ⟨(q_ex, v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
            Metric.ball_subset_closedBall hv⟩, rfl⟩))
  have hcA_cd : ContDiffOn ℝ ∞ c_A U_vA :=
    ((contDiff_const.sub hs3.1).smul contDiff_const).contDiffOn.add
      (hs3.1.contDiffOn.smul (euc4FstCLM.contDiff.comp_contDiffOn
        (hT_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
          fun v hv => hBox_sub ⟨(q_ex, v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
            Metric.ball_subset_closedBall hv⟩, rfl⟩)))
  have hBA_cd : ContDiffOn ℝ ∞ B_A U_vA := fun v hv => by
    by_cases hhi : r_a1 - Δ_A / 4 < ‖v‖
    · have h1 : ContDiff ℝ ∞ (fun x : Euc 2 => ρ_A x • ((γ_GL (s_2 x)).comp (tgReflY2D flipW))) :=
        hρA_cd.smul (((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2)).flip (tgReflY2D flipW)).contDiff.comp
          (hγ_cd.comp hs2.1))
      exact (h1.contDiffAt.congr_of_eventuallyEq (hBA_eq_hi v hhi)).contDiffWithinAt
    · have hlo : ‖v‖ < r_a1 + Δ_A / 4 := by linarith [not_lt.mp hhi]
      have hscale_mem : ∀ x ∈ U_vA, s_3 x • x ∈ U_vA := fun x hx => by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hs3.2.1 x).1]
        exact (mul_le_of_le_one_left (norm_nonneg x) (hs3.2.1 x).2).trans_lt (mem_ball_zero_iff.mp hx)
      have h1 : ContDiffOn ℝ ∞ (fun x : Euc 2 => ρ_A x • ((A_T (s_3 x • x)).comp L_end)) U_vA :=
        hρA_cd.contDiffOn.smul (((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2)).flip L_end).contDiff.comp_contDiffOn
          (hAT_cd.comp (hs3.1.smul contDiff_id).contDiffOn hscale_mem))
      exact ((h1.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).congr_of_eventuallyEq (hBA_eq_lo v hlo)).contDiffWithinAt
  have hBA_bij : ∀ v ∈ Metric.closedBall (0 : Euc 2) R_out, Function.Bijective (B_A v) := fun v hv => by
    have hρne : ρ_A v ≠ 0 := (hρA_pos v).ne'
    have hsmul_bij : ∀ L : Euc 2 →L[ℝ] Euc 2, Function.Bijective L → Function.Bijective (ρ_A v • L) := fun L hL =>
      ⟨fun a b hab => hL.1 (smul_right_injective (Euc 2) hρne hab),
       fun y => by obtain ⟨x, hx⟩ := hL.2 ((ρ_A v)⁻¹ • y); exact ⟨x, by rw [smul_apply, hx, smul_smul, mul_inv_cancel₀ hρne, one_smul]⟩⟩
    dsimp only [B_A]; split_ifs
    · exact hsmul_bij _ ((hγ_bij (s_2 v)).comp
        ⟨fun a b h => by
          have h1 : tgReflY2D flipW (tgReflY2D flipW a) = tgReflY2D flipW (tgReflY2D flipW b) := congrArg (tgReflY2D flipW) h
          rwa [tgReflY2D_invol, tgReflY2D_invol] at h1,
         fun y => ⟨tgReflY2D flipW y, tgReflY2D_invol flipW y⟩⟩)
    · have hsv : euc2ProdToEuc4 (q_ex, s_3 v • v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) := by
        refine ⟨(q_ex, s_3 v • v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex, ?_⟩, rfl⟩
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hs3.2.1 v).1]
        exact (mul_le_of_le_one_left (norm_nonneg v) (hs3.2.1 v).2).trans
          ((mem_closedBall_zero_iff.mp hv).trans hRout_le)
      exact hsmul_bij _ ((hBox_est _ hsv).2.1.comp hLend_bij)
  -- Glue `Φ_BC(w, v) = Ψ_BC (δ_tor • L_end w, v)` (`‖v‖ ≤ r_mid`) with `Φ_A(w, v)` (`‖v‖ > r_mid`):
  let L_ξ : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (((δ_tor • L_end).comp euc4FstCLM).prod euc4SndCLM)
  have hLξ_apply : ∀ w v : Euc 2, L_ξ (euc2ProdToEuc4 (w, v)) = euc2ProdToEuc4 (δ_tor • L_end w, v) := fun w v => by
    change euc2ProdToEuc4 (δ_tor • L_end (euc4FstCLM _), euc4SndCLM _) = _
    rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
  have hLξ_bij : Function.Bijective L_ξ := by
    suffices hinj : Function.Injective L_ξ from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]; intro z hz
    have h1 := congrArg euc4FstCLM hz; have h2 := congrArg euc4SndCLM hz
    rw [map_zero] at h1 h2
    have h1' : δ_tor • L_end (euc4FstCLM z) = 0 := by
      change euc4FstCLM (euc2ProdToEuc4 (δ_tor • L_end (euc4FstCLM z), euc4SndCLM z)) = 0 at h1
      rwa [childBAnn_euc4Fst_mk] at h1
    have h2' : euc4SndCLM z = 0 := by
      change euc4SndCLM (euc2ProdToEuc4 (δ_tor • L_end (euc4FstCLM z), euc4SndCLM z)) = 0 at h2
      rwa [childBAnn_euc4Snd_mk] at h2
    have h1'' : euc4FstCLM z = 0 :=
      (injective_iff_map_eq_zero _).mp hLend_bij.1 _ ((smul_eq_zero.mp h1').resolve_left hδtor0.ne')
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    change euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = 0; rw [h1'', h2']; exact map_zero euc2ProdToEuc4CLM
  let Φ_A : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (c_A (euc4SndCLM z) + B_A (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z)
  let Φ_raw : Euc4 → Euc4 := fun z => if ‖euc4SndCLM z‖ ≤ r_mid then Ψ_BC_fn (L_ξ z) else Φ_A z
  have hGlue_mid : ∀ x : Euc4, r_mid - Δ_B / 4 ≤ ‖euc4SndCLM x‖ → ‖euc4SndCLM x‖ ≤ r_mid + Δ_A / 4 →
      Ψ_BC_fn (L_ξ x) = Φ_A x := fun x hlo hhi => by
    have hx_eq : x = euc2ProdToEuc4 (euc4FstCLM x, euc4SndCLM x) := (euc2ProdToEuc4_euc4ToEuc2Prod x).symm
    conv_lhs => rw [hx_eq]
    rw [hLξ_apply, hΨBC_hi _ _ hlo]
    dsimp only [Φ_A]
    have hs1 : s_1 (euc4SndCLM x) = 0 := hs1_0 _ (by dsimp only [r_a2]; linarith)
    have hs3_1 : s_3 (euc4SndCLM x) = 1 := hs3.2.2.1 _ hhi
    have hρ : ρ_A (euc4SndCLM x) = δ_tor := by dsimp only [ρ_A]; rw [hs1, hs3_1]; ring
    have hc : c_A (euc4SndCLM x) = euc4FstCLM (T (euc2ProdToEuc4 (q_ex, euc4SndCLM x))) := by
      dsimp only [c_A]; rw [hs3_1, sub_self, zero_smul, one_smul, zero_add]
    have hB : B_A (euc4SndCLM x) = δ_tor • ((A_T (euc4SndCLM x)).comp L_end) := by
      dsimp only [B_A]; simp only [show ¬(r_a1 ≤ ‖euc4SndCLM x‖) by dsimp only [r_a1]; linarith, ↓reduceIte, hρ, hs3_1, one_smul]
    rw [hc, hB, map_smul, smul_apply, ContinuousLinearMap.comp_apply]; rfl
  have hRaw_eq_BC : ∀ z : Euc4, ‖euc4SndCLM z‖ < r_mid + Δ_A / 4 → Φ_raw =ᶠ[𝓝 z] fun x => Ψ_BC_fn (L_ξ x) := fun z hz =>
    Filter.eventually_of_mem ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).mem_nhds hz) fun x hx => by
      dsimp only [Φ_raw]; split_ifs with hle
      · rfl
      · exact (hGlue_mid x (by linarith [not_le.mp hle]) hx.le).symm
  have hRaw_eq_A : ∀ z : Euc4, r_mid - Δ_B / 4 < ‖euc4SndCLM z‖ → Φ_raw =ᶠ[𝓝 z] Φ_A := fun z hz =>
    Filter.eventually_of_mem ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).mem_nhds hz) fun x hx => by
      dsimp only [Φ_raw]; split_ifs with hle
      · exact hGlue_mid x hx.le (by linarith)
      · rfl
  -- Smoothness, `fderiv`-bijectivity, and global injectivity of `Φ_raw` on `K_raw := ClosedD2 × {r_end ≤ ‖v‖ ≤ R_out}`:
  let U_raw0 : Set Euc4 := (L_ξ ⁻¹' U_BC ∩ {z | ‖euc4SndCLM z‖ < r_mid + Δ_A / 4}) ∪
    ({z | r_mid - Δ_B / 4 < ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ < 1 + 2 * ε_0})
  have hUraw0_open : IsOpen U_raw0 :=
    ((hUBC_open.preimage L_ξ.continuous).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)).union
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hRaw_cd : ContDiffOn ℝ ∞ Φ_raw U_raw0 := fun z hz => by
    rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
    · have h1 : ContDiffAt ℝ ∞ (fun x => Ψ_BC_fn (L_ξ x)) z :=
        (hΨBC_cd.contDiffAt (hUBC_open.mem_nhds hz1)).comp z L_ξ.contDiff.contDiffAt
      exact (h1.congr_of_eventuallyEq (hRaw_eq_BC z hz2)).contDiffWithinAt
    · have hv_mem : euc4SndCLM z ∈ U_vA := mem_ball_zero_iff.mpr hz2
      have h1 : ContDiffAt ℝ ∞ Φ_A z := by
        have hc := (hcA_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_mem)).comp z euc4SndCLM.contDiff.contDiffAt
        have hB := (hBA_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_mem)).comp z euc4SndCLM.contDiff.contDiffAt
        have hBw := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc 2) (F := Euc 2)).contDiff.contDiffAt.comp z
          (hB.prodMk euc4FstCLM.contDiff.contDiffAt)
        exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z ((hc.add hBw).prodMk euc4SndCLM.contDiff.contDiffAt)
      exact (h1.congr_of_eventuallyEq (hRaw_eq_A z hz1)).contDiffWithinAt
  have hRaw_bij_box : ∀ z ∈ childBAnnProdBox 0 1 R_out, z ∈ U_raw0 ∧ Function.Bijective (fderiv ℝ Φ_raw z) := by
    rintro _ ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
    by_cases hle : ‖v‖ ≤ r_mid
    · have hLmem : L_ξ (euc2ProdToEuc4 (w, v)) ∈ U_BC := by
        rw [hLξ_apply]; refine hBox_UBC ⟨(δ_tor • L_end w, v), ⟨?_, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
        exact mul_le_of_le_one_right hδtor0.le (mem_closedBall_zero_iff.mp hw)
      have hzlt : ‖euc4SndCLM (euc2ProdToEuc4 (w, v))‖ < r_mid + Δ_A / 4 := by rw [childBAnn_euc4Snd_mk]; linarith
      refine ⟨Or.inl ⟨hLmem, hzlt⟩, ?_⟩
      rw [(hRaw_eq_BC _ hzlt).fderiv_eq]
      have hd := (hΨBC_cd.contDiffAt (hUBC_open.mem_nhds hLmem)).differentiableAt (by simp)
      change Function.Bijective (fderiv ℝ (Ψ_BC_fn ∘ L_ξ) _)
      rw [(hd.hasFDerivAt.comp _ L_ξ.hasFDerivAt).fderiv]
      exact (hΨBC_bij _ hLmem).comp hLξ_bij
    · have hgt : r_mid < ‖v‖ := not_le.mp hle
      have hzgt : r_mid - Δ_B / 4 < ‖euc4SndCLM (euc2ProdToEuc4 (w, v))‖ := by rw [childBAnn_euc4Snd_mk]; linarith
      have hv_mem : v ∈ U_vA := mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv])
      refine ⟨Or.inr ⟨hzgt, by rw [childBAnn_euc4Snd_mk]; linarith [mem_closedBall_zero_iff.mp hv]⟩, ?_⟩
      rw [(hRaw_eq_A _ hzgt).fderiv_eq]
      exact childBAnn_affineFiber4D_bij
        ((hcA_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_mem)).differentiableAt (by simp))
        ((hBA_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_mem)).differentiableAt (by simp))
        (hBA_bij v hv)
  have hRaw_inj : Set.InjOn Φ_raw (childBAnnProdBox 0 1 R_out) := by
    rintro _ ⟨⟨w₁, v₁⟩, ⟨hw₁, hv₁⟩, rfl⟩ _ ⟨⟨w₂, v₂⟩, ⟨hw₂, hv₂⟩, rfl⟩ hEq
    have hLmem : ∀ w v : Euc 2, w ∈ ClosedD2 → ‖v‖ ≤ r_mid →
        L_ξ (euc2ProdToEuc4 (w, v)) ∈ childBAnnProdBox 0 δ_tor r_mid := fun w v hw hv => by
      rw [hLξ_apply]; refine ⟨(δ_tor • L_end w, v), ⟨?_, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
      exact mul_le_of_le_one_right hδtor0.le (mem_closedBall_zero_iff.mp hw)
    have hBC_norm_le : ∀ w v : Euc 2, w ∈ ClosedD2 → ‖v‖ ≤ r_mid →
        ‖euc4SndCLM (Ψ_BC_fn (L_ξ (euc2ProdToEuc4 (w, v))))‖ ≤ r_mid := fun w v hw hv => by
      rw [hLξ_apply]
      have hξ : δ_tor • L_end w ∈ Metric.closedBall (0 : Euc 2) δ_tor := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
        exact mul_le_of_le_one_right hδtor0.le (mem_closedBall_zero_iff.mp hw)
      by_cases hlt : ‖v‖ < r_mid
      · exact ((hΨBC_err _ hξ v (mem_closedBall_zero_iff.mpr hv)).2.2 hlt).le
      · have heq : ‖v‖ = r_mid := le_antisymm hv (not_lt.mp hlt)
        rw [hΨBC_hi _ v (by linarith), childBAnn_euc4Snd_mk, heq]
    dsimp only [Φ_raw] at hEq; rw [childBAnn_euc4Snd_mk, childBAnn_euc4Snd_mk] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact hLξ_bij.1 (hΨBC_inj (hLmem w₁ v₁ hw₁ h1) (hLmem w₂ v₂ hw₂ h2) hEq)
    · exfalso
      have ha := hBC_norm_le w₁ v₁ hw₁ h1
      have hb : ‖euc4SndCLM (Φ_A (euc2ProdToEuc4 (w₂, v₂)))‖ = ‖v₂‖ := by dsimp only [Φ_A]; rw [childBAnn_euc4Snd_mk, childBAnn_euc4Snd_mk]
      rw [hEq, hb] at ha; linarith [not_le.mp h2]
    · exfalso
      have ha := hBC_norm_le w₂ v₂ hw₂ h2
      have hb : ‖euc4SndCLM (Φ_A (euc2ProdToEuc4 (w₁, v₁)))‖ = ‖v₁‖ := by dsimp only [Φ_A]; rw [childBAnn_euc4Snd_mk, childBAnn_euc4Snd_mk]
      rw [← hEq, hb] at ha; linarith [not_le.mp h1]
    · dsimp only [Φ_A] at hEq
      have hv_eq : v₁ = v₂ := by simpa only [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEq
      have hw_eq' : c_A v₁ + B_A v₁ w₁ = c_A v₁ + B_A v₁ w₂ := by
        simpa only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hv_eq] using congrArg euc4FstCLM hEq
      rw [(hBA_bij v₁ hv₁).1 (add_left_cancel hw_eq'), hv_eq]
  -- Precompose `Φ_raw` with the radial-reversal diffeomorphism `α(u, w) = (w, ρ(u))` on `cdx25B_annulus`:
  let r_of : ℝ → ℝ := fun s => R_out - 2 * (R_out - r_end) * (s - 1); let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
  let U_ρ : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
  have hρ_res := childBAnn_radialReverse2D_regular (r_end := r_end) (R_out := R_out) (by linarith) (by linarith)
  change IsOpen U_ρ ∧ {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U_ρ ∧ ContDiffOn ℝ ∞ ρ U_ρ ∧
    (∀ u ∈ U_ρ, Function.Bijective (fderiv ℝ ρ u)) ∧ Set.InjOn ρ {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ∧
    (∀ u : Euc 2, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 / 2 → ‖ρ u‖ = r_of ‖u‖) at hρ_res
  obtain ⟨hUρ_open, hUρ_sub, hρ_cd, hρ_bij, hρ_inj, hρ_norm⟩ := hρ_res
  let α : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4SndCLM z, ρ (euc4FstCLM z)); let U_α : Set Euc4 := euc4FstCLM ⁻¹' U_ρ
  have hUα_open : IsOpen U_α := hUρ_open.preimage euc4FstCLM.continuous
  have hα_cd : ContDiffOn ℝ ∞ α U_α := euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (euc4SndCLM.contDiff.contDiffOn.prodMk (hρ_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz))
  have hα_bij : ∀ z ∈ U_α, Function.Bijective (fderiv ℝ α z) := fun z hz => by
    suffices hinj : Function.Injective (fderiv ℝ α z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hρ_d := (hρ_cd.contDiffAt (hUρ_open.mem_nhds hz)).differentiableAt (by simp)
    have hα_d : HasFDerivAt α (euc2ProdToEuc4CLM.comp (euc4SndCLM.prod ((fderiv ℝ ρ (euc4FstCLM z)).comp euc4FstCLM))) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z (euc4SndCLM.hasFDerivAt.prodMk (hρ_d.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt))
    rw [hα_d.fderiv, injective_iff_map_eq_zero]; intro h hh
    have h1 := congrArg euc4FstCLM hh; have h2 := congrArg euc4SndCLM hh; rw [map_zero] at h1 h2
    have h1' : euc4SndCLM h = 0 := by
      change euc4FstCLM (euc2ProdToEuc4 (euc4SndCLM h, fderiv ℝ ρ (euc4FstCLM z) (euc4FstCLM h))) = 0 at h1
      rwa [childBAnn_euc4Fst_mk] at h1
    have h2' : euc4FstCLM h = 0 := by
      change euc4SndCLM (euc2ProdToEuc4 (euc4SndCLM h, fderiv ℝ ρ (euc4FstCLM z) (euc4FstCLM h))) = 0 at h2
      rw [childBAnn_euc4Snd_mk] at h2; exact (injective_iff_map_eq_zero _).mp (hρ_bij _ hz).1 _ h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = 0
    rw [h2', h1']; exact map_zero euc2ProdToEuc4CLM
  have hα_box : ∀ z ∈ cdx25B_annulus, α z ∈ childBAnnProdBox 0 1 R_out := fun z hz => by
    refine ⟨(euc4SndCLM z, ρ (euc4FstCLM z)), ⟨mem_closedBall_zero_iff.mpr hz.2.2, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
    change ‖ρ (euc4ToEuc2Prod z).1‖ ≤ R_out
    rw [hρ_norm _ hz.1 hz.2.1]; dsimp only [r_of]; nlinarith only [hz.1, hz.2.1, hRout, hrm, hrm1, hrend]
  let U_raw : Set Euc4 := U_raw0 ∩ {z : Euc4 | Function.Bijective (fderiv ℝ Φ_raw z)}
  have hUraw_open : IsOpen U_raw := childBAnn_isOpen_bij_fderiv4D hUraw0_open hRaw_cd
  let U_4 : Set Euc4 := U_α ∩ α ⁻¹' U_raw; let Φ : Euc4 → Euc4 := Φ_raw ∘ α
  have hU4_open : IsOpen U_4 := hα_cd.continuousOn.isOpen_inter_preimage hUα_open hUraw_open
  have hU4_sub : cdx25B_annulus ⊆ U_4 := fun z hz => ⟨hUρ_sub ⟨hz.1, hz.2.1⟩, hRaw_bij_box _ (hα_box z hz)⟩
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U_4 := (hRaw_cd.mono inter_subset_left).comp (hα_cd.mono inter_subset_left) fun _ hz => hz.2
  have hΦ_bij : ∀ z ∈ U_4, Function.Bijective (fderiv ℝ Φ z) := fun z hz => by
    have h1 := ((hRaw_cd.mono inter_subset_left).contDiffAt (hUraw_open.mem_nhds hz.2)).differentiableAt (by simp)
    have h2 := (hα_cd.contDiffAt (hUα_open.mem_nhds hz.1)).differentiableAt (by simp)
    rw [(h1.hasFDerivAt.comp z h2.hasFDerivAt).fderiv]; exact hz.2.2.comp (hα_bij z hz.1)
  have hΦ_inj : Set.InjOn Φ cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hα_eq : α z₁ = α z₂ := hRaw_inj (hα_box z₁ hz₁) (hα_box z₂ hz₂) hEq
    have h1 : euc4SndCLM z₁ = euc4SndCLM z₂ := by have := congrArg euc4FstCLM hα_eq; dsimp only [α] at this; rwa [childBAnn_euc4Fst_mk, childBAnn_euc4Fst_mk] at this
    have h2 : euc4FstCLM z₁ = euc4FstCLM z₂ := by have := congrArg euc4SndCLM hα_eq; dsimp only [α] at this; rw [childBAnn_euc4Snd_mk, childBAnn_euc4Snd_mk] at this; exact hρ_inj ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩ this
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]; change euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) = euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂); rw [h1, h2]
  refine ⟨U_4, Φ, hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj, ?_, ?_, ?_⟩
  · intro q; have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hα1 : α (handleToEuc4 q.1) = euc2ProdToEuc4 (q.1.2.1, R_out • q.1.1.1) := by
      change euc2ProdToEuc4 (euc4SndCLM (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)), ρ (euc4FstCLM (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)))) = _
      rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]; dsimp only [ρ, r_of]; rw [hu1, sub_self, mul_zero, sub_zero, div_one]
    have hnorm : ‖R_out • q.1.1.1‖ = R_out := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    change Φ_raw (α (handleToEuc4 q.1)) = _; rw [hα1]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk]
    simp only [show ¬(‖R_out • q.1.1.1‖ ≤ r_mid) by linarith, ↓reduceIte]; dsimp only [Φ_A]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
    have hs1 : s_1 (R_out • q.1.1.1) = 1 := hs1_1 _ (by linarith)
    have hs2_0 : s_2 (R_out • q.1.1.1) = 0 := hs2.2.2.2.1 _ (by dsimp only [r_a2, Δ_A]; linarith)
    have hs3_0 : s_3 (R_out • q.1.1.1) = 0 := hs3.2.2.2.1 _ (by dsimp only [r_a1, Δ_A]; linarith)
    have hρ1 : ρ_A (R_out • q.1.1.1) = δ_out := by dsimp only [ρ_A]; rw [hs1, hs3_0]; ring
    have hc1 : c_A (R_out • q.1.1.1) = a_exit := by dsimp only [c_A]; rw [hs3_0, sub_zero, one_smul, zero_smul, add_zero]
    have hB1 : B_A (R_out • q.1.1.1) = δ_out • tgReflY2D flipW := by
      dsimp only [B_A]; simp only [show r_a1 ≤ ‖R_out • q.1.1.1‖ by dsimp only [r_a1, Δ_A]; linarith, ↓reduceIte, hρ1, hs2_0, hγ_0 0 le_rfl]
      ext w; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [hc1, hB1, smul_apply]
  · intro q; have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hu32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hu1, mul_one]
    have hα32 : α (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = euc2ProdToEuc4 (q.1.2.1, r_end • q.1.1.1) := by
      dsimp only [α]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]; dsimp only [ρ, r_of]; rw [hu32]; congr 2; rw [smul_smul]; congr 1; ring
    have hnorm : ‖r_end • q.1.1.1‖ = r_end := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    change Φ_raw (α _) = _; rw [hα32]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk]
    simp only [show ‖r_end • q.1.1.1‖ ≤ r_mid by linarith, ↓reduceIte, hLξ_apply]; exact hΨBC_lo _ _ (by linarith)
  · intro z hz; dsimp only
    let r_z := R_out - 2 * (R_out - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1); let v_z := (r_z / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1
    have hvz_norm : ‖v_z‖ = r_z := hρ_norm _ hz.1 hz.2.1
    have hrz_lo : r_end ≤ r_z := by dsimp only [r_z]; nlinarith only [hz.1, hz.2.1, hRout, hrm, hrm1]
    have hrz_hi : r_z ≤ R_out := by dsimp only [r_z]; nlinarith only [hz.1, hz.2.1, hRout, hrm, hrm1]
    have hw1 : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    have hξ_mem : δ_tor • L_end (euc4SndCLM z) ∈ Metric.closedBall (0 : Euc 2) δ_tor := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]; exact mul_le_of_le_one_right hδtor0.le hw1
    have hΦ_eval : Φ z = Φ_raw (euc2ProdToEuc4 (euc4SndCLM z, v_z)) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hΦ_eval]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk]
      split_ifs with hle
      · rw [hLξ_apply]
        by_cases hlt : ‖v_z‖ < r_mid
        · exact ((hΨBC_err _ hξ_mem v_z (mem_closedBall_zero_iff.mpr hle)).2.2 hlt).le.trans hRout.le
        · rw [hΨBC_hi _ v_z (by linarith [not_lt.mp hlt]), euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      · dsimp only [Φ_A]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, childBAnn_euc4Snd_mk, hvz_norm]; exact hrz_hi
    · intro hge
      rw [hΦ_eval]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk]
      simp only [show ¬(‖v_z‖ ≤ r_mid) by rw [hvz_norm]; linarith, ↓reduceIte]
      dsimp only [Φ_A]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
      have hs3_0 : s_3 v_z = 0 := hs3.2.2.2.1 v_z (by rw [hvz_norm]; dsimp only [r_a1, Δ_A]; linarith)
      have hc : c_A v_z = a_exit := by dsimp only [c_A]; rw [hs3_0, sub_zero, one_smul, zero_smul, add_zero]
      rw [hc]; refine ⟨?_, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      dsimp only [B_A]; simp only [show r_a1 ≤ ‖v_z‖ by rw [hvz_norm]; dsimp only [r_a1, Δ_A]; linarith, ↓reduceIte]
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (hρA_pos v_z).le]
      by_cases hhi : r_a2 - Δ_A / 4 ≤ r_z
      · have hs2_0 : s_2 v_z = 0 := hs2.2.2.2.1 v_z (by rw [hvz_norm]; exact hhi)
        rw [hs2_0, hγ_0 0 le_rfl]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, tgReflY2D_norm]
        have hρ_le : ρ_A v_z ≤ δ_out := by dsimp only [ρ_A]; rw [hs3_0]; nlinarith only [hδgl_out, (hs1_01 v_z).2]
        exact (mul_le_mul hρ_le hw1 (norm_nonneg _) hδout0.le).trans_eq (mul_one _)
      · have hs1_0' : s_1 v_z = 0 := hs1_0 v_z (by rw [hvz_norm]; linarith [not_le.mp hhi])
        have hρ_eq : ρ_A v_z = δ_gl := by dsimp only [ρ_A]; rw [hs1_0', hs3_0]; ring
        rw [hρ_eq]
        have h1 : ‖γ_GL (s_2 v_z) (tgReflY2D flipW (euc4SndCLM z))‖ ≤ C_GL :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            ((mul_le_mul (hγ_bd _) (by rw [tgReflY2D_norm]; exact hw1) (norm_nonneg _) (by linarith)).trans_eq (mul_one _))
        exact (mul_le_mul_of_nonneg_left h1 hδgl0.le).trans hδgl_CGL
    · intro hge hle
      have hEvalA : Φ z = Φ_A (euc2ProdToEuc4 (euc4SndCLM z, v_z)) := by
        rw [hΦ_eval]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk]
        split_ifs with hle'
        · exact hGlue_mid _ (by rw [childBAnn_euc4Snd_mk, hvz_norm]; linarith) (by rw [childBAnn_euc4Snd_mk]; linarith)
        · rfl
      rw [hEvalA]; dsimp only [Φ_A]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
      refine ⟨⟨c_A v_z, ⟨1 - s_3 v_z, s_3 v_z, by linarith [(hs3.2.1 v_z).2], (hs3.2.1 v_z).1, by ring, rfl⟩, ?_⟩, rfl⟩
      rw [add_sub_cancel_left]
      have hs1 : s_1 v_z = 0 := hs1_0 v_z (by rw [hvz_norm]; dsimp only [r_a2, Δ_A]; linarith)
      have hρ_le : ρ_A v_z ≤ δ_tor := by dsimp only [ρ_A]; rw [hs1]; nlinarith only [hδgl_tor, (hs3.2.1 v_z).2]
      have hB_eq : B_A v_z = ρ_A v_z • ((A_T (s_3 v_z • v_z)).comp L_end) := by
        dsimp only [B_A]; split_ifs with hge'
        · exact hBA_match v_z (by linarith) (by rw [hvz_norm]; dsimp only [r_a1, Δ_A] at *; linarith)
        · rfl
      rw [hB_eq, smul_apply, norm_smul, Real.norm_of_nonneg (hρA_pos v_z).le]
      have hsv : euc2ProdToEuc4 (q_ex, s_3 v_z • v_z) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) := by
        refine ⟨(q_ex, s_3 v_z • v_z), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex, ?_⟩, rfl⟩
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hs3.2.1 v_z).1, hvz_norm]
        exact (mul_le_of_le_one_left (by linarith) (hs3.2.1 v_z).2).trans (by linarith)
      have hAT_le : ‖A_T (s_3 v_z • v_z) (L_end (euc4SndCLM z))‖ ≤ M_T :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (hBox_est _ hsv).2.2.1)
            (by rw [hLend_norm]; exact hw1) (norm_nonneg _) (by linarith)).trans_eq (mul_one _))
      exact (mul_le_mul hρ_le hAT_le (norm_nonneg _) hδtor0.le).trans_eq (mul_comm _ _)
    · intro hle
      rw [hΦ_eval]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk]
      simp only [show ‖v_z‖ ≤ r_mid by rw [hvz_norm]; exact hle, ↓reduceIte, hLξ_apply]
      have herr := hΨBC_err _ hξ_mem v_z (mem_closedBall_zero_iff.mpr (by rw [hvz_norm]; exact hle))
      exact ⟨herr.1, herr.2.1⟩
    · intro hle
      rw [hΦ_eval]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk]
      simp only [show ‖v_z‖ ≤ r_mid by rw [hvz_norm]; linarith, ↓reduceIte, hLξ_apply]
      exact hΨBC_lo _ _ (by rw [hvz_norm]; exact hle)

end SeamBridgeModel

#print axioms childBAnn_seamBridge_model4D

end Poincare4DModern.Core
