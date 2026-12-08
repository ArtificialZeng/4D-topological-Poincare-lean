import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04S1_SeamPhaseC4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A0_TurnPrimitives4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

/-!
# ChildB Wire — Module 04S2: Complete Decoupled Euclidean Seam-Crossing Bridge (`Cdx25B2RegularAnnulus Euc4`)
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04S2_SeamBridgeModel4D`)

Combines:
- **Phase A + B** (`r_mid_1 ≤ ‖v‖ ≤ R_out`): block-triangular `(w, v) ↦ (c_A(v) + B_A(v) w, ψ(v))`,
  using compiled `ChildBAnn_01A0.childBAnn_exists_gl2_pos_path` and compiled
  `ChildBAnn_02A1.childBAnn_seamTransition_normalBlend_diffeo`,
- **Phase C** (`r_end ≤ ‖v‖ ≤ r_mid_1`): decoupled pure Taylor homotopy `Ψ_C(δ_tor • L_end w, v)`
  from `ChildBWire_04S1_SeamPhaseC4D`,
glued identically on the open collar `r_mid_1 - Δ_C/4 < ‖v‖ < r_mid_1 + Δ_B/4`, and precomposed
with the smooth radial reversal `ρ : {1 ≤ ‖u‖ ≤ 3/2} → {r_end ≤ ‖v‖ ≤ R_out}` to produce a
literal `Cdx25B2RegularAnnulus Euc4` connecting:
- inner boundary (`‖u‖ = 1`): `(a_exit + δ_out • tgReflY2D flipW w, R_out • u)`
- outer boundary (`‖u‖ = 3/2`): `T (q_ex + δ_tor • L_end w, r_end • u)`,
together with exact pointwise sector/radius bounds for disjointness from both the base exit
and the torus staircase.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SeamBridgeModel

/-- Smooth radial reversal `u ↦ ((R_out - 2*(R_out - r_end)*(‖u‖ - 1)) / ‖u‖) • u` on `Euc 2`. -/
lemma childBWire_radialReverse2D_regular {r_end R_out : ℝ} (hrend : 0 < r_end) (hlt : r_end < R_out) :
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
  have hU_sub : {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U := fun u hu =>
    ⟨by linarith [hu.1], by dsimp only [r_of]; nlinarith only [hu.1, hu.2, hrend, hlt]⟩
  have hρ_cd : ContDiffOn ℝ ∞ ρ U := fun u hu => by
    have hu0 : u ≠ 0 := by
      intro h0; subst h0; change 1 / 2 < ‖(0 : Euc 2)‖ ∧ _ at hu; rw [norm_zero] at hu; linarith [hu.1]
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
        rw [show (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => inner ℝ x x from
          funext fun x => (real_inner_self_eq_norm_sq x).symm]
        exact ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv
          (by ext h; simp [real_inner_comm, two_smul])
      rw [show (fun x : Euc 2 => ‖x‖) = fun x => Real.sqrt (‖x‖ ^ 2) from
        funext fun x => (Real.sqrt_sq (norm_nonneg x)).symm]
      refine ((Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt u hsq_d).congr_fderiv ?_
      rw [Real.sqrt_sq hu_pos.le, smul_smul]; congr 1; field_simp [hu_pos.ne']
    have hcoeff_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖ / ‖x‖)
        (((-(2 * (R_out - r_end)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u) u := by
      have hr_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖) ((-(2 * (R_out - r_end)) * ‖u‖⁻¹) • innerSL ℝ u) u := by
        refine ((hasFDerivAt_const R_out u).sub ((hnd.sub_const 1).const_mul (2 * (R_out - r_end)))).congr_fderiv ?_
        ext h; simp [smul_apply]; ring
      have hdiv : (fun x : Euc 2 => r_of ‖x‖ / ‖x‖) = fun x => r_of ‖x‖ * (‖x‖)⁻¹ :=
        funext fun _ => div_eq_mul_inv _ _
      rw [hdiv]
      refine (hr_d.mul ((hasDerivAt_inv hu_pos.ne').comp_hasFDerivAt u hnd)).congr_fderiv ?_
      ext h
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, inv_eq_one_div]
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
    exact (smul_eq_zero.mp hh).resolve_left (div_pos hu.2 hu_pos).ne'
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

/-- General block-triangular 4D `fderiv`-bijectivity: `(w, v) ↦ (c(v) + B(v) w, ψ(v))`. -/
lemma childBWire_blockTriangular4D_bij
    {c ψ : Euc 2 → Euc 2} {B : Euc 2 → (Euc 2 →L[ℝ] Euc 2)} {w v : Euc 2}
    (hc : DifferentiableAt ℝ c v) (hB : DifferentiableAt ℝ B v) (hψ : DifferentiableAt ℝ ψ v)
    (hB_bij : Function.Bijective (B v)) (hψ_bij : Function.Bijective (fderiv ℝ ψ v)) :
    Function.Bijective
      (fderiv ℝ (fun z : Euc4 =>
        euc2ProdToEuc4 (c (euc4SndCLM z) + B (euc4SndCLM z) (euc4FstCLM z), ψ (euc4SndCLM z)))
        (euc2ProdToEuc4 (w, v))) := by
  let F : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (c (euc4SndCLM z) + B (euc4SndCLM z) (euc4FstCLM z), ψ (euc4SndCLM z))
  suffices hinj : Function.Injective (fderiv ℝ F (euc2ProdToEuc4 (w, v))) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hSnd_eq : euc4SndCLM (euc2ProdToEuc4 (w, v)) = v := childBAnn_euc4Snd_mk w v
  have hFc_d : DifferentiableAt ℝ (fun z : Euc4 => c (euc4SndCLM z)) (euc2ProdToEuc4 (w, v)) :=
    (hSnd_eq.symm ▸ hc).comp _ euc4SndCLM.differentiableAt
  have hFB_d : DifferentiableAt ℝ (fun z : Euc4 => B (euc4SndCLM z) (euc4FstCLM z)) (euc2ProdToEuc4 (w, v)) :=
    ((hSnd_eq.symm ▸ hB).comp _ euc4SndCLM.differentiableAt).clm_apply euc4FstCLM.differentiableAt
  have hFψ_d : DifferentiableAt ℝ (fun z : Euc4 => ψ (euc4SndCLM z)) (euc2ProdToEuc4 (w, v)) :=
    (hSnd_eq.symm ▸ hψ).comp _ euc4SndCLM.differentiableAt
  have hF_d : DifferentiableAt ℝ F (euc2ProdToEuc4 (w, v)) :=
    euc2ProdToEuc4CLM.differentiableAt.comp _ ((hFc_d.add hFB_d).prodMk hFψ_d)
  have hSnd_d : HasFDerivAt (fun z => euc4SndCLM (F z))
      ((fderiv ℝ ψ v).comp euc4SndCLM) (euc2ProdToEuc4 (w, v)) := by
    rw [show (fun z => euc4SndCLM (F z)) = ψ ∘ euc4SndCLM from funext fun z => childBAnn_euc4Snd_mk _ _]
    have hψ' : HasFDerivAt ψ (fderiv ℝ ψ v) (euc4SndCLM (euc2ProdToEuc4 (w, v))) := by
      rw [hSnd_eq]; exact hψ.hasFDerivAt
    exact hψ'.comp (euc2ProdToEuc4 (w, v)) euc4SndCLM.hasFDerivAt
  have hInl_d : HasFDerivAt (fun x : Euc 2 => euc4FstCLM (F (euc2ProdToEuc4 (x, v)))) (B v) w := by
    rw [show (fun x : Euc 2 => euc4FstCLM (F (euc2ProdToEuc4 (x, v)))) = fun x => c v + B v x from
      funext fun x => by dsimp only [F]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, childBAnn_euc4Fst_mk]]
    exact (B v).hasFDerivAt.const_add (c v)
  rw [injective_iff_map_eq_zero]; intro h hh
  have hsnd0 : euc4SndCLM h = 0 := by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h)
      ((euc4SndCLM.hasFDerivAt.comp _ hF_d.hasFDerivAt).unique hSnd_d)
    simp only [ContinuousLinearMap.comp_apply, hh, map_zero] at h1
    exact (injective_iff_map_eq_zero _).mp hψ_bij.1 _ h1.symm
  have hh_inl : h = childBAnnInl4 (euc4FstCLM h) := by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
    change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = _; rw [hsnd0]; rfl
  have hfst0 : B v (euc4FstCLM h) = 0 := by
    have hlin : HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (x, v)) childBAnnInl4 w := by
      simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v w
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L (euc4FstCLM h))
      ((euc4FstCLM.hasFDerivAt.comp _ (hF_d.hasFDerivAt.comp w hlin)).unique hInl_d)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [← hh_inl, hh, map_zero] at h1; exact h1.symm
  rw [hh_inl, (injective_iff_map_eq_zero _).mp hB_bij.1 _ hfst0, map_zero]

/-- **Complete Decoupled Euclidean 4D Seam-Crossing Bridge (`childBWire_seamBridge_regularAnnulus4D`)**:
Constructs a literal `Cdx25B2RegularAnnulus Euc4` bridging
`(a_exit + δ_out • tgReflY2D flipW w, R_out • u)` at `‖u‖ = 1`
to exact `T (q_ex + δ_tor • L_end w, r_end • u)` at `‖u‖ = 3/2`,
with explicit pointwise position/radius bounds on every zone of `cdx25B_annulus`. -/
theorem childBWire_seamBridge_regularAnnulus4D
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
    (hSmall_δ1 : M_T * δ_tor ≤ min (c_A / 4) (min (1 / 16) (min ((r_mid - r_mid_1) / 8) ((r_mid_1 - r_end) / 8))))
    (hSmall_δ2 : (2 * M_st / (r_mid_1 - r_end)) * (M_T * δ_tor) ≤ 1 / 8)
    (hSmall_δ3 : (3 + (2 * M_st / (r_mid_1 - r_end)) * δ_tor) * (M_T * δ_tor) ≤ c_A / (32 * M_T))
    (flipW : Bool) (L_end : Euc 2 →L[ℝ] Euc 2)
    (hLend_bij : Function.Bijective L_end) (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖)
    (hDet_pos : 0 < LinearMap.det
      ((euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, 0))).comp childBAnnInl4)).comp
        (L_end.comp (tgReflY2D flipW))).toLinearMap) :
    ∃ C : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        C.F (handleToEuc4 q.1) =
          euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        let r_z := R_out - 2 * (R_out - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)
        let v_z := (r_z / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1
        let p := euc4ToEuc2Prod (C.F z)
        ‖p.2‖ ≤ R_out ∧
        (r_mid + min ((R_out - r_mid) / 3) (r_mid - r_mid_1) ≤ r_z →
          p.1 ∈ Metric.closedBall a_exit δ_out ∧ p.2 = v_z) ∧
        (r_mid ≤ r_z → r_z ≤ r_mid + min ((R_out - r_mid) / 3) (r_mid - r_mid_1) →
          (∃ c ∈ segment ℝ a_exit (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))),
            ‖p.1 - c‖ ≤ M_T * δ_tor) ∧ p.2 = v_z) ∧
        (r_z ≤ r_mid →
          ‖p.1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * M_T * δ_tor ∧
          ‖p.2 - v_z‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor) ∧
        (r_z ≤ r_end + (r_mid_1 - r_end) / 4 →
          C.F z = T (euc2ProdToEuc4 (q_ex + δ_tor • L_end (euc4ToEuc2Prod z).2, v_z)))) := by
  have hrm_le : r_mid ≤ 1 + ε_0 := by linarith
  have hrm1_le : r_mid_1 ≤ 1 + ε_0 := by linarith
  have hMT0 : 0 < M_T := by linarith
  let Δ_A := min ((R_out - r_mid) / 3) (r_mid - r_mid_1)
  let Δ_B := r_mid - r_mid_1
  let Δ_C := r_mid_1 - r_end
  have hΔA : 0 < Δ_A := lt_min (by linarith) (by linarith)
  have hΔA_le : Δ_A ≤ (R_out - r_mid) / 3 := min_le_left _ _
  have hΔB : 0 < Δ_B := sub_pos.mpr hrm
  have hΔC : 0 < Δ_C := sub_pos.mpr hrm1
  have hSmall_C1 : M_T * (‖q_ex - p_0‖ + (r_mid_1 - 1)) ≤ min (1 / 8) (c_A / (32 * M_T)) :=
    (mul_le_mul_of_nonneg_left (by linarith) hMT0.le).trans hSmall_B1
  have hSmall_δ1_C : M_T * δ_tor ≤ min (c_A / 4) (min (1 / 16) (Δ_C / 8)) :=
    hSmall_δ1.trans (min_le_min le_rfl (min_le_min le_rfl (min_le_right _ _)))
  have hMTδ_B : M_T * δ_tor ≤ Δ_B / 8 :=
    hSmall_δ1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hMTδ_C : M_T * δ_tor ≤ Δ_C / 8 :=
    hSmall_δ1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
    euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
  let χ_C : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_end + Δ_C / 4)) / (Δ_C / 2))
  let Ψ_C : Euc4 → Euc4 := fun z =>
    let ξ := euc4FstCLM z; let v := euc4SndCLM z
    euc2ProdToEuc4
      (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ +
        χ_C v • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ),
       euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) +
        χ_C v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
          euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))))
  -- 1. Phase C (`Ψ_C`) from `ChildBWire_04S1`:
  have hPhC := childBWire_seamTransition_phaseC_regular T hWt_open hT_cd hBox_sub hδ0 hε0 hcA hMT1
    hMst1 hMst hqex hδtor0 hδtor_le hrend hrm1 hrm1_le
    (fun q hq => ⟨(hBox_est q hq).1, (hBox_est q hq).2.2.1, (hBox_est q hq).2.2.2⟩)
    (fun v hv => ⟨(hDeriv_bd v hv).1, (hDeriv_bd v hv).2.1⟩)
    hSmall_C1 hSmall_δ1_C hSmall_δ2 hSmall_δ3
  obtain ⟨U_C, hUC_open, hBox_UC, hΨC_cd, hΨC_bij, hΨC_inj, hΨC_hi, hΨC_lo, hΨC_err⟩ := hPhC
  change ContDiffOn ℝ ∞ Ψ_C U_C at hΨC_cd
  change ∀ z ∈ U_C, Function.Bijective (fderiv ℝ Ψ_C z) at hΨC_bij
  change Set.InjOn Ψ_C (childBAnnProdBox (0 : Euc 2) δ_tor r_mid_1) at hΨC_inj
  change ∀ ξ v : Euc 2, r_mid_1 - Δ_C / 4 ≤ ‖v‖ →
      Ψ_C (euc2ProdToEuc4 (ξ, v)) =
        euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ,
          euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))) at hΨC_hi
  change ∀ ξ v : Euc 2, ‖v‖ ≤ r_end + Δ_C / 4 →
      Ψ_C (euc2ProdToEuc4 (ξ, v)) = T (euc2ProdToEuc4 (q_ex + ξ, v)) at hΨC_lo
  change ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid_1,
      ‖euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))‖ ≤ 2 * M_T * δ_tor ∧
      ‖euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))‖ ≤ M_T * δ_tor at hΨC_err
  -- 2. Phase B normal-blend diffeo `ψ` from compiled `ChildBAnn_02A1`:
  let χ_B : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_mid_1 + Δ_B / 4)) / (Δ_B / 2))
  let ψ : Euc 2 → Euc 2 := fun v => v + χ_B v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v)
  have hNB := childBAnn_seamTransition_normalBlend_diffeo T hWt_open hT_cd hBox_sub hδ0 hε0 hMT1
    hMst1 hMst (Metric.closedBall_subset_closedBall (by linarith) hqex)
    (by linarith : 1 < r_mid_1) hrm hrm_le
    (fun v hv => (hDeriv_bd v hv).2.1) (fun v hv => (hDeriv_bd v hv).2.2)
    (hSmall_B1.trans (min_le_left _ _)) hSmall_B2
  obtain ⟨hψ_cd, hψ_d, hψ_bilip, hψ_lo, hψ_hi, hψ_err⟩ := hNB
  change ContDiffOn ℝ ∞ ψ (Metric.ball (0 : Euc 2) (1 + 2 * ε_0)) at hψ_cd
  change ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ‖fderiv ℝ (fun w => ψ w - w) v‖ ≤ 1 / 4 ∧
      (∀ h : Euc 2, (3 / 4 : ℝ) * ‖h‖ ≤ ‖(fderiv ℝ ψ v) h‖) ∧
      Function.Bijective (fderiv ℝ ψ v) at hψ_d
  change ∀ v₁ ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ v₂ ∈ Metric.closedBall (0 : Euc 2) r_mid,
      (3 / 4 : ℝ) * ‖v₁ - v₂‖ ≤ ‖ψ v₁ - ψ v₂‖ at hψ_bilip
  change ∀ v : Euc 2, ‖v‖ ≤ r_mid_1 + Δ_B / 4 → ψ v = euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) at hψ_lo
  change ∀ v : Euc 2, r_mid - Δ_B / 4 ≤ ‖v‖ → ψ v = v at hψ_hi
  change ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ‖ψ v - v‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) at hψ_err
  have hErr_B : 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) ≤ Δ_B / 16 := by
    have h1 : (2 * M_st / Δ_B) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8 := hSmall_B2
    have h2 : 2 * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) / Δ_B ≤ 1 / 8 := by
      have hnn : 0 ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) := by positivity
      calc 2 * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) / Δ_B
          = (2 * 1 / Δ_B) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) := by ring
        _ ≤ (2 * M_st / Δ_B) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) := by gcongr
        _ ≤ 1 / 8 := h1
    exact (div_le_iff₀ hΔB).mp h2 |> fun h => by linarith only [h]
  -- 3. Phase A fiber data `(c_A, B_A)` on `U_vA := ball 0 (1 + 2*ε_0)`:
  let r_a1 := r_mid + Δ_A
  let r_a2 := r_mid + 2 * Δ_A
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
  have hs1_aux := childBAnn_radialCutoff_props (r_a := r_a2 + Δ_A / 8) (r_b := r_a2 + 7 * Δ_A / 8) (M_st := M_st)
    (by dsimp only [r_a2]; linarith) (by dsimp only [r_a2]; linarith) hMst (by linarith)
  rw [show (r_a2 + 7 * Δ_A / 8) - (r_a2 + Δ_A / 8) = 3 * Δ_A / 4 by ring] at hs1_aux
  have hs1_cd : ContDiff ℝ ∞ s_1 := by
    rw [show s_1 = fun v => 1 - (1 - Real.smoothTransition ((‖v‖ - (r_a2 + Δ_A / 8)) / (3 * Δ_A / 4))) by
      funext v; dsimp only [s_1]; ring]
    exact contDiff_const.sub hs1_aux.1
  have hs1_01 : ∀ v, 0 ≤ s_1 v ∧ s_1 v ≤ 1 := fun v => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hs1_0 : ∀ v, ‖v‖ ≤ r_a2 + Δ_A / 8 → s_1 v = 0 := fun v hv => by
    have := hs1_aux.2.2.1 v hv; dsimp only [s_1]; linarith
  have hs1_1 : ∀ v, R_out - Δ_A / 8 ≤ ‖v‖ → s_1 v = 1 := fun v hv => by
    have := hs1_aux.2.2.2.1 v (by dsimp only [r_a2]; linarith [hΔA_le]); dsimp only [s_1]; linarith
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
    congr 1; apply ContinuousLinearMap.ext; intro w
    simp only [ContinuousLinearMap.comp_apply, M_gl]
    rw [tgReflY2D_invol]
  have hBA_eq_hi : ∀ v : Euc 2, r_a1 - Δ_A / 4 < ‖v‖ →
      B_A =ᶠ[𝓝 v] fun x => ρ_A x • ((γ_GL (s_2 x)).comp (tgReflY2D flipW)) := fun v hv =>
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hv) fun x hx => by
      by_cases hge : r_a1 ≤ ‖x‖
      · simp only [B_A, hge, ↓reduceIte]
      · simp only [B_A, hge, ↓reduceIte]
        exact (hBA_match x hx.le (by linarith [not_le.mp hge])).symm
  have hBA_eq_lo : ∀ v : Euc 2, ‖v‖ < r_a1 + Δ_A / 4 →
      B_A =ᶠ[𝓝 v] fun x => ρ_A x • ((A_T (s_3 x • x)).comp L_end) := fun v hv =>
    Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hv) fun x hx => by
      by_cases hge : r_a1 ≤ ‖x‖
      · simp only [B_A, hge, ↓reduceIte]
        exact hBA_match x (by linarith) hx.le
      · simp only [B_A, hge, ↓reduceIte]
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
      ⟨fun a b hab => hL.1 (smul_right_injective (Euc 2) hρne (by simpa using hab)),
       fun y => by obtain ⟨x, hx⟩ := hL.2 ((ρ_A v)⁻¹ • y); exact ⟨x, by simp [hx, smul_smul, mul_inv_cancel₀ hρne]⟩⟩
    dsimp only [B_A]; split_ifs
    · exact hsmul_bij _ ((hγ_bij (s_2 v)).comp (Function.Involutive.bijective (tgReflY2D_invol flipW)))
    · have hsv : euc2ProdToEuc4 (q_ex, s_3 v • v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) := by
        refine ⟨(q_ex, s_3 v • v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex, ?_⟩, rfl⟩
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hs3.2.1 v).1]
        exact (mul_le_of_le_one_left (norm_nonneg v) (hs3.2.1 v).2).trans
          ((mem_closedBall_zero_iff.mp hv).trans hRout_le)
      exact hsmul_bij _ ((hBox_est _ hsv).2.1.comp hLend_bij)
  have hψ_bij_all : ∀ v ∈ Metric.closedBall (0 : Euc 2) R_out, Function.Bijective (fderiv ℝ ψ v) := fun v hv => by
    by_cases hle : ‖v‖ ≤ r_mid
    · exact (hψ_d v (mem_closedBall_zero_iff.mpr hle)).2.2
    · have hlt_v : r_mid - Δ_B / 4 < ‖v‖ := by linarith [not_le.mp hle, hΔB]
      have heq : ψ =ᶠ[𝓝 v] id :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hlt_v)
          fun x hx => hψ_hi x hx.le
      rw [heq.fderiv_eq, fderiv_id]; exact Function.bijective_id
  have hψ_inj_all : Set.InjOn ψ (Metric.closedBall (0 : Euc 2) R_out) := fun v₁ hv₁ v₂ hv₂ hEq => by
    by_cases h1 : ‖v₁‖ ≤ r_mid
    · by_cases h2 : ‖v₂‖ ≤ r_mid
      · have hbi := hψ_bilip v₁ (mem_closedBall_zero_iff.mpr h1) v₂ (mem_closedBall_zero_iff.mpr h2)
        rw [hEq, sub_self, norm_zero] at hbi
        exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hbi]))
      · have h2gt : r_mid < ‖v₂‖ := not_le.mp h2
        have hψ2 : ψ v₂ = v₂ := hψ_hi v₂ (by linarith)
        by_cases h1hi : r_mid - Δ_B / 4 ≤ ‖v₁‖
        · rw [hψ_hi v₁ h1hi, hψ2] at hEq; exact hEq
        · have h1lt : ‖v₁‖ < r_mid - Δ_B / 4 := not_le.mp h1hi
          have hnorm1 : ‖ψ v₁‖ ≤ ‖v₁‖ + Δ_B / 16 := by
            have := norm_add_le v₁ (ψ v₁ - v₁)
            rw [add_sub_cancel] at this
            exact this.trans (add_le_add le_rfl ((hψ_err v₁ (mem_closedBall_zero_iff.mpr h1)).trans hErr_B))
          rw [hEq, hψ2] at hnorm1; linarith
    · by_cases h2 : ‖v₂‖ ≤ r_mid
      · have h1gt : r_mid < ‖v₁‖ := not_le.mp h1
        have hψ1 : ψ v₁ = v₁ := hψ_hi v₁ (by linarith)
        by_cases h2hi : r_mid - Δ_B / 4 ≤ ‖v₂‖
        · rw [hψ1, hψ_hi v₂ h2hi] at hEq; exact hEq
        · have h2lt : ‖v₂‖ < r_mid - Δ_B / 4 := not_le.mp h2hi
          have hnorm2 : ‖ψ v₂‖ ≤ ‖v₂‖ + Δ_B / 16 := by
            have := norm_add_le v₂ (ψ v₂ - v₂)
            rw [add_sub_cancel] at this
            exact this.trans (add_le_add le_rfl ((hψ_err v₂ (mem_closedBall_zero_iff.mpr h2)).trans hErr_B))
          rw [← hEq, hψ1] at hnorm2; linarith
      · rw [hψ_hi v₁ (by linarith [not_le.mp h1]), hψ_hi v₂ (by linarith [not_le.mp h2])] at hEq; exact hEq
  -- 4. Glue `Ψ_C ∘ L_ξ` (`‖v‖ ≤ r_mid_1`) with `Φ_AB` (`‖v‖ > r_mid_1`) on open collar `r_mid_1 - Δ_C/4 < ‖v‖ < r_mid_1 + Δ_B/4`:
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
  let Φ_AB : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (c_A (euc4SndCLM z) + B_A (euc4SndCLM z) (euc4FstCLM z), ψ (euc4SndCLM z))
  let Φ_raw : Euc4 → Euc4 := fun z => if ‖euc4SndCLM z‖ ≤ r_mid_1 then Ψ_C (L_ξ z) else Φ_AB z
  have hΦAB_on_mid : ∀ w v : Euc 2, ‖v‖ ≤ r_mid + Δ_A / 4 →
      Φ_AB (euc2ProdToEuc4 (w, v)) =
        euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v (δ_tor • L_end w), ψ v) := fun w v hv => by
    dsimp only [Φ_AB]
    rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
    have hs1 : s_1 v = 0 := hs1_0 v (by dsimp only [r_a2]; linarith)
    have hs3_1 : s_3 v = 1 := hs3.2.2.1 v hv
    have hnot : ¬ (r_a1 ≤ ‖v‖) := by dsimp only [r_a1]; linarith
    have hρ : ρ_A v = δ_tor := by dsimp only [ρ_A]; rw [hs1, hs3_1]; ring
    have hc : c_A v = euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) := by
      dsimp only [c_A]; rw [hs3_1, sub_self, zero_smul, zero_add, one_smul]
    have hB : B_A v w = A_T v (δ_tor • L_end w) := by
      dsimp only [B_A]
      simp only [hnot, ↓reduceIte, hρ, hs3_1, one_smul, smul_apply,
        ContinuousLinearMap.comp_apply, map_smul]
    rw [hc, hB]
  have hGlue_m1 : ∀ x : Euc4, r_mid_1 - Δ_C / 4 ≤ ‖euc4SndCLM x‖ → ‖euc4SndCLM x‖ ≤ r_mid_1 + Δ_B / 4 →
      Ψ_C (L_ξ x) = Φ_AB x := fun x hlo hhi => by
    have hx_eq : x = euc2ProdToEuc4 (euc4FstCLM x, euc4SndCLM x) := (euc2ProdToEuc4_euc4ToEuc2Prod x).symm
    conv_lhs => rw [hx_eq]
    conv_rhs => rw [hx_eq]
    rw [hLξ_apply, hΨC_hi _ _ hlo, hΦAB_on_mid _ _ (by linarith), hψ_lo _ hhi]
  -- Direct open union `U_raw`:
  let U_raw : Set Euc4 :=
    ({z : Euc4 | ‖euc4SndCLM z‖ < r_mid_1 + Δ_B / 4} ∩ L_ξ ⁻¹' U_C) ∪
    {z : Euc4 | r_mid_1 - Δ_C / 4 < ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ < 1 + 2 * ε_0}
  have hUraw_open : IsOpen U_raw :=
    ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter (hUC_open.preimage L_ξ.continuous)).union
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hΦraw_eq_lo : ∀ z : Euc4, ‖euc4SndCLM z‖ < r_mid_1 + Δ_B / 4 →
      Φ_raw =ᶠ[𝓝 z] fun x => Ψ_C (L_ξ x) := fun z hz =>
    Filter.eventually_of_mem ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).mem_nhds hz) fun x hx => by
      by_cases hle : ‖euc4SndCLM x‖ ≤ r_mid_1
      · simp only [Φ_raw, hle, ↓reduceIte]
      · simp only [Φ_raw, hle, ↓reduceIte]
        exact (hGlue_m1 x (by linarith [not_le.mp hle]) hx.le).symm
  have hΦraw_eq_hi : ∀ z : Euc4, r_mid_1 - Δ_C / 4 < ‖euc4SndCLM z‖ →
      Φ_raw =ᶠ[𝓝 z] Φ_AB := fun z hz =>
    Filter.eventually_of_mem ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).mem_nhds hz) fun x hx => by
      by_cases hle : ‖euc4SndCLM x‖ ≤ r_mid_1
      · simp only [Φ_raw, hle, ↓reduceIte]
        exact hGlue_m1 x hx.le (by linarith)
      · simp only [Φ_raw, hle, ↓reduceIte]
  have hΦAB_cd : ContDiffOn ℝ ∞ Φ_AB {z : Euc4 | ‖euc4SndCLM z‖ < 1 + 2 * ε_0} := by
    have hmem : ∀ z ∈ {z : Euc4 | ‖euc4SndCLM z‖ < 1 + 2 * ε_0}, euc4SndCLM z ∈ U_vA := fun z hz =>
      mem_ball_zero_iff.mpr hz
    have hc1 := hcA_cd.comp euc4SndCLM.contDiff.contDiffOn hmem
    have hB1 := (hBA_cd.comp euc4SndCLM.contDiff.contDiffOn hmem).clm_apply euc4FstCLM.contDiff.contDiffOn
    have hψ1 := hψ_cd.comp euc4SndCLM.contDiff.contDiffOn hmem
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn ((hc1.add hB1).prodMk hψ1)
  have hΦraw_cd : ContDiffOn ℝ ∞ Φ_raw U_raw := fun z hz => by
    rcases hz with ⟨hlo, hUC⟩ | ⟨hhi, hlt⟩
    · have h1 := (hΨC_cd.contDiffAt (hUC_open.mem_nhds hUC)).comp z L_ξ.contDiff.contDiffAt
      exact (h1.congr_of_eventuallyEq (hΦraw_eq_lo z hlo)).contDiffWithinAt
    · have h1 := hΦAB_cd.contDiffAt ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).mem_nhds hlt)
      exact (h1.congr_of_eventuallyEq (hΦraw_eq_hi z hhi)).contDiffWithinAt
  have hBox_Uraw : childBAnnProdBox (0 : Euc 2) 1 R_out ⊆ U_raw := by
    rintro _ ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
    by_cases hle : ‖v‖ ≤ r_mid_1
    · left; refine ⟨by change ‖euc4SndCLM (euc2ProdToEuc4 (w, v))‖ < _; rw [childBAnn_euc4Snd_mk]; linarith, ?_⟩
      change L_ξ (euc2ProdToEuc4 (w, v)) ∈ U_C
      rw [hLξ_apply]
      apply hBox_UC
      refine ⟨(δ_tor • L_end w, v), ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
      exact mul_le_of_le_one_right hδtor0.le (mem_closedBall_zero_iff.mp hw)
    · right
      change r_mid_1 - Δ_C / 4 < ‖euc4SndCLM (euc2ProdToEuc4 (w, v))‖ ∧
        ‖euc4SndCLM (euc2ProdToEuc4 (w, v))‖ < 1 + 2 * ε_0
      rw [childBAnn_euc4Snd_mk]
      exact ⟨by linarith [not_le.mp hle], by linarith [mem_closedBall_zero_iff.mp hv]⟩
  have hΦraw_bij : ∀ z ∈ childBAnnProdBox (0 : Euc 2) 1 R_out, Function.Bijective (fderiv ℝ Φ_raw z) := by
    rintro _ ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
    by_cases hle : ‖v‖ ≤ r_mid_1
    · rw [(hΦraw_eq_lo _ (by rw [childBAnn_euc4Snd_mk]; linarith)).fderiv_eq]
      have hLmem : L_ξ (euc2ProdToEuc4 (w, v)) ∈ U_C := by
        rw [hLξ_apply]; apply hBox_UC
        refine ⟨(δ_tor • L_end w, v), ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
        exact mul_le_of_le_one_right hδtor0.le (mem_closedBall_zero_iff.mp hw)
      have hΨd := ((hΨC_cd.contDiffAt (hUC_open.mem_nhds hLmem)).differentiableAt (by simp)).hasFDerivAt
      change Function.Bijective (fderiv ℝ (Ψ_C ∘ L_ξ) (euc2ProdToEuc4 (w, v)))
      rw [(hΨd.comp _ L_ξ.hasFDerivAt).fderiv]
      exact (hΨC_bij _ hLmem).comp hLξ_bij
    · rw [(hΦraw_eq_hi _ (by rw [childBAnn_euc4Snd_mk]; linarith [not_le.mp hle])).fderiv_eq]
      have hvU : v ∈ U_vA := mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv])
      exact childBWire_blockTriangular4D_bij
        ((hcA_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hvU)).differentiableAt (by simp))
        ((hBA_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hvU)).differentiableAt (by simp))
        ((hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hvU)).differentiableAt (by simp))
        (hBA_bij v hv) (hψ_bij_all v hv)
  have hΦraw_inj : Set.InjOn Φ_raw (childBAnnProdBox (0 : Euc 2) 1 R_out ∩ {z : Euc4 | r_end ≤ ‖euc4SndCLM z‖}) := by
    rintro _ ⟨⟨⟨w₁, v₁⟩, ⟨hw₁, hv₁⟩, rfl⟩, hr₁⟩ _ ⟨⟨⟨w₂, v₂⟩, ⟨hw₂, hv₂⟩, rfl⟩, hr₂⟩ hEq
    change r_end ≤ ‖euc4SndCLM (euc2ProdToEuc4 (w₁, v₁))‖ at hr₁
    change r_end ≤ ‖euc4SndCLM (euc2ProdToEuc4 (w₂, v₂))‖ at hr₂
    rw [childBAnn_euc4Snd_mk] at hr₁ hr₂
    have hLbox : ∀ w v : Euc 2, w ∈ Metric.closedBall (0 : Euc 2) 1 → ‖v‖ ≤ r_mid_1 →
        L_ξ (euc2ProdToEuc4 (w, v)) ∈ childBAnnProdBox (0 : Euc 2) δ_tor r_mid_1 := fun w v hw hv => by
      rw [hLξ_apply]
      refine ⟨(δ_tor • L_end w, v), ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
      exact mul_le_of_le_one_right hδtor0.le (mem_closedBall_zero_iff.mp hw)
    have hCross : ∀ (wa va wb vb : Euc 2), wa ∈ Metric.closedBall (0 : Euc 2) 1 →
        wb ∈ Metric.closedBall (0 : Euc 2) 1 → r_end ≤ ‖va‖ → ‖va‖ ≤ r_mid_1 →
        r_mid_1 < ‖vb‖ → vb ∈ Metric.closedBall (0 : Euc 2) R_out →
        Ψ_C (L_ξ (euc2ProdToEuc4 (wa, va))) ≠ Φ_AB (euc2ProdToEuc4 (wb, vb)) := by
      intro wa va wb vb hwa _ _ hva_le hvb_gt hvb_R hcontra
      have hSnd := congrArg euc4SndCLM hcontra
      rw [hLξ_apply] at hSnd
      dsimp only [Φ_AB] at hSnd
      rw [childBAnn_euc4Snd_mk, childBAnn_euc4Snd_mk] at hSnd
      have hξa : δ_tor • L_end wa ∈ Metric.closedBall (0 : Euc 2) δ_tor := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
        exact mul_le_of_le_one_right hδtor0.le (mem_closedBall_zero_iff.mp hwa)
      have hErrC := (hΨC_err _ hξa _ (mem_closedBall_zero_iff.mpr hva_le)).2
      by_cases hvb_mid : ‖vb‖ ≤ r_mid
      · have hψa : ψ va = euc4SndCLM (T (euc2ProdToEuc4 (q_ex, va))) := hψ_lo va (by linarith)
        by_cases hva_hi : r_mid_1 - Δ_C / 4 ≤ ‖va‖
        · rw [hΨC_hi _ _ hva_hi, childBAnn_euc4Snd_mk, ← hψa] at hSnd
          have hv_eq := hψ_inj_all (mem_closedBall_zero_iff.mpr (by linarith)) hvb_R hSnd
          rw [hv_eq] at hva_le; linarith
        · have hbi := hψ_bilip vb (mem_closedBall_zero_iff.mpr hvb_mid) va (mem_closedBall_zero_iff.mpr (by linarith))
          have hnorm_sub : Δ_C / 4 < ‖vb - va‖ := by
            have := norm_sub_norm_le vb va; linarith [not_le.mp hva_hi]
          rw [← hSnd, hψa] at hbi
          linarith only [hbi, hnorm_sub, hErrC, hMTδ_C]
      · have hψb : ψ vb = vb := hψ_hi vb (by linarith [not_le.mp hvb_mid])
        have hT2 : ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex, va))) - va‖ ≤ Δ_B / 16 := by
          have h1 := (hDeriv_bd va (mem_closedBall_zero_iff.mpr (by linarith))).2.2
          have hmax : max 0 (‖va‖ - 1) ≤ r_mid - 1 := max_le (by linarith) (by linarith)
          have hsq : (max 0 (‖va‖ - 1)) ^ 2 ≤ (r_mid - 1) ^ 2 := by
            nlinarith only [hmax, le_max_left (0 : ℝ) (‖va‖ - 1)]
          exact (h1.trans (by gcongr)).trans hErr_B
        have hnorm_b : ‖vb‖ ≤ r_mid_1 + Δ_B / 16 + Δ_B / 8 := by
          rw [← hψb, ← hSnd]
          have h1 := norm_add_le (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, va))))
            (euc4SndCLM (Ψ_C (euc2ProdToEuc4 (δ_tor • L_end wa, va))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, va))))
          rw [add_sub_cancel] at h1
          have h2 := norm_add_le va (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, va))) - va)
          rw [add_sub_cancel] at h2
          linarith only [h1, h2, hT2, hErrC, hMTδ_B, hva_le]
        linarith [not_le.mp hvb_mid]
    dsimp only [Φ_raw] at hEq
    rw [childBAnn_euc4Snd_mk, childBAnn_euc4Snd_mk] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact hLξ_bij.1 (hΨC_inj (hLbox w₁ v₁ hw₁ h1) (hLbox w₂ v₂ hw₂ h2) hEq)
    · exact (hCross w₁ v₁ w₂ v₂ hw₁ hw₂ hr₁ h1 (not_le.mp h2) hv₂ hEq).elim
    · exact (hCross w₂ v₂ w₁ v₁ hw₂ hw₁ hr₂ h2 (not_le.mp h1) hv₁ hEq.symm).elim
    · have hSnd : ψ v₁ = ψ v₂ := by simpa [Φ_AB, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEq
      have hv_eq : v₁ = v₂ := hψ_inj_all hv₁ hv₂ hSnd
      subst hv_eq
      have hFst : c_A v₁ + B_A v₁ w₁ = c_A v₁ + B_A v₁ w₂ := by
        simpa [Φ_AB, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk] using congrArg euc4FstCLM hEq
      have hw_eq : w₁ = w₂ := (hBA_bij v₁ hv₁).1 (add_left_cancel hFst)
      rw [hw_eq]
  -- 5. Precompose with `ρ` (radial reversal + `(u, w) ↦ (w, ρ u)`) to get `Cdx25B2RegularAnnulus Euc4`:
  let U_raw_bij : Set Euc4 := U_raw ∩ {z : Euc4 | Function.Bijective (fderiv ℝ Φ_raw z)}
  have hUraw_bij_open : IsOpen U_raw_bij := childBAnn_isOpen_bij_fderiv4D hUraw_open hΦraw_cd
  have hBox_Uraw_bij : childBAnnProdBox (0 : Euc 2) 1 R_out ⊆ U_raw_bij := fun z hz => ⟨hBox_Uraw hz, hΦraw_bij z hz⟩
  have hRad := childBWire_radialReverse2D_regular (r_end := r_end) (R_out := R_out) (by linarith) (by linarith)
  obtain ⟨hUρ_open, hUρ_sub, hρ_cd, hρ_bij, hρ_inj, hρ_norm⟩ := hRad
  let r_of : ℝ → ℝ := fun s => R_out - 2 * (R_out - r_end) * (s - 1)
  let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
  let U_ρ : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
  let swapρ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4SndCLM z, ρ (euc4FstCLM z))
  let U_swap : Set Euc4 := euc4FstCLM ⁻¹' U_ρ
  have hUswap_open : IsOpen U_swap := hUρ_open.preimage euc4FstCLM.continuous
  have hswap_cd : ContDiffOn ℝ ∞ swapρ U_swap :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (euc4SndCLM.contDiff.contDiffOn.prodMk (hρ_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz))
  have hswap_bij : ∀ z ∈ U_swap, Function.Bijective (fderiv ℝ swapρ z) := fun z hz => by
    suffices hinj : Function.Injective (fderiv ℝ swapρ z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hρd := ((hρ_cd.contDiffAt (hUρ_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt swapρ
        (euc2ProdToEuc4CLM.comp (euc4SndCLM.prod ((fderiv ℝ ρ (euc4FstCLM z)).comp euc4FstCLM))) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z (euc4SndCLM.hasFDerivAt.prodMk (hρd.comp z euc4FstCLM.hasFDerivAt))
    rw [hd.fderiv, injective_iff_map_eq_zero]; intro h hh
    have h1 := congrArg euc4FstCLM hh; have h2 := congrArg euc4SndCLM hh
    rw [map_zero] at h1 h2
    have h1' : euc4SndCLM h = 0 := by
      change euc4FstCLM (euc2ProdToEuc4 (euc4SndCLM h, fderiv ℝ ρ (euc4FstCLM z) (euc4FstCLM h))) = 0 at h1
      rwa [childBAnn_euc4Fst_mk] at h1
    have h2' : fderiv ℝ ρ (euc4FstCLM z) (euc4FstCLM h) = 0 := by
      change euc4SndCLM (euc2ProdToEuc4 (euc4SndCLM h, fderiv ℝ ρ (euc4FstCLM z) (euc4FstCLM h))) = 0 at h2
      rwa [childBAnn_euc4Snd_mk] at h2
    have h2'' : euc4FstCLM h = 0 := (injective_iff_map_eq_zero _).mp (hρ_bij _ hz).1 _ h2'
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = 0
    rw [h2'', h1']; exact map_zero euc2ProdToEuc4CLM
  have hAnn_swap : ∀ z ∈ cdx25B_annulus, swapρ z ∈ U_raw_bij ∧
      swapρ z ∈ childBAnnProdBox (0 : Euc 2) 1 R_out ∩ {x : Euc4 | r_end ≤ ‖euc4SndCLM x‖} := by
    intro z hz
    have hnu1 : 1 ≤ ‖(euc4ToEuc2Prod z).1‖ := hz.1
    have hnu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 := hz.2.1
    have hnw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := hz.2.2
    have hnr : ‖ρ (euc4FstCLM z)‖ = r_of ‖(euc4ToEuc2Prod z).1‖ := hρ_norm _ hnu1 hnu2
    have hro_lo : r_end ≤ r_of ‖(euc4ToEuc2Prod z).1‖ := by dsimp only [r_of]; nlinarith only [hnu2, hrend, hrm1, hrm, hRout]
    have hro_hi : r_of ‖(euc4ToEuc2Prod z).1‖ ≤ R_out := by dsimp only [r_of]; nlinarith only [hnu1, hrend, hrm1, hrm, hRout]
    have hbox : swapρ z ∈ childBAnnProdBox (0 : Euc 2) 1 R_out :=
      ⟨(euc4SndCLM z, ρ (euc4FstCLM z)),
        ⟨mem_closedBall_zero_iff.mpr hnw, mem_closedBall_zero_iff.mpr (by rw [hnr]; exact hro_hi)⟩, rfl⟩
    exact ⟨hBox_Uraw_bij hbox, hbox, by
      change r_end ≤ ‖euc4SndCLM (euc2ProdToEuc4 (euc4SndCLM z, ρ (euc4FstCLM z)))‖
      rw [childBAnn_euc4Snd_mk, hnr]; exact hro_lo⟩
  let U_4 : Set Euc4 := U_swap ∩ swapρ ⁻¹' U_raw_bij
  have hU4_open : IsOpen U_4 := hswap_cd.continuousOn.isOpen_inter_preimage hUswap_open hUraw_bij_open
  have hAnn_U4 : cdx25B_annulus ⊆ U_4 := fun z hz => ⟨hUρ_sub ⟨hz.1, hz.2.1⟩, (hAnn_swap z hz).1⟩
  have hΦ_cd : ContDiffOn ℝ ∞ (Φ_raw ∘ swapρ) U_4 :=
    (hΦraw_cd.mono inter_subset_left).comp (hswap_cd.mono inter_subset_left) (fun _ hz => hz.2)
  have hΦ_bij : ∀ z ∈ U_4, Function.Bijective (fderiv ℝ (Φ_raw ∘ swapρ) z) := fun z hz => by
    have h1 := ((hΦraw_cd.mono inter_subset_left).contDiffAt (hUraw_bij_open.mem_nhds hz.2)).differentiableAt (by simp)
    have h2 := (hswap_cd.contDiffAt (hUswap_open.mem_nhds hz.1)).differentiableAt (by simp)
    rw [(h1.hasFDerivAt.comp z h2.hasFDerivAt).fderiv]
    exact hz.2.2.comp (hswap_bij z hz.1)
  have hΦ_inj : Set.InjOn (Φ_raw ∘ swapρ) cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hs := hΦraw_inj (hAnn_swap z₁ hz₁).2 (hAnn_swap z₂ hz₂).2 hEq
    have hw_eq : euc4SndCLM z₁ = euc4SndCLM z₂ := by
      simpa [swapρ, childBAnn_euc4Fst_mk] using congrArg euc4FstCLM hs
    have hρ_eq : ρ (euc4FstCLM z₁) = ρ (euc4FstCLM z₂) := by
      simpa [swapρ, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hs
    have hu_eq : euc4FstCLM z₁ = euc4FstCLM z₂ := hρ_inj ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩ hρ_eq
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    change euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) = euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂)
    rw [hu_eq, hw_eq]
  let C : Cdx25B2RegularAnnulus Euc4 := {
    U := U_4, F := Φ_raw ∘ swapρ, hU := hU4_open, hSub := hAnn_U4,
    hcd := hΦ_cd.contMDiffOn, hbij := fun z hz => by simpa using hΦ_bij z hz, hinj := hΦ_inj }
  refine ⟨C, ?_, ?_, ?_⟩
  · -- Inner boundary (`‖u‖ = 1`):
    intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hρ1 : ρ q.1.1.1 = R_out • q.1.1.1 := by dsimp only [ρ, r_of]; rw [hu1]; simp
    have hsw : swapρ (handleToEuc4 q.1) = euc2ProdToEuc4 (q.1.2.1, R_out • q.1.1.1) := by
      dsimp only [swapρ, handleToEuc4]; rw [childBAnn_euc4Snd_mk, childBAnn_euc4Fst_mk, hρ1]
    change Φ_raw (swapρ (handleToEuc4 q.1)) = _
    rw [hsw]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk]
    have hnr : ‖R_out • (q.1.1 : Euc 2)‖ = R_out := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have hnot1 : ¬ ‖R_out • (q.1.1 : Euc 2)‖ ≤ r_mid_1 := by rw [hnr]; linarith
    simp only [hnot1, ↓reduceIte]
    dsimp only [Φ_AB]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
    have hs1 : s_1 (R_out • q.1.1.1) = 1 := hs1_1 _ (by rw [hnr]; linarith)
    have hs2_0 : s_2 (R_out • q.1.1.1) = 0 := hs2.2.2.2.1 _ (by rw [hnr]; dsimp only [r_a2]; linarith [hΔA_le])
    have hs3_0 : s_3 (R_out • q.1.1.1) = 0 := hs3.2.2.2.1 _ (by rw [hnr]; dsimp only [r_a1]; linarith [hΔA_le])
    have hge : r_a1 ≤ ‖R_out • (q.1.1 : Euc 2)‖ := by rw [hnr]; dsimp only [r_a1]; linarith [hΔA_le]
    have hρv : ρ_A (R_out • q.1.1.1) = δ_out := by dsimp only [ρ_A]; rw [hs1, hs3_0]; ring
    have hcv : c_A (R_out • q.1.1.1) = a_exit := by dsimp only [c_A]; rw [hs3_0]; simp
    have hBv : B_A (R_out • q.1.1.1) q.1.2.1 = δ_out • tgReflY2D flipW q.1.2.1 := by
      dsimp only [B_A]; simp only [hge, ↓reduceIte, hρv, hs2_0, hγ_0 0 le_rfl]; simp
    rw [hcv, hBv, hψ_hi _ (by rw [hnr]; linarith)]
  · -- Outer boundary (`‖u‖ = 3/2`):
    intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hnu : ‖(3 / 2 : ℝ) • (q.1.1 : Euc 2)‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have hρ32 : ρ ((3 / 2 : ℝ) • q.1.1.1) = r_end • q.1.1.1 := by
      dsimp only [ρ, r_of]; rw [hnu, smul_smul]; congr 1; ring
    have hsw : swapρ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 (q.1.2.1, r_end • q.1.1.1) := by
      dsimp only [swapρ]; rw [childBAnn_euc4Snd_mk, childBAnn_euc4Fst_mk, hρ32]
    change Φ_raw (swapρ _) = _
    rw [hsw]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk]
    have hnr : ‖r_end • (q.1.1 : Euc 2)‖ = r_end := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have hle_end : ‖r_end • (q.1.1 : Euc 2)‖ ≤ r_mid_1 := by rw [hnr]; linarith
    simp only [hle_end, ↓reduceIte]
    rw [hLξ_apply, hΨC_lo _ _ (by rw [hnr]; linarith)]
  · -- Pointwise bounds on `cdx25B_annulus`:
    intro z hz r_z v_z p
    have hnu1 : 1 ≤ ‖(euc4ToEuc2Prod z).1‖ := hz.1
    have hnu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 := hz.2.1
    have hnw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := hz.2.2
    have hv_eq : ρ (euc4FstCLM z) = v_z := rfl
    have hnv : ‖v_z‖ = r_z := hρ_norm _ hnu1 hnu2
    have hrz_lo : r_end ≤ r_z := by dsimp only [r_z]; nlinarith only [hnu2, hrend, hrm1, hrm, hRout]
    have hrz_hi : r_z ≤ R_out := by dsimp only [r_z]; nlinarith only [hnu1, hrend, hrm1, hrm, hRout]
    have hsw : swapρ z = euc2ProdToEuc4 (euc4SndCLM z, v_z) := rfl
    have hCz : C.F z = Φ_raw (euc2ProdToEuc4 (euc4SndCLM z, v_z)) := rfl
    have hξw : δ_tor • L_end (euc4SndCLM z) ∈ Metric.closedBall (0 : Euc 2) δ_tor := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
      exact mul_le_of_le_one_right hδtor0.le hnw
    have hAT_bd : ∀ x : Euc 2, ‖x‖ ≤ R_out → ‖A_T x (δ_tor • L_end (euc4SndCLM z))‖ ≤ M_T * δ_tor := fun x hx => by
      have hxb : euc2ProdToEuc4 (q_ex, x) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
        ⟨(q_ex, x), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
          mem_closedBall_zero_iff.mpr (hx.trans hRout_le)⟩, rfl⟩
      exact (ContinuousLinearMap.le_opNorm (A_T x) _).trans
        (mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (hBox_est _ hxb).2.2.1)
          (mem_closedBall_zero_iff.mp hξw) (norm_nonneg _) hMT0.le)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `‖p.2‖ ≤ R_out`:
      by_cases hle1 : r_z ≤ r_mid_1
      · have hp2 : p.2 = euc4SndCLM (Ψ_C (euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), v_z))) := by
          dsimp only [p]; rw [hCz]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk, hnv]
          simp only [hle1, ↓reduceIte]; rw [hLξ_apply]; rfl
        rw [hp2]
        have hErrC := (hΨC_err _ hξw _ (mem_closedBall_zero_iff.mpr (by rw [hnv]; exact hle1))).2
        have hT2 : ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - v_z‖ ≤ Δ_B / 16 := by
          have h1 := (hDeriv_bd v_z (mem_closedBall_zero_iff.mpr (by rw [hnv]; linarith))).2.2
          have hmax : max 0 (‖v_z‖ - 1) ≤ r_mid - 1 := max_le (by linarith) (by rw [hnv]; linarith)
          have hsq : (max 0 (‖v_z‖ - 1)) ^ 2 ≤ (r_mid - 1) ^ 2 := by
            nlinarith only [hmax, le_max_left (0 : ℝ) (‖v_z‖ - 1)]
          exact (h1.trans (by gcongr)).trans hErr_B
        have h1 := norm_add_le (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))))
          (euc4SndCLM (Ψ_C (euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), v_z))) -
            euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))))
        rw [add_sub_cancel] at h1
        have h2 := norm_add_le v_z (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - v_z)
        rw [add_sub_cancel] at h2
        have hΔB_eq : Δ_B = r_mid - r_mid_1 := rfl
        linarith only [h1, h2, hT2, hErrC, hMTδ_B, hnv, hle1, hRout, hΔB_eq, hrm]
      · have hp2 : p.2 = ψ v_z := by
          dsimp only [p]; rw [hCz]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk, hnv]; simp only [hle1, ↓reduceIte]
          dsimp only [Φ_AB]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, childBAnn_euc4Snd_mk]
        rw [hp2]
        by_cases hhi : r_mid - Δ_B / 4 ≤ r_z
        · rw [hψ_hi v_z (by rw [hnv]; exact hhi), hnv]; exact hrz_hi
        · have h1 := norm_add_le v_z (ψ v_z - v_z)
          rw [add_sub_cancel] at h1
          have h2 := (hψ_err v_z (mem_closedBall_zero_iff.mpr (by rw [hnv]; linarith [not_le.mp hhi]))).trans hErr_B
          have hΔB_eq : Δ_B = r_mid - r_mid_1 := rfl
          linarith only [h1, h2, hnv, not_le.mp hhi, hRout, hΔB_eq, hrm]
    · -- `r_mid + Δ_A ≤ r_z`:
      intro hge
      have hgt1 : ¬ (r_z ≤ r_mid_1) := by linarith
      have hp_eq : p = (c_A v_z + B_A v_z (euc4SndCLM z), ψ v_z) := by
        dsimp only [p]; rw [hCz]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk, hnv]; simp only [hgt1, ↓reduceIte]
        dsimp only [Φ_AB]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs3_0 : s_3 v_z = 0 := hs3.2.2.2.1 v_z (by rw [hnv]; dsimp only [r_a1]; linarith)
      have hc : c_A v_z = a_exit := by dsimp only [c_A]; rw [hs3_0]; simp
      have hge1 : r_a1 ≤ ‖v_z‖ := by rw [hnv]; dsimp only [r_a1]; linarith
      have hψv : ψ v_z = v_z := hψ_hi v_z (by rw [hnv]; linarith)
      rw [hp_eq, hc, hψv]
      refine ⟨mem_closedBall.mpr ?_, rfl⟩
      rw [dist_eq_norm, add_sub_cancel_left]
      dsimp only [B_A]; simp only [hge1, ↓reduceIte]
      have hρle : ρ_A v_z ≤ δ_out := by dsimp only [ρ_A]; rw [hs3_0]; nlinarith only [hδgl_out, (hs1_01 v_z).2]
      by_cases hge2 : r_a2 - Δ_A / 4 ≤ r_z
      · have hs2_0 : s_2 v_z = 0 := hs2.2.2.2.1 v_z (by rw [hnv]; exact hge2)
        rw [hs2_0, hγ_0 0 le_rfl]
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg (hρA_pos v_z).le, tgReflY2D_norm]
        exact (mul_le_of_le_one_right (hρA_pos v_z).le hnw).trans hρle
      · have hs1_0' : s_1 v_z = 0 := hs1_0 v_z (by rw [hnv]; linarith [not_le.mp hge2])
        have hρgl : ρ_A v_z = δ_gl := by dsimp only [ρ_A]; rw [hs1_0', hs3_0]; ring
        rw [hρgl, smul_apply, norm_smul, Real.norm_of_nonneg hδgl0.le]
        have hγv : ‖((γ_GL (s_2 v_z)).comp (tgReflY2D flipW)) (euc4SndCLM z)‖ ≤ C_GL := by
          simp only [ContinuousLinearMap.comp_apply]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (by rw [tgReflY2D_norm]; exact (mul_le_of_le_one_right (norm_nonneg _) hnw).trans (hγ_bd _))
        exact (mul_le_mul_of_nonneg_left hγv hδgl0.le).trans hδgl_CGL
    · -- `r_mid ≤ r_z ≤ r_mid + Δ_A`:
      intro hlo hhi
      have hgt1 : ¬ (r_z ≤ r_mid_1) := by linarith
      have hp_eq : p = (c_A v_z + B_A v_z (euc4SndCLM z), ψ v_z) := by
        dsimp only [p]; rw [hCz]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk, hnv]; simp only [hgt1, ↓reduceIte]
        dsimp only [Φ_AB]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hp_eq, hψ_hi v_z (by rw [hnv]; linarith)]
      refine ⟨⟨c_A v_z, ⟨1 - s_3 v_z, s_3 v_z, by linarith [(hs3.2.1 v_z).2], (hs3.2.1 v_z).1, by ring, rfl⟩, ?_⟩, rfl⟩
      rw [add_sub_cancel_left]
      have hs1_0' : s_1 v_z = 0 := hs1_0 v_z (by rw [hnv]; dsimp only [r_a2]; linarith)
      have hρle : ρ_A v_z ≤ δ_tor := by dsimp only [ρ_A]; rw [hs1_0']; nlinarith only [hδgl_tor, (hs3.2.1 v_z).2]
      by_cases hlt : ‖v_z‖ < r_a1
      · dsimp only [B_A]; simp only [not_le.mpr hlt, ↓reduceIte]
        have hscale : ‖s_3 v_z • v_z‖ ≤ R_out := by
          rw [norm_smul, Real.norm_of_nonneg (hs3.2.1 v_z).1, hnv]
          exact (mul_le_of_le_one_left (by linarith) (hs3.2.1 v_z).2).trans hrz_hi
        have h1 : ‖(ρ_A v_z • ((A_T (s_3 v_z • v_z)).comp L_end)) (euc4SndCLM z)‖ =
            (ρ_A v_z / δ_tor) * ‖A_T (s_3 v_z • v_z) (δ_tor • L_end (euc4SndCLM z))‖ := by
          simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, norm_smul,
            Real.norm_of_nonneg (hρA_pos v_z).le, Real.norm_of_nonneg hδtor0.le]
          field_simp [hδtor0.ne']
        rw [h1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hδtor0).mpr hρle)).trans (hAT_bd _ hscale)
      · have heq : ‖v_z‖ = r_a1 := le_antisymm (by rw [hnv]; exact hhi) (not_lt.mp hlt)
        have hB := hBA_match v_z (by linarith) (by linarith)
        dsimp only [B_A]; simp only [not_lt.mp hlt, ↓reduceIte]; rw [hB, hs3.2.2.2.1 v_z (by linarith), zero_smul]
        have h1 : ‖(ρ_A v_z • ((A_T 0).comp L_end)) (euc4SndCLM z)‖ =
            (ρ_A v_z / δ_tor) * ‖A_T 0 (δ_tor • L_end (euc4SndCLM z))‖ := by
          simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, norm_smul,
            Real.norm_of_nonneg (hρA_pos v_z).le, Real.norm_of_nonneg hδtor0.le]
          field_simp [hδtor0.ne']
        rw [h1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hδtor0).mpr hρle)).trans
          (hAT_bd 0 (by rw [norm_zero]; linarith))
    · -- `r_z ≤ r_mid`:
      intro hle_mid
      by_cases hle1 : r_z ≤ r_mid_1
      · have hp_eq : p = euc4ToEuc2Prod (Ψ_C (euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), v_z))) := by
          dsimp only [p]; rw [hCz]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk, hnv]
          simp only [hle1, ↓reduceIte]; rw [hLξ_apply]
        rw [hp_eq]
        have hErr := hΨC_err _ hξw _ (mem_closedBall_zero_iff.mpr (by rw [hnv]; exact hle1))
        refine ⟨hErr.1, ?_⟩
        have hT2 := (hDeriv_bd v_z (mem_closedBall_zero_iff.mpr (by rw [hnv]; linarith))).2.2
        have hmax : max 0 (‖v_z‖ - 1) ≤ r_mid - 1 := max_le (by linarith) (by rw [hnv]; linarith)
        have hsq : (max 0 (‖v_z‖ - 1)) ^ 2 ≤ (r_mid - 1) ^ 2 := by
          nlinarith only [hmax, le_max_left (0 : ℝ) (‖v_z‖ - 1)]
        have htri := norm_add_le
          (euc4SndCLM (Ψ_C (euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), v_z))) -
            euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))))
          (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - v_z)
        rw [sub_add_sub_cancel] at htri
        have hT2' : ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - v_z‖ ≤
            2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) := hT2.trans (by gcongr)
        change ‖euc4SndCLM (Ψ_C (euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), v_z))) - v_z‖ ≤ _
        linarith only [htri, hErr.2, hT2']
      · have hp_eq : p = (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) + A_T v_z (δ_tor • L_end (euc4SndCLM z)), ψ v_z) := by
          dsimp only [p]; rw [hCz]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk, hnv]; simp only [hle1, ↓reduceIte]
          rw [hΦAB_on_mid _ _ (by rw [hnv]; linarith), euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hp_eq]
        refine ⟨by dsimp only; rw [add_sub_cancel_left]; nlinarith only [hAT_bd v_z (by rw [hnv]; exact hrz_hi), hMT0, hδtor0], ?_⟩
        dsimp only
        have hψe := hψ_err v_z (mem_closedBall_zero_iff.mpr (by rw [hnv]; exact hle_mid))
        nlinarith only [hψe, hMT0, hδtor0]
    · -- `r_z ≤ r_end + Δ_C / 4`:
      intro hlo
      have hle_m1 : r_z ≤ r_mid_1 := by linarith
      rw [hCz]; dsimp only [Φ_raw]; rw [childBAnn_euc4Snd_mk, hnv]; simp only [hle_m1, ↓reduceIte]
      rw [hLξ_apply]; exact hΨC_lo _ _ (by rw [hnv]; exact hlo)

end SeamBridgeModel

#print axioms childBWire_radialReverse2D_regular
#print axioms childBWire_blockTriangular4D_bij
#print axioms childBWire_seamBridge_regularAnnulus4D

end Poincare4DModern.Core
