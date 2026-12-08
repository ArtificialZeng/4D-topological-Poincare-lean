import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A1_SeamBlendAndTaylor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A0_TurnPrimitives4D

/-! Pure Euclidean 4D Phase-A seam-bridge model:
connects `(a_exit + δ_out • tgReflY2D flipW w, R_out • u)` at `‖u‖ = 1`
smoothly, regularly, and injectively to
`(T₁(q_ex, r_mid • u) + δ_tor • A_T(r_mid • u) (L_end w), r_mid • u)` at `‖u‖ = 3/2`,
keeping `r_mid ≤ ‖p.2‖ ≤ R_out`, strict inequalities on the open endpoints,
and `p.1` inside `closedBall a_exit δ_out` or an `M_T * δ_tor`-neighborhood
of `segment ℝ a_exit (T₁(q_ex, p.2))`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Smooth radial reversal `u ↦ ((r_hi - 2 (r_hi - r_lo) (‖u‖ - 1)) / ‖u‖) • u` on `Euc 2`. -/
lemma cdx25B_radialReverse2D_regular {r_lo r_hi : ℝ} (hrlo : 0 < r_lo) (hlt : r_lo < r_hi) :
    let r_of : ℝ → ℝ := fun s => r_hi - 2 * (r_hi - r_lo) * (s - 1)
    let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
    let U : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
    IsOpen U ∧
    {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U ∧
    ContDiffOn ℝ ∞ ρ U ∧
    (∀ u ∈ U, Function.Bijective (fderiv ℝ ρ u)) ∧
    Set.InjOn ρ {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ∧
    (∀ u : Euc 2, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 / 2 → ‖ρ u‖ = r_of ‖u‖) := by
  intro r_of ρ U
  have hslope : 0 < 2 * (r_hi - r_lo) := by linarith
  have hr_cont : Continuous (fun u : Euc 2 => r_of ‖u‖) :=
    continuous_const.sub (continuous_const.mul (continuous_norm.sub continuous_const))
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const hr_cont)
  have hU_sub : {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U := fun u hu =>
    ⟨by linarith [hu.1], by dsimp only [r_of]; nlinarith [hu.1, hu.2, hrlo, hlt]⟩
  have hρ_cd : ContDiffOn ℝ ∞ ρ U := fun u hu => by
    have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; linarith [hu.1]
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
        (((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u) u := by
      have hr_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖) ((-(2 * (r_hi - r_lo)) * ‖u‖⁻¹) • innerSL ℝ u) u :=
        ((hasFDerivAt_const r_hi u).sub ((hnd.sub_const 1).const_mul (2 * (r_hi - r_lo)))).congr_fderiv
          (by ext h; simp [smul_apply]; ring)
      refine (hr_d.div hnd hu_pos.ne').congr_fderiv ?_
      ext h; simp only [smul_apply, sub_apply, smul_eq_mul, innerSL_apply_apply]
      field_simp [hu_pos.ne']; ring
    have hρ_d : HasFDerivAt ρ ((r_of ‖u‖ / ‖u‖) • ContinuousLinearMap.id ℝ (Euc 2) +
        ((((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u).smulRight u)) u :=
      (hcoeff_d.smul (hasFDerivAt_id u)).congr_fderiv (by ext h; simp [add_comm])
    rw [injective_iff_map_eq_zero]; intro h hh
    rw [hρ_d.fderiv] at hh
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul] at hh
    have hinn : inner ℝ u ((r_of ‖u‖ / ‖u‖) • h +
        ((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / ‖u‖ ^ 2 * ‖u‖⁻¹ * inner ℝ u h) • u) = 0 := by
      rw [hh, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
    have hsimpl : (r_of ‖u‖ / ‖u‖) * inner ℝ u h +
        ((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / ‖u‖ ^ 2 * ‖u‖⁻¹ * inner ℝ u h) * ‖u‖ ^ 2 =
        (-(2 * (r_hi - r_lo))) * inner ℝ u h := by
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
    have hn : r_of ‖u₁‖ = r_of ‖u₂‖ := by rw [← hnorm_eq u₁ hu₁.1 hu₁.2, ← hnorm_eq u₂ hu₂.1 hu₂.2, hEq]
    have hnu : ‖u₁‖ = ‖u₂‖ := by dsimp only [r_of] at hn; nlinarith [hn, hslope]
    dsimp only [ρ] at hEq; rw [hnu] at hEq
    exact smul_right_injective (Euc 2) (div_pos (hU_sub hu₂).2 (by linarith [hu₂.1])).ne' hEq
  exact ⟨hU_open, hU_sub, hρ_cd, hρ_bij, hρ_inj, hnorm_eq⟩

/-- Block-triangular 4D map `(w, v) ↦ (c(v) + B(v) w, v)` has bijective `fderiv` where `B(v)` is bijective. -/
lemma cdx25B_affineFiber4D_bij {c : Euc 2 → Euc 2} {B : Euc 2 → (Euc 2 →L[ℝ] Euc 2)}
    {w v : Euc 2} (hc : DifferentiableAt ℝ c v) (hB : DifferentiableAt ℝ B v)
    (hB_bij : Function.Bijective (B v)) :
    Function.Bijective (fderiv ℝ
      (fun z : Euc4 => euc2ProdToEuc4 (c (euc4SndCLM z) + B (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z))
      (euc2ProdToEuc4 (w, v))) := by
  let F : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (c (euc4SndCLM z) + B (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z)
  suffices hinj : Function.Injective (fderiv ℝ F (euc2ProdToEuc4 (w, v))) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hFc_d : DifferentiableAt ℝ (fun z : Euc4 => c (euc4SndCLM z)) (euc2ProdToEuc4 (w, v)) :=
    hc.comp _ (by rw [childBAnn_euc4Snd_mk]; exact euc4SndCLM.differentiableAt)
  have hFB_d : DifferentiableAt ℝ (fun z : Euc4 => B (euc4SndCLM z) (euc4FstCLM z)) (euc2ProdToEuc4 (w, v)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc 2) (F := Euc 2)).contDiff.differentiable (by simp) _).comp _
      ((hB.comp _ (by rw [childBAnn_euc4Snd_mk]; exact euc4SndCLM.differentiableAt)).prodMk euc4FstCLM.differentiableAt)
  have hF_d : DifferentiableAt ℝ F (euc2ProdToEuc4 (w, v)) :=
    euc2ProdToEuc4CLM.differentiableAt.comp _ ((hFc_d.add hFB_d).prodMk euc4SndCLM.differentiableAt)
  have hSnd_d : HasFDerivAt (fun z => euc4SndCLM (F z)) euc4SndCLM (euc2ProdToEuc4 (w, v)) := by
    rw [show (fun z => euc4SndCLM (F z)) = euc4SndCLM from funext fun z => childBAnn_euc4Snd_mk _ _]
    exact euc4SndCLM.hasFDerivAt
  have hInl_d : HasFDerivAt (fun x : Euc 2 => euc4FstCLM (F (euc2ProdToEuc4 (x, v)))) (B v) w := by
    rw [show (fun x : Euc 2 => euc4FstCLM (F (euc2ProdToEuc4 (x, v)))) = fun x => c v + B v x from
      funext fun x => by dsimp only [F]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, childBAnn_euc4Fst_mk]]
    exact (B v).hasFDerivAt.const_add (c v)
  rw [injective_iff_map_eq_zero]; intro h hh
  have hsnd0 : euc4SndCLM h = 0 := by
    have := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h)
      ((euc4SndCLM.hasFDerivAt.comp _ hF_d.hasFDerivAt).unique hSnd_d)
    simp only [ContinuousLinearMap.comp_apply, hh, map_zero] at this; exact this.symm
  have hh_inl : h = childBAnnInl4 (euc4FstCLM h) := by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = _
    rw [hsnd0]; rfl
  have hfst0 : B v (euc4FstCLM h) = 0 := by
    have := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L (euc4FstCLM h))
      ((euc4FstCLM.hasFDerivAt.comp _ (hF_d.hasFDerivAt.comp w
        (by simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v w))).unique hInl_d)
    simp only [ContinuousLinearMap.comp_apply] at this; rw [← hh_inl, hh, map_zero] at this; exact this.symm
  rw [hh_inl, (injective_iff_map_eq_zero _).mp hB_bij.1 _ hfst0, map_zero]

/-- **Phase A Seam Bridge Model (`cdx25B_seamPhaseA_regular`)**:
For any `0 < δ_tor ≤ δ_A`, builds a `C^∞`, `fderiv`-bijective, globally `InjOn` 4D annulus
on `cdx25B_annulus` bridging `(a_exit + δ_out • tgReflY2D flipW w, R_out • u)` at `‖u‖ = 1`
to `(T₁(q_ex, r_mid • u) + δ_tor • A_T(r_mid • u) (L_end w), r_mid • u)` at `‖u‖ = 3/2`. -/
theorem cdx25B_seamPhaseA_regular
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 q_ex a_exit : Euc 2} {δ_0 ε_0 M_T r_mid R_out δ_out : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hMT1 : 1 ≤ M_T)
    (hqex : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2))
    (hδout0 : 0 < δ_out) (hrm : 1 < r_mid) (hRout : r_mid < R_out) (hRout_le : R_out ≤ 1 + ε_0)
    (hBox_est : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)) ∧
      ‖fderiv ℝ T q‖ ≤ M_T)
    (flipW : Bool) (L_end : Euc 2 →L[ℝ] Euc 2)
    (hLend_bij : Function.Bijective L_end) (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖)
    (hDet_pos : 0 < LinearMap.det ((euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, 0))).comp childBAnnInl4)).comp
      (L_end.comp (tgReflY2D flipW))).toLinearMap) :
    let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
      euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
    ∃ δ_A : ℝ, 0 < δ_A ∧
      ∀ {δ_tor : ℝ}, 0 < δ_tor → δ_tor ≤ δ_A →
        ∃ (U_A : Set Euc4) (Φ_A : Euc4 → Euc4),
          IsOpen U_A ∧ cdx25B_annulus ⊆ U_A ∧
          ContDiffOn ℝ ∞ Φ_A U_A ∧
          (∀ z ∈ U_A, Function.Bijective (fderiv ℝ Φ_A z)) ∧
          Set.InjOn Φ_A cdx25B_annulus ∧
          (∀ q : attachingRegion,
            Φ_A (handleToEuc4 q.1) =
              euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            Φ_A (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              euc2ProdToEuc4
                (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1))) +
                  δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1),
                 r_mid • q.1.1.1)) ∧
          (∀ z ∈ cdx25B_annulus,
            let p := euc4ToEuc2Prod (Φ_A z)
            r_mid ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ R_out ∧
            (1 < ‖(euc4ToEuc2Prod z).1‖ → ‖p.2‖ < R_out) ∧
            (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → r_mid < ‖p.2‖) ∧
            (p.1 ∈ Metric.closedBall a_exit δ_out ∨
              ∃ c ∈ segment ℝ a_exit (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, p.2)))),
                ‖p.1 - c‖ ≤ M_T * δ_tor)) := by
  intro A_T
  have hqex_d0 : q_ex ∈ Metric.closedBall p_0 δ_0 := Metric.closedBall_subset_closedBall (by linarith) hqex
  have hAT0_bij : Function.Bijective (A_T 0) :=
    (hBox_est (euc2ProdToEuc4 (q_ex, 0)) ⟨(q_ex, 0), ⟨hqex_d0, Metric.mem_closedBall_self (by linarith)⟩, rfl⟩).1
  let eAT0 : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective (A_T 0)
    (LinearMap.ker_eq_bot.mpr hAT0_bij.1) (LinearMap.range_eq_top.mpr hAT0_bij.2)
  let A_T0_inv : Euc 2 →L[ℝ] Euc 2 := eAT0.symm.toContinuousLinearMap
  have hAT0_comp_inv : (A_T 0).comp A_T0_inv = ContinuousLinearMap.id ℝ (Euc 2) := by
    ext x; exact eAT0.apply_symm_apply x
  have hAT0_inv_comp : A_T0_inv.comp (A_T 0) = ContinuousLinearMap.id ℝ (Euc 2) := by
    ext x; exact eAT0.symm_apply_apply x
  have hFlip_bij : Function.Bijective (tgReflY2D flipW) :=
    Function.bijective_iff_has_inverse.mpr ⟨tgReflY2D flipW, tgReflY2D_invol flipW, tgReflY2D_invol flipW⟩
  let M_gl : Euc 2 →L[ℝ] Euc 2 := (A_T 0).comp (L_end.comp (tgReflY2D flipW))
  obtain ⟨γ_GL, C_GL, hCGL1, hγ_cd, hγ_0, hγ_1, hγ_bij, hγ_bd⟩ := childBAnn_exists_gl2_pos_path M_gl hDet_pos
  have hCGL_pos : 0 < C_GL := by linarith
  refine ⟨δ_out / 2, half_pos hδout0, ?_⟩
  intro δ_tor hδtor0 hδtor_le
  have hδtiny_le_tor : δ_tor / C_GL ≤ δ_tor := div_le_self hδtor0.le hCGL1
  have hδtiny_le_out : δ_tor / C_GL ≤ δ_out := hδtiny_le_tor.trans (by linarith)
  let Δ_A : ℝ := (R_out - r_mid) / 3
  have hΔA : 0 < Δ_A := by dsimp only [Δ_A]; linarith
  let r_a1 : ℝ := r_mid + Δ_A
  let r_a2 : ℝ := r_mid + 2 * Δ_A
  let s_1 : Euc 2 → ℝ := fun v => Real.smoothTransition ((‖v‖ - (r_a2 + Δ_A / 8)) / (3 * Δ_A / 4))
  let s_2 : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_a1 + Δ_A / 8)) / (3 * Δ_A / 4))
  let s_3 : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_mid + Δ_A / 8)) / (3 * Δ_A / 4))
  have hs_cd : ∀ a b : ℝ, ContDiffOn ℝ ∞ (fun v : Euc 2 => Real.smoothTransition ((‖v‖ - a) / b)) {v : Euc 2 | v ≠ 0} :=
    fun a b v hv =>
      (Real.smoothTransition.contDiff.contDiffAt.comp v
        (((childBAnn_norm_euc2_fderiv_bound hv).1.sub contDiffAt_const).div_const b)).contDiffWithinAt
  have hs1_cd : ContDiffOn ℝ ∞ s_1 {v : Euc 2 | v ≠ 0} := hs_cd _ _
  have hs2_cd : ContDiffOn ℝ ∞ s_2 {v : Euc 2 | v ≠ 0} := contDiffOn_const.sub (hs_cd _ _)
  have hs3_cd : ContDiffOn ℝ ∞ s_3 {v : Euc 2 | v ≠ 0} := contDiffOn_const.sub (hs_cd _ _)
  have hs1_01 : ∀ v, 0 ≤ s_1 v ∧ s_1 v ≤ 1 := fun v =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hs2_01 : ∀ v, 0 ≤ s_2 v ∧ s_2 v ≤ 1 := fun v =>
    ⟨by dsimp [s_2]; linarith [Real.smoothTransition.le_one ((‖v‖ - (r_a1 + Δ_A / 8)) / (3 * Δ_A / 4))],
     by dsimp [s_2]; linarith [Real.smoothTransition.nonneg ((‖v‖ - (r_a1 + Δ_A / 8)) / (3 * Δ_A / 4))]⟩
  have hs3_01 : ∀ v, 0 ≤ s_3 v ∧ s_3 v ≤ 1 := fun v =>
    ⟨by dsimp [s_3]; linarith [Real.smoothTransition.le_one ((‖v‖ - (r_mid + Δ_A / 8)) / (3 * Δ_A / 4))],
     by dsimp [s_3]; linarith [Real.smoothTransition.nonneg ((‖v‖ - (r_mid + Δ_A / 8)) / (3 * Δ_A / 4))]⟩
  have hs1_zero : ∀ v : Euc 2, ‖v‖ ≤ r_a2 + Δ_A / 8 → s_1 v = 0 := fun v hv =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hs1_one : ∀ v : Euc 2, R_out - Δ_A / 8 ≤ ‖v‖ → s_1 v = 1 := fun v hv =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by dsimp [r_a2, Δ_A] at *; linarith))
  have hs2_one : ∀ v : Euc 2, ‖v‖ ≤ r_a1 + Δ_A / 8 → s_2 v = 1 := fun v hv => by
    dsimp [s_2]; rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), sub_zero]
  have hs2_zero : ∀ v : Euc 2, r_a2 - Δ_A / 8 ≤ ‖v‖ → s_2 v = 0 := fun v hv => by
    dsimp [s_2]; rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by dsimp [r_a2, r_a1] at *; linarith)), sub_self]
  have hs3_one : ∀ v : Euc 2, ‖v‖ ≤ r_mid + Δ_A / 8 → s_3 v = 1 := fun v hv => by
    dsimp [s_3]; rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), sub_zero]
  have hs3_zero : ∀ v : Euc 2, r_a1 - Δ_A / 8 ≤ ‖v‖ → s_3 v = 0 := fun v hv => by
    dsimp [s_3]; rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by dsimp [r_a1] at *; linarith)), sub_self]
  let c_A : Euc 2 → Euc 2 := fun v =>
    (1 - s_2 v) • a_exit + s_2 v • euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))
  let ρ_w : Euc 2 → ℝ := fun v =>
    δ_tor / C_GL + s_1 v * (δ_out - δ_tor / C_GL) + s_3 v * (δ_tor - δ_tor / C_GL)
  let M_A : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
    (A_T (s_3 v • v)).comp (A_T0_inv.comp ((γ_GL (s_2 v)).comp (tgReflY2D flipW)))
  let B_A : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v => ρ_w v • M_A v
  have hρw_pos : ∀ v : Euc 2, 0 < ρ_w v := fun v => by
    dsimp only [ρ_w]
    have h1 := (hs1_01 v).1; have h3 := (hs3_01 v).1
    have ht : 0 < δ_tor / C_GL := div_pos hδtor0 hCGL_pos
    nlinarith [hδtiny_le_out, hδtiny_le_tor]
  let V_v : Set (Euc 2) := {v : Euc 2 | 1 / 2 < ‖v‖ ∧ ‖v‖ < 1 + 2 * ε_0}
  have hVv_open : IsOpen V_v :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hVv_ne0 : ∀ v ∈ V_v, v ≠ 0 := fun v hv h0 => by rw [h0, norm_zero] at hv; linarith [hv.1]
  have hVv_Wt : ∀ v ∈ V_v, euc2ProdToEuc4 (q_ex, v) ∈ W_t := fun v hv =>
    hBox_sub ⟨(q_ex, v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
      mem_closedBall_zero_iff.mpr hv.2.le⟩, rfl⟩
  have hVv_s3_Wt : ∀ v ∈ V_v, euc2ProdToEuc4 (q_ex, s_3 v • v) ∈ W_t := fun v hv =>
    hBox_sub ⟨(q_ex, s_3 v • v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
      mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (hs3_01 v).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hs3_01 v).2).trans hv.2.le)⟩, rfl⟩
  have hcA_cd : ContDiffOn ℝ ∞ c_A V_v := by
    have hT1_cd : ContDiffOn ℝ ∞ (fun v : Euc 2 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))) V_v :=
      euc4FstCLM.contDiff.comp_contDiffOn
        (hT_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn hVv_Wt)
    exact ((contDiffOn_const.sub (hs2_cd.mono hVv_ne0)).smul contDiffOn_const).add
      ((hs2_cd.mono hVv_ne0).smul hT1_cd)
  have hBA_cd : ContDiffOn ℝ ∞ B_A V_v := by
    have hρ_cd : ContDiffOn ℝ ∞ ρ_w V_v :=
      (contDiffOn_const.add ((hs1_cd.mono hVv_ne0).mul contDiffOn_const)).add
        ((hs3_cd.mono hVv_ne0).mul contDiffOn_const)
    have hfdT_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (by simp)
    have hs3v_cd : ContDiffOn ℝ ∞ (fun v : Euc 2 => euc2ProdToEuc4 (q_ex, s_3 v • v)) V_v :=
      euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
        (contDiffOn_const.prodMk ((hs3_cd.mono hVv_ne0).smul contDiffOn_id))
    have hAT_cd : ContDiffOn ℝ ∞ (fun v : Euc 2 => A_T (s_3 v • v)) V_v := by
      let post : (Euc4 →L[ℝ] Euc4) →L[ℝ] (Euc 2 →L[ℝ] Euc 2) :=
        ((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 (Euc 2)).flip childBAnnInl4).comp
          (ContinuousLinearMap.compL ℝ Euc4 Euc4 (Euc 2) euc4FstCLM)
      exact post.contDiff.comp_contDiffOn (hfdT_cd.comp hs3v_cd hVv_s3_Wt)
    have hR_cd : ContDiffOn ℝ ∞ (fun v : Euc 2 => A_T0_inv.comp ((γ_GL (s_2 v)).comp (tgReflY2D flipW))) V_v := by
      let pre : (Euc 2 →L[ℝ] Euc 2) →L[ℝ] (Euc 2 →L[ℝ] Euc 2) :=
        (ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2) A_T0_inv).comp
          ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2)).flip (tgReflY2D flipW))
      exact pre.contDiff.comp_contDiffOn (hγ_cd.comp_contDiffOn (hs2_cd.mono hVv_ne0))
    have hMA_cd : ContDiffOn ℝ ∞ M_A V_v :=
      (ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2)).isBoundedBilinearMap.contDiff.comp_contDiffOn
        (hAT_cd.prodMk hR_cd)
    exact hρ_cd.smul hMA_cd
  have hBA_bij : ∀ v : Euc 2, 1 / 2 < ‖v‖ → ‖v‖ ≤ 1 + ε_0 → Function.Bijective (B_A v) := fun v _ hv => by
    have hAT_bij : Function.Bijective (A_T (s_3 v • v)) :=
      (hBox_est (euc2ProdToEuc4 (q_ex, s_3 v • v))
        ⟨(q_ex, s_3 v • v), ⟨hqex_d0, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (hs3_01 v).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hs3_01 v).2).trans hv)⟩, rfl⟩).1
    have hMA_bij : Function.Bijective (M_A v) :=
      hAT_bij.comp (eAT0.symm.bijective.comp ((hγ_bij (s_2 v)).comp hFlip_bij))
    have hinj : Function.Injective (B_A v) := fun x y hEq =>
      hMA_bij.1 (smul_right_injective (Euc 2) (hρw_pos v).ne' hEq)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Compose `(u, w) ↦ (w, ρ u) ↦ (c_A (ρ u) + B_A (ρ u) w, ρ u)`:
  obtain ⟨hUρ_open, hUρ_sub, hρ_cd, hρ_bij, hρ_inj, hρ_norm⟩ := cdx25B_radialReverse2D_regular (by linarith) hRout
  let r_of : ℝ → ℝ := fun s => R_out - 2 * (R_out - r_mid) * (s - 1)
  let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
  let U_ρ : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
  let H_A : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (c_A (euc4SndCLM z) + B_A (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z)
  let preA : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4SndCLM z, ρ (euc4FstCLM z))
  let Φ_A : Euc4 → Euc4 := H_A ∘ preA
  let V_4 : Set Euc4 := euc4SndCLM ⁻¹' {v : Euc 2 | 1 / 2 < ‖v‖ ∧ ‖v‖ < 1 + 2 * ε_0}
  have hV4_open : IsOpen V_4 := hVv_open.preimage euc4SndCLM.continuous
  have hHA_cd : ContDiffOn ℝ ∞ H_A V_4 :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (((hcA_cd.comp euc4SndCLM.contDiff.contDiffOn fun _ hz => hz).add
        ((hBA_cd.comp euc4SndCLM.contDiff.contDiffOn fun _ hz => hz).clm_apply euc4FstCLM.contDiff.contDiffOn)).prodMk
        euc4SndCLM.contDiff.contDiffOn)
  let U_A0 : Set Euc4 := (euc4FstCLM ⁻¹' U_ρ) ∩ preA ⁻¹' V_4
  have hpreA_cd : ContDiffOn ℝ ∞ preA (euc4FstCLM ⁻¹' U_ρ) :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (euc4SndCLM.contDiff.contDiffOn.prodMk (hρ_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz))
  have hUA0_open : IsOpen U_A0 :=
    hpreA_cd.continuousOn.isOpen_inter_preimage (hUρ_open.preimage euc4FstCLM.continuous) hV4_open
  have hΦA_cd : ContDiffOn ℝ ∞ Φ_A U_A0 := hHA_cd.comp hpreA_cd (fun _ hz => hz.2)
  let U_A : Set Euc4 := U_A0 ∩ {z : Euc4 | Function.Bijective (fderiv ℝ Φ_A z)}
  have hUA_open : IsOpen U_A := childBAnn_isOpen_bij_fderiv4D hUA0_open hΦA_cd
  have hAnn_UA : cdx25B_annulus ⊆ U_A := fun z hz => by
    have hu_mem : euc4FstCLM z ∈ U_ρ := hUρ_sub ⟨hz.1, hz.2.1⟩
    have hv_norm : ‖ρ (euc4FstCLM z)‖ = r_of ‖euc4FstCLM z‖ := hρ_norm (euc4FstCLM z) hz.1 hz.2.1
    have hv_lo : r_mid ≤ ‖ρ (euc4FstCLM z)‖ := by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz.1, hz.2.1, hRout]
    have hv_hi : ‖ρ (euc4FstCLM z)‖ ≤ R_out := by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz.1, hz.2.1, hRout]
    have hpre_V4 : preA z ∈ V_4 := by
      change 1 / 2 < ‖euc4SndCLM (preA z)‖ ∧ ‖euc4SndCLM (preA z)‖ < 1 + 2 * ε_0
      rw [show euc4SndCLM (preA z) = ρ (euc4FstCLM z) from childBAnn_euc4Snd_mk _ _]
      exact ⟨by linarith, by linarith⟩
    have hz0 : z ∈ U_A0 := ⟨hu_mem, hpre_V4⟩
    refine ⟨hz0, ?_⟩
    have hHd : DifferentiableAt ℝ H_A (preA z) :=
      (hHA_cd.contDiffAt (hV4_open.mem_nhds hpre_V4)).differentiableAt (by simp)
    have hpd : DifferentiableAt ℝ preA z :=
      (hpreA_cd.contDiffAt ((hUρ_open.preimage euc4FstCLM.continuous).mem_nhds hu_mem)).differentiableAt (by simp)
    have hHbij : Function.Bijective (fderiv ℝ H_A (preA z)) := by
      have hv_in : ρ (euc4FstCLM z) ∈ V_v := by simpa [V_4, preA, childBAnn_euc4Snd_mk] using hpre_V4
      exact cdx25B_affineFiber4D_bij
        ((hcA_cd.contDiffAt (hVv_open.mem_nhds hv_in)).differentiableAt (by simp))
        ((hBA_cd.contDiffAt (hVv_open.mem_nhds hv_in)).differentiableAt (by simp))
        (hBA_bij _ hv_in.1 (hv_hi.trans hRout_le))
    have hpbij : Function.Bijective (fderiv ℝ preA z) := by
      suffices hinj : Function.Injective (fderiv ℝ preA z) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hρd := ((hρ_cd.contDiffAt (hUρ_open.mem_nhds hu_mem)).differentiableAt (by simp)).hasFDerivAt
      have hpre_d : HasFDerivAt preA
          (euc2ProdToEuc4CLM.comp (euc4SndCLM.prod ((fderiv ℝ ρ (euc4FstCLM z)).comp euc4FstCLM))) z :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp z (euc4SndCLM.hasFDerivAt.prodMk (hρd.comp z euc4FstCLM.hasFDerivAt))
      rw [hpre_d.fderiv, injective_iff_map_eq_zero]; intro h hh
      have h1 : euc4SndCLM h = 0 := by simpa [childBAnn_euc4Fst_mk] using congrArg euc4FstCLM hh
      have h2 : fderiv ℝ ρ (euc4FstCLM z) (euc4FstCLM h) = 0 := by
        simpa [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hh
      have h1' : euc4FstCLM h = 0 := (injective_iff_map_eq_zero _).mp (hρ_bij _ hu_mem).1 _ h2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = 0
      rw [h1', h1]; exact map_zero euc2ProdToEuc4CLM
    change Function.Bijective (fderiv ℝ (H_A ∘ preA) z)
    rw [fderiv_comp z hHd hpd]
    exact hHbij.comp hpbij
  have hΦA_inj : Set.InjOn Φ_A cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h2 : ρ (euc4FstCLM z₁) = ρ (euc4FstCLM z₂) := by
      simpa [Φ_A, H_A, preA, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEq
    have hu_eq : euc4FstCLM z₁ = euc4FstCLM z₂ := hρ_inj ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩ h2
    have h1 : c_A (ρ (euc4FstCLM z₁)) + B_A (ρ (euc4FstCLM z₁)) (euc4SndCLM z₁) =
        c_A (ρ (euc4FstCLM z₁)) + B_A (ρ (euc4FstCLM z₁)) (euc4SndCLM z₂) := by
      have := congrArg euc4FstCLM hEq
      simpa [Φ_A, H_A, preA, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, h2] using this
    have hv_norm : ‖ρ (euc4FstCLM z₁)‖ = r_of ‖euc4FstCLM z₁‖ := hρ_norm _ hz₁.1 hz₁.2.1
    have hBbij := hBA_bij (ρ (euc4FstCLM z₁))
      (by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz₁.1, hz₁.2.1, hrm, hRout])
      (by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz₁.1, hz₁.2.1, hRout, hRout_le])
    have hw_eq : euc4SndCLM z₁ = euc4SndCLM z₂ := hBbij.1 (add_left_cancel h1)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hw_eq)
  refine ⟨U_A, Φ_A, hUA_open, hAnn_UA, hΦA_cd.mono inter_subset_left, fun _ hz => hz.2, hΦA_inj, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hρ1 : ρ q.1.1.1 = R_out • q.1.1.1 := by dsimp only [ρ, r_of]; rw [hu1]; simp
    have hnormR : ‖R_out • (q.1.1 : Euc 2)‖ = R_out := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have h1 : s_1 (R_out • q.1.1.1) = 1 := hs1_one _ (by rw [hnormR]; linarith)
    have h2 : s_2 (R_out • q.1.1.1) = 0 := hs2_zero _ (by rw [hnormR]; dsimp [r_a2, Δ_A]; linarith)
    have h3 : s_3 (R_out • q.1.1.1) = 0 := hs3_zero _ (by rw [hnormR]; dsimp [r_a1, Δ_A]; linarith)
    change H_A (euc2ProdToEuc4 (q.1.2.1, ρ q.1.1.1)) = _
    rw [hρ1]; dsimp only [H_A]
    simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, c_A, B_A, ρ_w, M_A, h1, h2, h3,
      sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul, add_sub_cancel]
    congr 2; rw [hγ_0 0 le_rfl, ContinuousLinearMap.id_comp, ← ContinuousLinearMap.comp_assoc,
      hAT0_comp_inv, ContinuousLinearMap.id_comp]
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hnorm32 : ‖(3 / 2 : ℝ) • (q.1.1 : Euc 2)‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have hρ32 : ρ ((3 / 2 : ℝ) • q.1.1.1) = r_mid • q.1.1.1 := by
      dsimp only [ρ, r_of]; rw [hnorm32, smul_smul]; congr 1; ring
    have hnormM : ‖r_mid • (q.1.1 : Euc 2)‖ = r_mid := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have h1 : s_1 (r_mid • q.1.1.1) = 0 := hs1_zero _ (by rw [hnormM]; dsimp [r_a2, Δ_A]; linarith)
    have h2 : s_2 (r_mid • q.1.1.1) = 1 := hs2_one _ (by rw [hnormM]; dsimp [r_a1, Δ_A]; linarith)
    have h3 : s_3 (r_mid • q.1.1.1) = 1 := hs3_one _ (by rw [hnormM]; linarith)
    change H_A (euc2ProdToEuc4 (q.1.2.1, ρ ((3 / 2 : ℝ) • q.1.1.1))) = _
    rw [hρ32]; dsimp only [H_A]
    simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, c_A, B_A, ρ_w, M_A, h1, h2, h3,
      sub_self, zero_smul, zero_add, one_smul, zero_mul, add_zero, one_mul, add_sub_cancel]
    congr 2; rw [hγ_1 1 le_rfl]
    change δ_tor • (A_T (r_mid • q.1.1.1)) (A_T0_inv ((M_gl.comp (tgReflY2D flipW)) q.1.2.1)) = _
    have hMg : (M_gl.comp (tgReflY2D flipW)) q.1.2.1 = A_T 0 (L_end q.1.2.1) := by
      simp [M_gl, tgReflY2D_invol]
    rw [hMg, show A_T0_inv (A_T 0 (L_end q.1.2.1)) = L_end q.1.2.1 from eAT0.symm_apply_apply _]
  · intro z hz
    set v := ρ (euc4FstCLM z)
    set w := euc4SndCLM z
    have hv_norm : ‖v‖ = r_of ‖euc4FstCLM z‖ := hρ_norm (euc4FstCLM z) hz.1 hz.2.1
    have hp1 : (euc4ToEuc2Prod (Φ_A z)).1 = c_A v + B_A v w := childBAnn_euc4Fst_mk _ _
    have hp2 : (euc4ToEuc2Prod (Φ_A z)).2 = v := childBAnn_euc4Snd_mk _ _
    refine ⟨by rw [hp2, hv_norm]; dsimp only [r_of]; nlinarith [hz.1, hz.2.1, hRout],
      by rw [hp2, hv_norm]; dsimp only [r_of]; nlinarith [hz.1, hz.2.1, hRout],
      fun hgt => by rw [hp2, hv_norm]; dsimp only [r_of]; nlinarith [hgt, hRout],
      fun hlt => by rw [hp2, hv_norm]; dsimp only [r_of]; nlinarith [hlt, hRout], ?_⟩
    rw [hp1, hp2]
    by_cases htop : r_a2 - Δ_A / 8 ≤ ‖v‖
    · left
      have h2 : s_2 v = 0 := hs2_zero v htop
      have h3 : s_3 v = 0 := hs3_zero v (by dsimp [r_a2, r_a1] at *; linarith)
      have hc : c_A v = a_exit := by dsimp [c_A]; rw [h2]; simp
      have hM : M_A v = tgReflY2D flipW := by
        dsimp [M_A]; rw [h2, h3, zero_smul, hγ_0 0 le_rfl, ContinuousLinearMap.id_comp,
          ← ContinuousLinearMap.comp_assoc, hAT0_comp_inv, ContinuousLinearMap.id_comp]
      have hρ_le : ρ_w v ≤ δ_out := by
        dsimp [ρ_w]; rw [h3]; nlinarith [(hs1_01 v).1, (hs1_01 v).2, hδtiny_le_out]
      rw [hc, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      dsimp only [B_A]; rw [hM, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (hρw_pos v).le, tgReflY2D_norm]
      exact (mul_le_of_le_one_right (hρw_pos v).le hz.2.2).trans hρ_le
    · right
      refine ⟨c_A v, ⟨1 - s_2 v, s_2 v, sub_nonneg.mpr (hs2_01 v).2, (hs2_01 v).1, sub_add_cancel _ _, rfl⟩, ?_⟩
      rw [add_sub_cancel_left]
      have h1 : s_1 v = 0 := hs1_zero v (by linarith)
      by_cases hmid : r_a1 - Δ_A / 8 ≤ ‖v‖
      · have h3 : s_3 v = 0 := hs3_zero v hmid
        have hρ_eq : ρ_w v = δ_tor / C_GL := by dsimp [ρ_w]; rw [h1, h3]; ring
        have hM : M_A v = (γ_GL (s_2 v)).comp (tgReflY2D flipW) := by
          dsimp [M_A]; rw [h3, zero_smul, ← ContinuousLinearMap.comp_assoc, hAT0_comp_inv, ContinuousLinearMap.id_comp]
        dsimp only [B_A]; rw [hρ_eq, hM, ContinuousLinearMap.smul_apply, norm_smul,
          Real.norm_of_nonneg (div_nonneg hδtor0.le hCGL_pos.le)]
        calc (δ_tor / C_GL) * ‖γ_GL (s_2 v) (tgReflY2D flipW w)‖
            ≤ (δ_tor / C_GL) * (C_GL * 1) := by
              gcongr
              calc ‖γ_GL (s_2 v) (tgReflY2D flipW w)‖
                  ≤ ‖γ_GL (s_2 v)‖ * ‖tgReflY2D flipW w‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ C_GL * 1 := by rw [tgReflY2D_norm]; exact mul_le_mul (hγ_bd _) hz.2.2 (norm_nonneg w) hCGL_pos.le
          _ = δ_tor := by field_simp [hCGL_pos.ne']
          _ ≤ M_T * δ_tor := le_mul_of_one_le_left hδtor0.le hMT1
      · have h2 : s_2 v = 1 := hs2_one v (by linarith)
        have hρ_le : ρ_w v ≤ δ_tor := by
          dsimp [ρ_w]; rw [h1]; nlinarith [(hs3_01 v).1, (hs3_01 v).2, hδtiny_le_tor]
        have hM : M_A v w = A_T (s_3 v • v) (L_end w) := by
          dsimp [M_A]; rw [h2, hγ_1 1 le_rfl]
          have hMg : (M_gl.comp (tgReflY2D flipW)) w = A_T 0 (L_end w) := by simp [M_gl, tgReflY2D_invol]
          simp only [ContinuousLinearMap.comp_apply]; rw [hMg]
          exact congrArg (A_T (s_3 v • v)) (eAT0.symm_apply_apply _)
        dsimp only [B_A]; rw [ContinuousLinearMap.smul_apply, hM, norm_smul, Real.norm_of_nonneg (hρw_pos v).le]
        have hAT_bd : ‖A_T (s_3 v • v)‖ ≤ M_T := by
          have hv_mem : euc2ProdToEuc4 (q_ex, s_3 v • v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
            ⟨(q_ex, s_3 v • v), ⟨hqex_d0, mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (hs3_01 v).1]
              exact (mul_le_of_le_one_left (norm_nonneg _) (hs3_01 v).2).trans
                (by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz.1, hz.2.1, hRout, hRout_le]))⟩, rfl⟩
          exact (childBAnn_opNorm_fst_inl _).trans (hBox_est _ hv_mem).2
        calc ρ_w v * ‖A_T (s_3 v • v) (L_end w)‖
            ≤ δ_tor * (M_T * 1) := by
              refine mul_le_mul hρ_le ?_ (norm_nonneg _) hδtor0.le
              calc ‖A_T (s_3 v • v) (L_end w)‖
                  ≤ ‖A_T (s_3 v • v)‖ * ‖L_end w‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ M_T * 1 := by rw [hLend_norm]; exact mul_le_mul hAT_bd hz.2.2 (norm_nonneg w) (by linarith)
          _ = M_T * δ_tor := by ring

#print axioms cdx25B_radialReverse2D_regular
#print axioms cdx25B_affineFiber4D_bij
#print axioms cdx25B_seamPhaseA_regular
end Poincare4DModern.Core
