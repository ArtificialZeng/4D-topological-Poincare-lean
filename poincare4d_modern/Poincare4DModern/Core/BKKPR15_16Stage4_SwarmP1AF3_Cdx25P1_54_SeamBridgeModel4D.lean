import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A1_SeamBlendAndTaylor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A0_TurnPrimitives4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D

/-!
# Frontier #3 `Sub2.5` Joint Same-Body Closure — Module `Cdx25P1_54`: Euclidean Seam Bridge Models
(`BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_54_SeamBridgeModel4D`)

Self-contained Euclidean 4D seam-transition bridge built directly on the already-compiled
`ChildBAnn_02A1.childBAnn_seamTransition_normalBlend_diffeo`, `ChildBAnn_01A0.childBAnn_exists_gl2_pos_path`,
and `R2B_03A.r2b_injOn_open_nhds_of_compact`:
1. `cdx25p1_radialReverse2D_regular`: smooth radial reversal `‖u‖ ∈ [1, 3/2] ↦ ‖v‖ ∈ [r_lo, r_hi]`.
2. `cdx25p1_seamPhaseA_regular`: block-triangular `v`-preserving Phase-A annulus bridging
   `(a_exit + δ_out • tgReflY2D flipW w, R_out • u)` at `‖u‖ = 1` to
   `(T₁(q_ex, r_mid • u) + δ_tor • A_T(r_mid • u) (L_end w), r_mid • u)` at `‖u‖ = 3/2`.
3. `cdx25p1_seamPhaseBC_regular`: unified Phase-BC Taylor homotopy bridging
   `(T₁(q_ex, r_mid • u) + δ_tor • A_T(r_mid • u) (L_end w), r_mid • u)` at `‖u‖ = 1` to
   `T (q_ex + δ_tor • L_end w, r_end • u)` at `‖u‖ = 3/2`, with `‖p.2‖ ≤ r_mid` everywhere
   (so Phase A open annulus `r_mid < ‖p.2‖` is strictly disjoint from Phase BC) and exact agreement
   with `T` on `‖v‖ ≤ r_end + (r_mid_1 - r_end) / 4`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SeamBridgePrimitives

/-- Linear radial inversion `u ↦ ((r_hi - 2 (r_hi - r_lo) (‖u‖ - 1)) / ‖u‖) • u` on `Euc 2`. -/
lemma cdx25p1_radialReverse2D_regular {r_lo r_hi : ℝ} (hrlo : 0 < r_lo) (hlt : r_lo < r_hi) :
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
  have hρ_cd : ContDiffOn ℝ ∞ ρ U := by
    intro u hu
    have hu0 : u ≠ 0 := by intro h0; have h1 := hu.1; rw [h0, norm_zero] at h1; linarith
    have hnorm_cd := (childBAnn_norm_euc2_fderiv_bound hu0).1
    have hr_cd : ContDiffAt ℝ ∞ (fun x : Euc 2 => r_of ‖x‖) u :=
      contDiffAt_const.sub (contDiffAt_const.mul (hnorm_cd.sub contDiffAt_const))
    exact ((hr_cd.div hnorm_cd (norm_pos_iff.mpr hu0).ne').smul contDiffAt_id).contDiffWithinAt
  have hρ_bij : ∀ u ∈ U, Function.Bijective (fderiv ℝ ρ u) := fun u hu => by
    suffices hinj : Function.Injective (fderiv ℝ ρ u) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hu_pos : 0 < ‖u‖ := by linarith [hu.1]
    have hu0 : u ≠ 0 := norm_pos_iff.mp hu_pos
    have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
    have hnd : HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
      have hsq_d : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
        rw [show (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => inner ℝ x x by funext x; exact (real_inner_self_eq_norm_sq x).symm]
        refine ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv ?_
        ext h; simp [real_inner_comm, two_smul]
      rw [show (fun x : Euc 2 => ‖x‖) = fun x => Real.sqrt (‖x‖ ^ 2) by funext x; exact (Real.sqrt_sq (norm_nonneg x)).symm]
      refine ((Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt u hsq_d).congr_fderiv ?_
      rw [Real.sqrt_sq hu_pos.le, smul_smul]; congr 1; field_simp [hu_pos.ne']
    have hcoeff_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖ / ‖x‖)
        (((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u) u := by
      have hr_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖) ((-(2 * (r_hi - r_lo)) * ‖u‖⁻¹) • innerSL ℝ u) u := by
        have h1 := (hasFDerivAt_const r_hi u).sub ((hnd.sub_const 1).const_mul (2 * (r_hi - r_lo)))
        refine h1.congr_fderiv ?_; ext h; simp [smul_apply]; ring
      have hinv_d : HasFDerivAt (fun x : Euc 2 => (‖x‖)⁻¹) ((-(‖u‖ ^ 2)⁻¹ * ‖u‖⁻¹) • innerSL ℝ u) u := by
        refine ((hasDerivAt_inv hu_pos.ne').comp_hasFDerivAt u hnd).congr_fderiv ?_
        ext h; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
      have hdiv_eq : (fun x : Euc 2 => r_of ‖x‖ / ‖x‖) = fun x => r_of ‖x‖ * (‖x‖)⁻¹ :=
        funext fun x => div_eq_mul_inv _ _
      rw [hdiv_eq]
      refine (hr_d.mul hinv_d).congr_fderiv ?_
      ext h; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
      field_simp [hu_pos.ne']; ring
    have hρ_d : HasFDerivAt ρ ((r_of ‖u‖ / ‖u‖) • ContinuousLinearMap.id ℝ (Euc 2) +
        ((((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u).smulRight u)) u :=
      (hcoeff_d.smul (hasFDerivAt_id u)).congr_fderiv (by ext h; simp)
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
    have hcoeff_ne : r_of ‖u‖ / ‖u‖ ≠ 0 := (div_pos hu.2 hu_pos).ne'
    exact (smul_eq_zero.mp hh).resolve_left hcoeff_ne
  have hnorm_eq : ∀ u : Euc 2, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 / 2 → ‖ρ u‖ = r_of ‖u‖ := fun u hu1 hu2 => by
    have hu_pos : 0 < ‖u‖ := by linarith
    have hr_pos : 0 < r_of ‖u‖ := (hU_sub ⟨hu1, hu2⟩).2
    dsimp only [ρ]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
  have hρ_inj : Set.InjOn ρ {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} := fun u₁ hu₁ u₂ hu₂ hEq => by
    have hn : r_of ‖u₁‖ = r_of ‖u₂‖ := by rw [← hnorm_eq u₁ hu₁.1 hu₁.2, ← hnorm_eq u₂ hu₂.1 hu₂.2, hEq]
    have hnu : ‖u₁‖ = ‖u₂‖ := by dsimp only [r_of] at hn; nlinarith [hn, hslope]
    have hc_ne : r_of ‖u₁‖ / ‖u₁‖ ≠ 0 := (div_pos (hU_sub hu₁).2 (by linarith [hu₁.1])).ne'
    dsimp only [ρ] at hEq; rw [hnu] at hEq
    exact smul_right_injective (Euc 2) (by rwa [← hnu]) hEq
  exact ⟨hU_open, hU_sub, hρ_cd, hρ_bij, hρ_inj, hnorm_eq⟩

/-- Block-triangular 4D map `(w, v) ↦ (c(v) + B(v) w, v)` has bijective `fderiv` wherever `B(v)` is bijective. -/
lemma cdx25p1_affineFiber4D_bij {c : Euc 2 → Euc 2} {B : Euc 2 → (Euc 2 →L[ℝ] Euc 2)}
    {w v : Euc 2} (hc : DifferentiableAt ℝ c v) (hB : DifferentiableAt ℝ B v)
    (hB_bij : Function.Bijective (B v)) :
    Function.Bijective (fderiv ℝ
      (fun z : Euc4 => euc2ProdToEuc4 (c (euc4SndCLM z) + B (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z))
      (euc2ProdToEuc4 (w, v))) := by
  let F : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (c (euc4SndCLM z) + B (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z)
  suffices hinj : Function.Injective (fderiv ℝ F (euc2ProdToEuc4 (w, v))) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hFc_d : DifferentiableAt ℝ (fun z : Euc4 => c (euc4SndCLM z)) (euc2ProdToEuc4 (w, v)) :=
    (show DifferentiableAt ℝ c (euc4SndCLM (euc2ProdToEuc4 (w, v))) by rwa [childBAnn_euc4Snd_mk]).comp
      _ euc4SndCLM.differentiableAt
  have hFB_d : DifferentiableAt ℝ (fun z : Euc4 => B (euc4SndCLM z) (euc4FstCLM z)) (euc2ProdToEuc4 (w, v)) :=
    (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc 2) (F := Euc 2)).contDiff (n := ∞)).differentiable (by simp) _).comp _
      (((show DifferentiableAt ℝ B (euc4SndCLM (euc2ProdToEuc4 (w, v))) by rwa [childBAnn_euc4Snd_mk]).comp
        _ euc4SndCLM.differentiableAt).prodMk euc4FstCLM.differentiableAt)
  have hF_d : DifferentiableAt ℝ F (euc2ProdToEuc4 (w, v)) :=
    euc2ProdToEuc4CLM.differentiableAt.comp _ ((hFc_d.add hFB_d).prodMk euc4SndCLM.differentiableAt)
  have hSnd_d : HasFDerivAt (fun z => euc4SndCLM (F z)) euc4SndCLM (euc2ProdToEuc4 (w, v)) := by
    have hEq : (fun z => euc4SndCLM (F z)) = euc4SndCLM := by funext z; exact childBAnn_euc4Snd_mk _ _
    rw [hEq]; exact euc4SndCLM.hasFDerivAt
  have hInl_d : HasFDerivAt (fun x : Euc 2 => euc4FstCLM (F (euc2ProdToEuc4 (x, v)))) (B v) w := by
    have hEq : (fun x : Euc 2 => euc4FstCLM (F (euc2ProdToEuc4 (x, v)))) = fun x => c v + B v x := by
      funext x; dsimp only [F]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, childBAnn_euc4Fst_mk]
    rw [hEq]; exact (B v).hasFDerivAt.const_add (c v)
  rw [injective_iff_map_eq_zero]; intro h hh
  have hsnd0 : euc4SndCLM h = 0 := by
    have h1 := (euc4SndCLM.hasFDerivAt.comp _ hF_d.hasFDerivAt).unique hSnd_d
    have := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h) h1
    simp only [ContinuousLinearMap.comp_apply, hh, map_zero] at this
    exact this.symm
  have hh_inl : h = childBAnnInl4 (euc4FstCLM h) := by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = _
    rw [hsnd0]; rfl
  have hfst0 : B v (euc4FstCLM h) = 0 := by
    have hinlw : HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (x, v)) childBAnnInl4 w := by
      simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl (0 : Euc 2) v w
    have hFinl : HasFDerivAt (fun x : Euc 2 => F (euc2ProdToEuc4 (x, v)))
        ((fderiv ℝ F (euc2ProdToEuc4 (w, v))).comp childBAnnInl4) w := by
      simpa only [Function.comp_def] using hF_d.hasFDerivAt.comp w hinlw
    have h1 := (HasFDerivAt.comp w euc4FstCLM.hasFDerivAt hFinl).unique hInl_d
    have := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L (euc4FstCLM h)) h1
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [← hh_inl, hh, map_zero] at this
    exact this.symm
  have hwf0 : euc4FstCLM h = 0 := (injective_iff_map_eq_zero _).mp hB_bij.1 _ hfst0
  rw [hh_inl, hwf0, map_zero]

private lemma cdx25p1_tgReflY2D_invol (flipW : Bool) (w : Euc 2) :
    tgReflY2D flipW (tgReflY2D flipW w) = w := by
  ext i; fin_cases i <;> cases flipW <;> simp [tgReflY2D]

private lemma cdx25p1_tgReflY2D_bij (flipW : Bool) : Function.Bijective (tgReflY2D flipW) :=
  ⟨fun _ _ h => by simpa [cdx25p1_tgReflY2D_invol] using congrArg (tgReflY2D flipW) h,
   fun y => ⟨tgReflY2D flipW y, cdx25p1_tgReflY2D_invol flipW y⟩⟩

/-- **Phase A Seam Bridge Model (`cdx25p1_seamPhaseA_regular`)**:
For any `0 < δ_tor ≤ δ_A`, constructs a `C^∞`, `fderiv`-bijective, globally `InjOn` 4D annulus
map `Φ_A` on `cdx25B_annulus` bridging `(a_exit + δ_out • tgReflY2D flipW w, R_out • u)` at `‖u‖ = 1`
to `(T₁(q_ex, r_mid • u) + δ_tor • A_T(r_mid • u) (L_end w), r_mid • u)` at `‖u‖ = 3/2`. -/
theorem cdx25p1_seamPhaseA_regular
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
            (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → r_mid < ‖p.2‖) ∧
            (p.1 ∈ Metric.closedBall a_exit δ_out ∨
              ∃ v_m : Euc 2, ‖v_m‖ = r_mid ∧
                ∃ c ∈ segment ℝ a_exit (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m)))),
                  ‖p.1 - c‖ ≤ M_T * δ_tor)) := by
  intro A_T
  let M_gl : Euc 2 →L[ℝ] Euc 2 := (A_T 0).comp (L_end.comp (tgReflY2D flipW))
  obtain ⟨γ_GL, C_GL, hCGL1, hγ_cd, hγ_0, hγ_1, hγ_bij, hγ_bd⟩ := childBAnn_exists_gl2_pos_path M_gl hDet_pos
  refine ⟨δ_out / (2 * C_GL), by positivity, ?_⟩
  intro δ_tor hδtor0 hδtor_le
  have hδtor_CGL : δ_tor * C_GL ≤ δ_out := by
    have h1 := mul_le_mul_of_nonneg_right hδtor_le (by linarith : (0 : ℝ) ≤ C_GL)
    have h2 : δ_out / (2 * C_GL) * C_GL = δ_out / 2 := by field_simp [show C_GL ≠ 0 by linarith]
    linarith
  have hδtor_out : δ_tor ≤ δ_out := by nlinarith [hδtor_CGL, hCGL1, hδtor0]
  let Δ_A : ℝ := (R_out - r_mid) / 3
  have hΔA : 0 < Δ_A := by dsimp only [Δ_A]; linarith
  let r_a1 : ℝ := r_mid + Δ_A
  let r_a2 : ℝ := r_mid + 2 * Δ_A
  -- Smooth radial transition functions on `Euc 2 \ {0}`:
  let s_1 : Euc 2 → ℝ := fun v => Real.smoothTransition ((‖v‖ - (r_a2 + Δ_A / 8)) / (3 * Δ_A / 4))
  let s_2 : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_a1 + Δ_A / 8)) / (3 * Δ_A / 4))
  let s_3 : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_mid + Δ_A / 8)) / (3 * Δ_A / 4))
  have hs_cd : ∀ a b : ℝ, 0 < a → a < b →
      ContDiffOn ℝ ∞ (fun v : Euc 2 => Real.smoothTransition ((‖v‖ - a) / (b - a))) {v : Euc 2 | v ≠ 0} :=
    fun a b _ _ v hv =>
      (Real.smoothTransition.contDiff.contDiffAt.comp v
        (((childBAnn_norm_euc2_fderiv_bound hv).1.sub contDiffAt_const).div_const (b - a))).contDiffWithinAt
  have hs1_cd : ContDiffOn ℝ ∞ s_1 {v : Euc 2 | v ≠ 0} := by
    simpa only [s_1, show (R_out - Δ_A / 8) - (r_a2 + Δ_A / 8) = 3 * Δ_A / 4 by dsimp only [r_a2, Δ_A]; ring] using
      hs_cd (r_a2 + Δ_A / 8) (R_out - Δ_A / 8) (by dsimp only [r_a2]; linarith) (by dsimp only [r_a2, Δ_A]; linarith)
  have hs2_cd : ContDiffOn ℝ ∞ s_2 {v : Euc 2 | v ≠ 0} := by
    refine contDiffOn_const.sub ?_
    simpa only [show (r_a2 - Δ_A / 8) - (r_a1 + Δ_A / 8) = 3 * Δ_A / 4 by dsimp only [r_a2, r_a1]; ring] using
      hs_cd (r_a1 + Δ_A / 8) (r_a2 - Δ_A / 8) (by dsimp only [r_a1]; linarith) (by dsimp only [r_a2, r_a1]; linarith)
  have hs3_cd : ContDiffOn ℝ ∞ s_3 {v : Euc 2 | v ≠ 0} := by
    refine contDiffOn_const.sub ?_
    simpa only [show (r_a1 - Δ_A / 8) - (r_mid + Δ_A / 8) = 3 * Δ_A / 4 by dsimp only [r_a1]; ring] using
      hs_cd (r_mid + Δ_A / 8) (r_a1 - Δ_A / 8) (by linarith) (by dsimp only [r_a1]; linarith)
  have hs1_01 : ∀ v, 0 ≤ s_1 v ∧ s_1 v ≤ 1 := fun v => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hs2_01 : ∀ v, 0 ≤ s_2 v ∧ s_2 v ≤ 1 := fun v =>
    ⟨by dsimp only [s_2]; linarith [Real.smoothTransition.le_one ((‖v‖ - (r_a1 + Δ_A / 8)) / (3 * Δ_A / 4))],
     by dsimp only [s_2]; linarith [Real.smoothTransition.nonneg ((‖v‖ - (r_a1 + Δ_A / 8)) / (3 * Δ_A / 4))]⟩
  have hs3_01 : ∀ v, 0 ≤ s_3 v ∧ s_3 v ≤ 1 := fun v =>
    ⟨by dsimp only [s_3]; linarith [Real.smoothTransition.le_one ((‖v‖ - (r_mid + Δ_A / 8)) / (3 * Δ_A / 4))],
     by dsimp only [s_3]; linarith [Real.smoothTransition.nonneg ((‖v‖ - (r_mid + Δ_A / 8)) / (3 * Δ_A / 4))]⟩
  have hs1_zero : ∀ v : Euc 2, ‖v‖ ≤ r_a2 + Δ_A / 8 → s_1 v = 0 := fun v hv =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hs1_one : ∀ v : Euc 2, R_out - Δ_A / 8 ≤ ‖v‖ → s_1 v = 1 := fun v hv =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by dsimp only [r_a2, Δ_A] at *; linarith))
  have hs2_zero : ∀ v : Euc 2, r_a2 - Δ_A / 8 ≤ ‖v‖ → s_2 v = 0 := fun v hv => by
    dsimp only [s_2]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by dsimp only [r_a2, r_a1] at *; linarith)), sub_self]
  have hs2_one : ∀ v : Euc 2, ‖v‖ ≤ r_a1 + Δ_A / 8 → s_2 v = 1 := fun v hv => by
    dsimp only [s_2]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), sub_zero]
  have hs3_zero : ∀ v : Euc 2, r_a1 - Δ_A / 8 ≤ ‖v‖ → s_3 v = 0 := fun v hv => by
    dsimp only [s_3]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by dsimp only [r_a1] at *; linarith)), sub_self]
  have hs3_one : ∀ v : Euc 2, ‖v‖ ≤ r_mid + Δ_A / 8 → s_3 v = 1 := fun v hv => by
    dsimp only [s_3]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), sub_zero]
  -- Define smooth center `c_A(v)` and smooth invertible fiber block `B_A(v)` on `V_v := {1/2 < ‖v‖ < 1 + 3*ε_0/2}`:
  let V_v : Set (Euc 2) := {v : Euc 2 | 1 / 2 < ‖v‖ ∧ ‖v‖ < 1 + 3 * ε_0 / 2}
  have hVv_open : IsOpen V_v :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hVv_ne0 : ∀ v ∈ V_v, v ≠ 0 := fun v hv h0 => by have h1 := hv.1; rw [h0, norm_zero] at h1; linarith
  have hVv_Wt : ∀ v ∈ V_v, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → euc2ProdToEuc4 (q_ex, t • v) ∈ W_t := fun v hv t ht0 ht1 =>
    hBox_sub ⟨(q_ex, t • v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
      mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg ht0]
        exact (mul_le_of_le_one_left (norm_nonneg v) ht1).trans (by linarith [hv.2]))⟩, rfl⟩
  let v_proj : Euc 2 → Euc 2 := fun v => (r_mid / ‖v‖) • v
  have hvproj_norm : ∀ v : Euc 2, v ≠ 0 → ‖v_proj v‖ = r_mid := fun v hv => by
    dsimp only [v_proj]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg v)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
  let c_A : Euc 2 → Euc 2 := fun v =>
    (1 - s_3 v) • a_exit + s_3 v • euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_proj v)))
  let w_sc : Euc 2 → ℝ := fun v => (1 - s_1 v) * δ_tor + s_1 v * δ_out
  let B_rot : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
    (w_sc v • (γ_GL (s_2 v))).comp (tgReflY2D flipW)
  let B_A : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
    if ‖v‖ < r_a1 then δ_tor • ((A_T (s_3 v • v)).comp L_end) else B_rot v
  -- Notice `B_A` agrees with `B_rot` on `{r_a1 - Δ_A/8 < ‖v‖}` and with `δ_tor • (A_T (s_3 v • v) ∘ L_end)` on `{‖v‖ < r_a1 + Δ_A/8}`!
  have hBA_overlap : ∀ v : Euc 2, r_a1 - Δ_A / 8 ≤ ‖v‖ → ‖v‖ ≤ r_a1 + Δ_A / 8 →
      δ_tor • ((A_T (s_3 v • v)).comp L_end) = B_rot v := fun v hlo hhi => by
    have hs10 : s_1 v = 0 := hs1_zero v (by dsimp only [r_a2, r_a1] at *; linarith)
    have hs21 : s_2 v = 1 := hs2_one v hhi
    have hs30 : s_3 v = 0 := hs3_zero v hlo
    dsimp only [B_rot, w_sc]
    rw [hs10, hs21, hs30, zero_smul, sub_zero, one_mul, zero_mul, add_zero, hγ_1 1 le_rfl]
    ext w i
    simp only [smul_apply, ContinuousLinearMap.comp_apply, M_gl, cdx25p1_tgReflY2D_invol]
  have hvproj_cd : ContDiffOn ℝ ∞ v_proj V_v := fun v hv => by
    have hv0 := hVv_ne0 v hv
    have hnd := (childBAnn_norm_euc2_fderiv_bound hv0).1
    exact ((contDiffAt_const.div hnd (norm_ne_zero_iff.mpr hv0)).smul contDiffAt_id).contDiffWithinAt
  have hT_v_cd : ContDiffOn ℝ ∞ (fun v : Euc 2 => T (euc2ProdToEuc4 (q_ex, v_proj v))) V_v :=
    hT_cd.comp (euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (contDiffOn_const.prodMk hvproj_cd)) fun v hv =>
      hBox_sub ⟨(q_ex, v_proj v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
        mem_closedBall_zero_iff.mpr (by rw [hvproj_norm v (hVv_ne0 v hv)]; linarith)⟩, rfl⟩
  have hcA_cd : ContDiffOn ℝ ∞ c_A V_v :=
    ((contDiffOn_const.sub (hs3_cd.mono hVv_ne0)).smul contDiffOn_const).add
      ((hs3_cd.mono hVv_ne0).smul (euc4FstCLM.contDiff.comp_contDiffOn hT_v_cd))
  have hBrot_cd : ContDiffOn ℝ ∞ B_rot V_v := by
    have hwsc : ContDiffOn ℝ ∞ w_sc V_v :=
      ((contDiffOn_const.sub (hs1_cd.mono hVv_ne0)).mul contDiffOn_const).add
        ((hs1_cd.mono hVv_ne0).mul contDiffOn_const)
    have hγs2 : ContDiffOn ℝ ∞ (fun v => γ_GL (s_2 v)) V_v := hγ_cd.comp_contDiffOn (hs2_cd.mono hVv_ne0)
    let hcompR : (Euc 2 →L[ℝ] Euc 2) →L[ℝ] (Euc 2 →L[ℝ] Euc 2) :=
      ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2) |>.flip (tgReflY2D flipW)
    exact (hcompR.contDiff.comp_contDiffOn (hwsc.smul hγs2)).congr fun v _ => by
      ext x; simp [B_rot, hcompR]
  have hATs3_cd : ContDiffOn ℝ ∞ (fun v : Euc 2 => δ_tor • ((A_T (s_3 v • v)).comp L_end)) V_v := by
    have hTfd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (m := ∞) (by simp)
    have harg : ContDiffOn ℝ ∞ (fun v : Euc 2 => euc2ProdToEuc4 (q_ex, s_3 v • v)) V_v :=
      euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
        (contDiffOn_const.prodMk ((hs3_cd.mono hVv_ne0).smul contDiffOn_id))
    have hfd_comp : ContDiffOn ℝ ∞ (fun v : Euc 2 => fderiv ℝ T (euc2ProdToEuc4 (q_ex, s_3 v • v))) V_v :=
      hTfd.comp harg fun v hv => hVv_Wt v hv (s_3 v) (hs3_01 v).1 (hs3_01 v).2
    let postL : (Euc4 →L[ℝ] Euc4) →L[ℝ] (Euc 2 →L[ℝ] Euc 2) :=
      (ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2) |>.flip L_end).comp
        ((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 (Euc 2) euc4FstCLM).comp
          (ContinuousLinearMap.compL ℝ (Euc 2) Euc4 Euc4 |>.flip childBAnnInl4))
    exact (contDiffOn_const (c := δ_tor)).smul (postL.contDiff.comp_contDiffOn hfd_comp)
  have hBA_cd : ContDiffOn ℝ ∞ B_A V_v := by
    intro v hv
    by_cases hlt : ‖v‖ < r_a1 + Δ_A / 8
    · have hEv : B_A =ᶠ[𝓝 v] fun x => δ_tor • ((A_T (s_3 x • x)).comp L_end) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun x hx => by
          dsimp only [B_A]; split_ifs with hx'
          · rfl
          · exact (hBA_overlap x (by linarith [not_lt.mp hx']) hx.le).symm
      exact (hATs3_cd.contDiffAt (hVv_open.mem_nhds hv)).congr_of_eventuallyEq hEv |>.contDiffWithinAt
    · have hgt : r_a1 - Δ_A / 8 < ‖v‖ := by linarith [not_lt.mp hlt]
      have hEv : B_A =ᶠ[𝓝 v] B_rot :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun x hx => by
          dsimp only [B_A]; split_ifs with hx'
          · exact hBA_overlap x hx.le (by linarith)
          · rfl
      exact (hBrot_cd.contDiffAt (hVv_open.mem_nhds hv)).congr_of_eventuallyEq hEv |>.contDiffWithinAt
  -- Radial reversal `ρ : 1 ≤ ‖u‖ ≤ 3/2 → r_mid ≤ ‖v‖ ≤ R_out`:
  obtain ⟨hUρ_open, hUρ_sub, hρ_cd, hρ_bij, hρ_inj, hρ_norm⟩ :=
    cdx25p1_radialReverse2D_regular (by linarith : 0 < r_mid) hRout
  let r_of : ℝ → ℝ := fun s => R_out - 2 * (R_out - r_mid) * (s - 1)
  let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
  let Uρ : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
  let Ψ_A : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (c_A (euc4SndCLM z) + B_A (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z)
  let preA : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4SndCLM z, ρ (euc4FstCLM z))
  let Φ_A : Euc4 → Euc4 := Ψ_A ∘ preA
  let U_v0 : Set (Euc 2) := {v : Euc 2 | 1 / 2 < ‖v‖ ∧ ‖v‖ < 1 + ε_0 + min (ε_0 / 4) (1 / 16)}
  -- Restrict to an open neighborhood where `B_A v` is bijective!
  let V_bij : Set (Euc 2) := V_v ∩ {v : Euc 2 | ‖v‖ ≤ 1 + ε_0 → True}
  have hBA_bij_cl : ∀ v : Euc 2, 1 / 2 < ‖v‖ → ‖v‖ ≤ 1 + ε_0 → Function.Bijective (B_A v) := fun v hv1 hv2 => by
    dsimp only [B_A]; split_ifs with hlt
    · have hmem : euc2ProdToEuc4 (q_ex, s_3 v • v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
        ⟨(q_ex, s_3 v • v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
          mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (hs3_01 v).1]
            exact (mul_le_of_le_one_left (norm_nonneg v) (hs3_01 v).2).trans hv2)⟩, rfl⟩
      have h1 : Function.Bijective ((A_T (s_3 v • v)).comp L_end) := (hBox_est _ hmem).1.comp hLend_bij
      refine ⟨fun a b hab => h1.1 (smul_right_injective (Euc 2) hδtor0.ne' hab), fun y => ?_⟩
      obtain ⟨x, hx⟩ := h1.2 (δ_tor⁻¹ • y)
      exact ⟨x, by change δ_tor • ((A_T (s_3 v • v)).comp L_end) x = y; rw [hx, smul_inv_smul₀ hδtor0.ne']⟩
    · have hwpos : 0 < w_sc v := by
        dsimp only [w_sc]; nlinarith [hs1_01 v, hδtor0, hδout0]
      have h1 : Function.Bijective ((γ_GL (s_2 v)).comp (tgReflY2D flipW)) :=
        (hγ_bij (s_2 v)).comp (cdx25p1_tgReflY2D_bij flipW)
      refine ⟨fun a b hab => h1.1 (smul_right_injective (Euc 2) hwpos.ne' hab), fun y => ?_⟩
      obtain ⟨x, hx⟩ := h1.2 ((w_sc v)⁻¹ • y)
      exact ⟨x, by change (w_sc v • γ_GL (s_2 v)) (tgReflY2D flipW x) = y; rw [smul_apply]; change w_sc v • ((γ_GL (s_2 v)).comp (tgReflY2D flipW)) x = y; rw [hx, smul_inv_smul₀ hwpos.ne']⟩
  -- Build open `U_Ψ := {z | euc4SndCLM z ∈ V_v}` and `U_A := preA⁻¹' U_Ψ ∩ {fderiv bijective}`:
  let U_pre : Set Euc4 := euc4FstCLM ⁻¹' Uρ ∩ preA ⁻¹' (euc4SndCLM ⁻¹' V_v)
  have hUpre_open : IsOpen U_pre := by
    have hpre_cont : ContinuousOn preA (euc4FstCLM ⁻¹' Uρ) :=
      euc2ProdToEuc4CLM.continuous.comp_continuousOn
        (euc4SndCLM.continuous.continuousOn.prodMk (hρ_cd.continuousOn.comp euc4FstCLM.continuous.continuousOn fun _ hz => hz))
    exact hpre_cont.isOpen_inter_preimage (hUρ_open.preimage euc4FstCLM.continuous) (hVv_open.preimage euc4SndCLM.continuous)
  have hAnn_Upre : cdx25B_annulus ⊆ U_pre := fun z hz => by
    have hz1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hz2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have huρ : euc4FstCLM z ∈ Uρ := hUρ_sub ⟨hz1, hz2⟩
    refine ⟨huρ, ?_⟩
    show euc4SndCLM (preA z) ∈ V_v
    dsimp only [preA]; rw [childBAnn_euc4Snd_mk]
    have hn := hρ_norm (euc4FstCLM z) hz1 hz2
    refine ⟨by rw [hn]; dsimp only [r_of]; nlinarith [hz1, hz2, hrm, hRout],
      by rw [hn]; dsimp only [r_of]; nlinarith [hz1, hz2, hRout, hRout_le, hε0]⟩
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ_A (euc4SndCLM ⁻¹' V_v) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : Euc4 => c_A (euc4SndCLM z)) (euc4SndCLM ⁻¹' V_v) :=
      hcA_cd.comp euc4SndCLM.contDiff.contDiffOn fun _ hz => hz
    have h2 : ContDiffOn ℝ ∞ (fun z : Euc4 => B_A (euc4SndCLM z) (euc4FstCLM z)) (euc4SndCLM ⁻¹' V_v) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc 2) (F := Euc 2)).contDiff.comp_contDiffOn
        ((hBA_cd.comp euc4SndCLM.contDiff.contDiffOn fun _ hz => hz).prodMk euc4FstCLM.contDiff.contDiffOn)
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn ((h1.add h2).prodMk euc4SndCLM.contDiff.contDiffOn)
  have hpre_cd : ContDiffOn ℝ ∞ preA U_pre :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (euc4SndCLM.contDiff.contDiffOn.prodMk (hρ_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz.1))
  have hΦ_cd : ContDiffOn ℝ ∞ Φ_A U_pre := hΨ_cd.comp hpre_cd fun _ hz => hz.2
  have hpre_bij : ∀ z ∈ U_pre, Function.Bijective (fderiv ℝ preA z) := fun z hz => by
    suffices hinj : Function.Injective (fderiv ℝ preA z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hρd := ((hρ_cd.contDiffAt (hUρ_open.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
    have hpd : HasFDerivAt preA (euc2ProdToEuc4CLM.comp (euc4SndCLM.prod ((fderiv ℝ ρ (euc4FstCLM z)).comp euc4FstCLM))) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z (euc4SndCLM.hasFDerivAt.prodMk (hρd.comp z euc4FstCLM.hasFDerivAt))
    rw [hpd.fderiv, injective_iff_map_eq_zero]; intro h hh
    have h1 := congrArg euc4FstCLM hh
    have h2 := congrArg euc4SndCLM hh
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, map_zero] at h1 h2
    change euc4FstCLM (euc2ProdToEuc4 (euc4SndCLM h, (fderiv ℝ ρ (euc4FstCLM z)) (euc4FstCLM h))) = 0 at h1
    change euc4SndCLM (euc2ProdToEuc4 (euc4SndCLM h, (fderiv ℝ ρ (euc4FstCLM z)) (euc4FstCLM h))) = 0 at h2
    rw [childBAnn_euc4Fst_mk] at h1
    rw [childBAnn_euc4Snd_mk] at h2
    have hf0 : euc4FstCLM h = 0 := (injective_iff_map_eq_zero _).mp (hρ_bij _ hz.1).1 _ h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = 0
    rw [hf0, h1]; exact map_zero euc2ProdToEuc4CLM
  let U_A : Set Euc4 := U_pre ∩ {z : Euc4 | Function.Bijective (fderiv ℝ Φ_A z)}
  have hUA_open : IsOpen U_A := childBAnn_isOpen_bij_fderiv4D hUpre_open hΦ_cd
  have hAnn_UA : cdx25B_annulus ⊆ U_A := fun z hz => by
    have hz1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hz2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have hzU := hAnn_Upre hz
    refine ⟨hzU, ?_⟩
    have hv_mem : ρ (euc4FstCLM z) ∈ V_v := by
      have h : euc4SndCLM (preA z) ∈ V_v := hzU.2
      dsimp only [preA] at h; rwa [childBAnn_euc4Snd_mk] at h
    have hv_le : ‖ρ (euc4FstCLM z)‖ ≤ 1 + ε_0 := by
      rw [hρ_norm (euc4FstCLM z) hz1 hz2]; dsimp only [r_of]; nlinarith [hz1, hz2, hRout, hRout_le]
    have hΨ_bij : Function.Bijective (fderiv ℝ Ψ_A (preA z)) := by
      have hc_d := (hcA_cd.contDiffAt (hVv_open.mem_nhds hv_mem)).differentiableAt (by simp)
      have hB_d := (hBA_cd.contDiffAt (hVv_open.mem_nhds hv_mem)).differentiableAt (by simp)
      exact cdx25p1_affineFiber4D_bij hc_d hB_d (hBA_bij_cl _ hv_mem.1 hv_le)
    have hΨd := (hΨ_cd.contDiffAt ((hVv_open.preimage euc4SndCLM.continuous).mem_nhds hzU.2)).differentiableAt (by simp)
    have hpd := (hpre_cd.contDiffAt (hUpre_open.mem_nhds hzU)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (Ψ_A ∘ preA) z)
    rw [fderiv_comp z hΨd hpd]
    exact hΨ_bij.comp (hpre_bij z hzU)
  have hΦ_inj : Set.InjOn Φ_A cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hz11 : 1 ≤ ‖euc4FstCLM z₁‖ := hz₁.1
    have hz12 : ‖euc4FstCLM z₁‖ ≤ 3 / 2 := hz₁.2.1
    have h2 : ρ (euc4FstCLM z₁) = ρ (euc4FstCLM z₂) := by
      have := congrArg euc4SndCLM hEq
      simpa only [Φ_A, Function.comp_apply, Ψ_A, preA, childBAnn_euc4Snd_mk] using this
    have hu_eq : euc4FstCLM z₁ = euc4FstCLM z₂ := hρ_inj ⟨hz11, hz12⟩ ⟨hz₂.1, hz₂.2.1⟩ h2
    have h1 : c_A (ρ (euc4FstCLM z₁)) + B_A (ρ (euc4FstCLM z₁)) (euc4SndCLM z₁) =
        c_A (ρ (euc4FstCLM z₁)) + B_A (ρ (euc4FstCLM z₁)) (euc4SndCLM z₂) := by
      have := congrArg euc4FstCLM hEq
      simp only [Φ_A, Function.comp_apply, Ψ_A, preA, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk] at this
      rw [hu_eq] at this ⊢; exact this
    have hv_mem : ρ (euc4FstCLM z₁) ∈ V_v := by
      have h : euc4SndCLM (preA z₁) ∈ V_v := (hAnn_Upre hz₁).2
      dsimp only [preA] at h; rwa [childBAnn_euc4Snd_mk] at h
    have hv_le : ‖ρ (euc4FstCLM z₁)‖ ≤ 1 + ε_0 := by
      rw [hρ_norm (euc4FstCLM z₁) hz11 hz12]; dsimp only [r_of]; nlinarith [hz11, hz12, hRout, hRout_le]
    have hw_eq : euc4SndCLM z₁ = euc4SndCLM z₂ :=
      (hBA_bij_cl (ρ (euc4FstCLM z₁)) hv_mem.1 hv_le).1 (add_left_cancel h1)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hw_eq)
  refine ⟨U_A, Φ_A, hUA_open, hAnn_UA, hΦ_cd.mono inter_subset_left, fun z hz => hz.2, hΦ_inj, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hρ1 : ρ q.1.1.1 = R_out • q.1.1.1 := by
      dsimp only [ρ, r_of]; rw [hu1]; simp
    have hnormR : ‖R_out • (q.1.1 : Euc 2)‖ = R_out := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have hs1 : s_1 (R_out • q.1.1.1) = 1 := hs1_one _ (by rw [hnormR]; linarith)
    have hs2 : s_2 (R_out • q.1.1.1) = 0 := hs2_zero _ (by rw [hnormR]; dsimp only [r_a2, Δ_A]; linarith)
    have hs3 : s_3 (R_out • q.1.1.1) = 0 := hs3_zero _ (by rw [hnormR]; dsimp only [r_a1, Δ_A]; linarith)
    have hnotlt : ¬ ‖R_out • (q.1.1 : Euc 2)‖ < r_a1 := by rw [hnormR]; dsimp only [r_a1, Δ_A]; linarith
    dsimp only [Φ_A, Function.comp_apply, Ψ_A, preA]
    have hfst : euc4FstCLM (handleToEuc4 q.1) = q.1.1.1 := childBAnn_euc4Fst_mk _ _
    have hsnd : euc4SndCLM (handleToEuc4 q.1) = q.1.2.1 := childBAnn_euc4Snd_mk _ _
    rw [hfst, hsnd, childBAnn_euc4Snd_mk, childBAnn_euc4Fst_mk, hρ1]
    dsimp only [c_A, B_A]
    simp only [hnotlt, ↓reduceIte, hs3, sub_zero, one_smul, zero_smul, add_zero]
    dsimp only [B_rot, w_sc]
    rw [hs1, hs2, sub_self, zero_mul, one_mul, zero_add, hγ_0 0 le_rfl]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hnorm32 : ‖(3 / 2 : ℝ) • (q.1.1 : Euc 2)‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have hρ32 : ρ ((3 / 2 : ℝ) • q.1.1.1) = r_mid • q.1.1.1 := by
      dsimp only [ρ, r_of]; rw [hnorm32, smul_smul]; congr 1; ring
    have hnormM : ‖r_mid • (q.1.1 : Euc 2)‖ = r_mid := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have hs3 : s_3 (r_mid • q.1.1.1) = 1 := hs3_one _ (by rw [hnormM]; linarith)
    have hltM : r_mid < r_a1 := by dsimp only [r_a1]; linarith
    dsimp only [Φ_A, Function.comp_apply, Ψ_A, preA]
    rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, childBAnn_euc4Snd_mk, childBAnn_euc4Fst_mk, hρ32]
    dsimp only [c_A, B_A, v_proj]
    simp only [hnormM, hltM, ↓reduceIte, hs3, sub_self, zero_smul, one_smul, zero_add,
      div_self (by linarith : r_mid ≠ 0), ContinuousLinearMap.comp_apply, smul_apply]
  · intro z hz
    have hz1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hz2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have hzw : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    let v := ρ (euc4FstCLM z)
    let w := euc4SndCLM z
    have hv_norm : ‖v‖ = r_of ‖euc4FstCLM z‖ := hρ_norm (euc4FstCLM z) hz1 hz2
    have hv_lo : r_mid ≤ ‖v‖ := by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz1, hz2, hRout]
    have hv_hi : ‖v‖ ≤ R_out := by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz1, hz2, hRout]
    have hp2 : (euc4ToEuc2Prod (Φ_A z)).2 = v := by
      change euc4SndCLM (Ψ_A (preA z)) = v; rw [childBAnn_euc4Snd_mk]; exact childBAnn_euc4Snd_mk _ _
    have hp1 : (euc4ToEuc2Prod (Φ_A z)).1 = c_A v + B_A v w := by
      change euc4FstCLM (Ψ_A (preA z)) = _; dsimp only [Ψ_A, preA]
      rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, childBAnn_euc4Fst_mk]
    refine ⟨hp2 ▸ hv_lo, hp2 ▸ hv_hi, fun hlt => by
        have hlt' : ‖euc4FstCLM z‖ < 3 / 2 := hlt
        rw [hp2, hv_norm]; dsimp only [r_of]; nlinarith [hz1, hlt', hRout], ?_⟩
    rw [hp1]
    by_cases hlt : ‖v‖ < r_a1
    · right
      have hv_ne0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
      refine ⟨v_proj v, hvproj_norm v hv_ne0, c_A v,
        ⟨1 - s_3 v, s_3 v, by linarith [(hs3_01 v).2], (hs3_01 v).1, by ring, rfl⟩, ?_⟩
      rw [add_sub_cancel_left]
      dsimp only [B_A]; simp only [hlt, ↓reduceIte]
      have hmem : euc2ProdToEuc4 (q_ex, s_3 v • v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
        ⟨(q_ex, s_3 v • v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
          mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (hs3_01 v).1]
            exact (mul_le_of_le_one_left (norm_nonneg v) (hs3_01 v).2).trans (hv_hi.trans hRout_le))⟩, rfl⟩
      have hATn : ‖A_T (s_3 v • v)‖ ≤ M_T :=
        (childBAnn_opNorm_fst_inl _).trans (hBox_est _ hmem).2
      change ‖δ_tor • A_T (s_3 v • v) (L_end w)‖ ≤ M_T * δ_tor
      rw [norm_smul, Real.norm_of_nonneg hδtor0.le]
      calc δ_tor * ‖A_T (s_3 v • v) (L_end w)‖
          ≤ δ_tor * (‖A_T (s_3 v • v)‖ * ‖L_end w‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hδtor0.le
        _ ≤ δ_tor * (M_T * 1) := by
            rw [hLend_norm w]; gcongr
        _ = M_T * δ_tor := by ring
    · left
      have hs30 : s_3 v = 0 := hs3_zero v (by linarith [not_lt.mp hlt])
      have hc_eq : c_A v = a_exit := by dsimp only [c_A]; rw [hs30, sub_zero, one_smul, zero_smul, add_zero]
      rw [hc_eq, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      dsimp only [B_A]; simp only [hlt, ↓reduceIte]
      dsimp only [B_rot]
      have hwn : ‖tgReflY2D flipW w‖ ≤ 1 := by
        rw [tgReflY2D_norm]; exact hzw
      by_cases hs2 : r_a2 - Δ_A / 8 ≤ ‖v‖
      · have hs20 : s_2 v = 0 := hs2_zero v hs2
        rw [hs20, hγ_0 0 le_rfl]
        simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, norm_smul]
        have hw0 : 0 ≤ w_sc v := by dsimp only [w_sc]; nlinarith [hs1_01 v, hδtor0, hδout0]
        have hwle : w_sc v ≤ δ_out := by dsimp only [w_sc]; nlinarith [hs1_01 v, hδtor_out]
        rw [Real.norm_of_nonneg hw0]
        exact (mul_le_of_le_one_right hw0 hwn).trans hwle
      · have hs10 : s_1 v = 0 := hs1_zero v (by linarith [not_le.mp hs2])
        have hw_eq : w_sc v = δ_tor := by dsimp only [w_sc]; rw [hs10, sub_zero, one_mul, zero_mul, add_zero]
        rw [hw_eq]
        simp only [ContinuousLinearMap.comp_apply, smul_apply, norm_smul,
          Real.norm_of_nonneg hδtor0.le]
        calc δ_tor * ‖γ_GL (s_2 v) (tgReflY2D flipW w)‖
            ≤ δ_tor * (‖γ_GL (s_2 v)‖ * ‖tgReflY2D flipW w‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hδtor0.le
          _ ≤ δ_tor * (C_GL * 1) := by gcongr; exact hγ_bd _
          _ ≤ δ_out := by linarith [hδtor_CGL]

/-- **Phase BC Seam Bridge Model (`cdx25p1_seamPhaseBC_regular`)**:
Unifies the normal blend `ψ` (`ChildBAnn_02A1.childBAnn_seamTransition_normalBlend_diffeo`) and
Taylor homotopy into exact `T` via `r2b_injOn_open_nhds_of_compact` on `K_BC = {0} × {r_end ≤ ‖v‖ ≤ r_mid}`! -/
theorem cdx25p1_seamPhaseBC_regular
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 q_ex : Euc 2} {δ_0 ε_0 c_A M_T M_st r_end r_mid_1 r_mid : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hcA : 0 < c_A) (hMT1 : 1 ≤ M_T)
    (hMst1 : 1 ≤ M_st) (hMst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st)
    (hqex : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2))
    (hrend : 1 < r_end) (hrm1 : r_end < r_mid_1) (hrm : r_mid_1 < r_mid) (hrm_le : r_mid ≤ 1 + ε_0)
    (hBox_est : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
      ‖fderiv ℝ T q‖ ≤ M_T)
    (hDeriv_bd : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) -
        ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v‖ ≤
        2 * M_T * (‖q_ex - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2))
    (hSmall_B1 : M_T * (‖q_ex - p_0‖ + (r_mid - 1)) ≤ min (1 / 8) (c_A / (32 * M_T)))
    (hSmall_B2 : (2 * M_st / (r_mid - r_mid_1)) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8)
    (L_end : Euc 2 →L[ℝ] Euc 2)
    (hLend_bij : Function.Bijective L_end) (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖) :
    let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
      euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
    ∃ δ_BC : ℝ, 0 < δ_BC ∧
      ∀ {δ_tor : ℝ}, 0 < δ_tor → δ_tor ≤ δ_BC →
        ∃ (U_BC : Set Euc4) (Φ_BC : Euc4 → Euc4),
          IsOpen U_BC ∧ cdx25B_annulus ⊆ U_BC ∧
          ContDiffOn ℝ ∞ Φ_BC U_BC ∧
          (∀ z ∈ U_BC, Function.Bijective (fderiv ℝ Φ_BC z)) ∧
          Set.InjOn Φ_BC cdx25B_annulus ∧
          (∀ q : attachingRegion,
            Φ_BC (handleToEuc4 q.1) =
              euc2ProdToEuc4
                (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1))) +
                  δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1),
                 r_mid • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            Φ_BC (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) ∧
          (∀ z ∈ cdx25B_annulus,
            let r_z := r_mid - 2 * (r_mid - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)
            let v_z := (r_z / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1
            let p := euc4ToEuc2Prod (Φ_BC z)
            ‖p.1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * M_T * δ_tor ∧
            ‖p.2 - v_z‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor ∧
            ‖p.2‖ ≤ r_mid ∧
            (r_z ≤ r_end + (r_mid_1 - r_end) / 4 →
              Φ_BC z = T (euc2ProdToEuc4 (q_ex + δ_tor • L_end (euc4ToEuc2Prod z).2, v_z)))) := by
  intro A_T
  let Δ_B : ℝ := r_mid - r_mid_1
  let Δ_C : ℝ := r_mid_1 - r_end
  have hΔB : 0 < Δ_B := sub_pos.mpr hrm
  have hΔC : 0 < Δ_C := sub_pos.mpr hrm1
  have hψ_res :=
    childBAnn_seamTransition_normalBlend_diffeo T hWt_open hT_cd hBox_sub
      hδ0 hε0 hMT1 hMst1 hMst (Metric.closedBall_subset_closedBall (by linarith) hqex)
      (by linarith) hrm hrm_le (fun v hv => (hDeriv_bd v hv).2.1) (fun v hv => (hDeriv_bd v hv).2.2)
      (hSmall_B1.trans (min_le_left _ _)) hSmall_B2
  let χ_B : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_mid_1 + Δ_B / 4)) / (Δ_B / 2))
  let ψ : Euc 2 → Euc 2 := fun v => v + χ_B v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v)
  change ContDiffOn ℝ ∞ ψ (Metric.ball (0 : Euc 2) (1 + 2 * ε_0)) ∧
    (∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ‖fderiv ℝ (fun w => ψ w - w) v‖ ≤ 1 / 4 ∧
      (∀ h : Euc 2, (3 / 4 : ℝ) * ‖h‖ ≤ ‖fderiv ℝ ψ v h‖) ∧
      Function.Bijective (fderiv ℝ ψ v)) ∧
    (∀ v₁ ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ v₂ ∈ Metric.closedBall (0 : Euc 2) r_mid,
      (3 / 4 : ℝ) * ‖v₁ - v₂‖ ≤ ‖ψ v₁ - ψ v₂‖) ∧
    (∀ v : Euc 2, ‖v‖ ≤ r_mid_1 + Δ_B / 4 → ψ v = euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))) ∧
    (∀ v : Euc 2, r_mid - Δ_B / 4 ≤ ‖v‖ → ψ v = v) ∧
    (∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ‖ψ v - v‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) at hψ_res
  obtain ⟨hψ_cd, hψ_fd, hψ_bilip, hψ_lo, hψ_hi, hψ_err⟩ := hψ_res
  let χ_C : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_end + Δ_C / 4)) / (Δ_C / 2))
  have hχC := childBAnn_radialCutoff_props (r_a := r_end + Δ_C / 4) (r_b := r_mid_1 - Δ_C / 4) (M_st := M_st)
    (by linarith) (by dsimp only [Δ_C]; linarith) hMst (by linarith)
  rw [show (r_mid_1 - Δ_C / 4) - (r_end + Δ_C / 4) = Δ_C / 2 by dsimp only [Δ_C]; ring] at hχC
  change ContDiff ℝ ∞ χ_C ∧ (∀ v : Euc 2, 0 ≤ χ_C v ∧ χ_C v ≤ 1) ∧
    (∀ v : Euc 2, ‖v‖ ≤ r_end + Δ_C / 4 → χ_C v = 1) ∧
    (∀ v : Euc 2, r_mid_1 - Δ_C / 4 ≤ ‖v‖ → χ_C v = 0) ∧
    (∀ v : Euc 2, ‖fderiv ℝ χ_C v‖ ≤ M_st / (Δ_C / 2)) at hχC
  obtain ⟨hχC_cd, hχC_01, hχC_1, hχC_0, _⟩ := hχC
  -- Define unified smooth map `H_BC(ξ, v)` on `U_0`:
  let H_BC : Euc4 → Euc4 := fun z =>
    let ξ := euc4FstCLM z
    let v := euc4SndCLM z
    euc2ProdToEuc4
      (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ +
        χ_C v • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ),
       ψ v + χ_C v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
          euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))))
  let U_0 : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < δ_0 / 2 ∧ ‖euc4SndCLM z‖ < 1 + 2 * ε_0}
  have hU0_open : IsOpen U_0 :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hqex_add : ∀ z ∈ U_0, euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z) ∈ W_t := fun z hz => by
    refine hBox_sub ⟨(q_ex + euc4FstCLM z, euc4SndCLM z), ⟨?_, mem_closedBall_zero_iff.mpr hz.2.le⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith [show ‖q_ex - p_0‖ ≤ δ_0 / 2 by simpa [Metric.mem_closedBall, dist_eq_norm] using hqex, hz.1])
  have hqex_v : ∀ z ∈ U_0, euc2ProdToEuc4 (q_ex, euc4SndCLM z) ∈ W_t := fun z hz =>
    hBox_sub ⟨(q_ex, euc4SndCLM z), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
      mem_closedBall_zero_iff.mpr hz.2.le⟩, rfl⟩
  have hTfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (m := ∞) (by simp)
  have hHBC_cd : ContDiffOn ℝ ∞ H_BC U_0 := by
    have hmap0 : ContDiff ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (q_ex, euc4SndCLM z)) :=
      euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk euc4SndCLM.contDiff)
    have hmap1 : ContDiff ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z)) :=
      euc2ProdToEuc4CLM.contDiff.comp ((contDiff_const.add euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
    have hT0 : ContDiffOn ℝ ∞ (fun z => T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) U_0 :=
      hT_cd.comp hmap0.contDiffOn hqex_v
    have hT1 : ContDiffOn ℝ ∞ (fun z => T (euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z))) U_0 :=
      hT_cd.comp hmap1.contDiffOn hqex_add
    have hAT_z : ContDiffOn ℝ ∞ (fun z => A_T (euc4SndCLM z) (euc4FstCLM z)) U_0 := by
      have hfd_z : ContDiffOn ℝ ∞ (fun z => fderiv ℝ T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) U_0 :=
        hTfd_cd.comp hmap0.contDiffOn hqex_v
      exact euc4FstCLM.contDiff.comp_contDiffOn
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc4) (F := Euc4)).contDiff.comp_contDiffOn
          (hfd_z.prodMk (childBAnnInl4.contDiff.comp euc4FstCLM.contDiff).contDiffOn))
    have hχz : ContDiffOn ℝ ∞ (fun z => χ_C (euc4SndCLM z)) U_0 :=
      (hχC_cd.comp euc4SndCLM.contDiff).contDiffOn
    have hψz : ContDiffOn ℝ ∞ (fun z => ψ (euc4SndCLM z)) U_0 :=
      hψ_cd.comp euc4SndCLM.contDiff.contDiffOn fun z hz => mem_ball_zero_iff.mpr hz.2
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((((euc4FstCLM.contDiff.comp_contDiffOn hT0).add hAT_z).add
        (hχz.smul (((euc4FstCLM.contDiff.comp_contDiffOn hT1).sub (euc4FstCLM.contDiff.comp_contDiffOn hT0)).sub hAT_z))).prodMk
      (hψz.add (hχz.smul ((euc4SndCLM.contDiff.comp_contDiffOn hT1).sub (euc4SndCLM.contDiff.comp_contDiffOn hT0)))))
  -- Compact core `K_BC := {0} × {r_end ≤ ‖v‖ ≤ r_mid}`:
  let K_BC : Set Euc4 := euc2ProdToEuc4 '' ({(0 : Euc 2)} ×ˢ {v : Euc 2 | r_end ≤ ‖v‖ ∧ ‖v‖ ≤ r_mid})
  have hKBC_cpt : IsCompact K_BC :=
    (isCompact_singleton.prod
      ((isCompact_closedBall (0 : Euc 2) r_mid).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun _ hv => mem_closedBall_zero_iff.mpr hv.2)).image euc2ProdToEuc4CLM.continuous
  have hHBC_zero : ∀ v : Euc 2, H_BC (euc2ProdToEuc4 (0, v)) =
      euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))), ψ v) := fun v => by
    dsimp only [H_BC]
    simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, add_zero, map_zero, sub_self, smul_zero]
  have hKBC_inj : Set.InjOn H_BC K_BC := by
    rintro _ ⟨⟨_, v₁⟩, ⟨rfl, _, hv1⟩, rfl⟩ _ ⟨⟨_, v₂⟩, ⟨rfl, _, hv2⟩, rfl⟩ hEq
    rw [hHBC_zero, hHBC_zero] at hEq
    have hψeq : ψ v₁ = ψ v₂ := by
      have := congrArg euc4SndCLM hEq
      simpa only [childBAnn_euc4Snd_mk] using this
    have hv_eq : v₁ = v₂ := by
      have hlip := hψ_bilip v₁ (mem_closedBall_zero_iff.mpr hv1) v₂ (mem_closedBall_zero_iff.mpr hv2)
      rw [hψeq, sub_self, norm_zero] at hlip
      have h0 : ‖v₁ - v₂‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    rw [hv_eq]
  -- Exact `fderiv ℝ H_BC (0, v)` bijectivity on `K_BC`!
  have hKBC_bij : ∀ z ∈ K_BC, Function.Bijective (fderiv ℝ H_BC z) := by
    rintro _ ⟨⟨_, v⟩, ⟨rfl, hv1, hv2⟩, rfl⟩
    let z0 : Euc4 := euc2ProdToEuc4 (0, v)
    have hz0U : z0 ∈ U_0 := ⟨by rw [childBAnn_euc4Fst_mk, norm_zero]; positivity,
      by rw [childBAnn_euc4Snd_mk]; linarith⟩
    have hv_eps : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) := mem_closedBall_zero_iff.mpr (hv2.trans hrm_le)
    have hqv_box : euc2ProdToEuc4 (q_ex, v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
      ⟨(q_ex, v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex, hv_eps⟩, rfl⟩
    have hH_d := (hHBC_cd.contDiffAt (hU0_open.mem_nhds hz0U)).differentiableAt (by simp)
    have hT_d : HasFDerivAt T (fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (euc2ProdToEuc4 (q_ex, v)) := by
      have h := ((hT_cd.contDiffAt (hWt_open.mem_nhds (hqex_v z0 hz0U))).differentiableAt (by simp)).hasFDerivAt
      rwa [childBAnn_euc4Snd_mk] at h
    have hψ_d := ((hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith : ‖v‖ < 1 + 2 * ε_0)))).differentiableAt (by simp)).hasFDerivAt
    -- Directional derivatives along `childBAnnInl4 hξ` and `childBAnnInr4 hv`:
    have hInl_1 : HasFDerivAt (fun ξ : Euc 2 => euc4FstCLM (H_BC (euc2ProdToEuc4 (ξ, v)))) (A_T v) 0 := by
      have hEq : (fun ξ : Euc 2 => euc4FstCLM (H_BC (euc2ProdToEuc4 (ξ, v)))) =
          fun ξ => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ +
            χ_C v • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
              euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ) := by
        funext ξ; dsimp only [H_BC]; simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
      rw [hEq]
      have hTd_ξ : HasFDerivAt (fun ξ : Euc 2 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v)))) (A_T v) 0 := by
        have hT0 : HasFDerivAt T (fderiv ℝ T (euc2ProdToEuc4 (q_ex + 0, v))) (euc2ProdToEuc4 (q_ex + 0, v)) := by
          rwa [add_zero]
        have h1 := euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) (hT0.comp (0 : Euc 2) (childBAnn_hasFDerivAt_prod_inl q_ex v 0))
        rw [add_zero] at h1; exact h1
      have hrem : HasFDerivAt (fun ξ : Euc 2 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ) (0 : Euc 2 →L[ℝ] Euc 2) 0 := by
        have hsub := (hTd_ξ.sub_const (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))))).sub (A_T v).hasFDerivAt
        exact hsub.congr_fderiv (sub_self (A_T v))
      have hsum := ((A_T v).hasFDerivAt.const_add (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))))).add (hrem.const_smul (χ_C v))
      exact hsum.congr_fderiv (by simp only [smul_zero, add_zero])
    have hInl_2 : HasFDerivAt (fun ξ : Euc 2 => euc4SndCLM (H_BC (euc2ProdToEuc4 (ξ, v))))
        (χ_C v • (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4))) 0 := by
      have hEq : (fun ξ : Euc 2 => euc4SndCLM (H_BC (euc2ProdToEuc4 (ξ, v)))) =
          fun ξ => ψ v + χ_C v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
            euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))) := by
        funext ξ; dsimp only [H_BC]; simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
      rw [hEq]
      have hTd_ξ : HasFDerivAt (fun ξ : Euc 2 => euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))))
          (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)) 0 := by
        have hT0 : HasFDerivAt T (fderiv ℝ T (euc2ProdToEuc4 (q_ex + 0, v))) (euc2ProdToEuc4 (q_ex + 0, v)) := by
          rwa [add_zero]
        have h1 := euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hT0.comp (0 : Euc 2) (childBAnn_hasFDerivAt_prod_inl q_ex v 0))
        rw [add_zero] at h1; exact h1
      exact ((hTd_ξ.sub_const _).const_smul (χ_C v)).const_add (ψ v)
    have hInr_1 : HasFDerivAt (fun w : Euc 2 => euc4FstCLM (H_BC (euc2ProdToEuc4 (0, w))))
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) v := by
      have hEq : (fun w : Euc 2 => euc4FstCLM (H_BC (euc2ProdToEuc4 (0, w)))) =
          fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) := by
        funext w; rw [hHBC_zero, childBAnn_euc4Fst_mk]
      rw [hEq]
      exact euc4FstCLM.hasFDerivAt.comp v (hT_d.comp v (childBAnn_hasFDerivAt_prod_inr q_ex v))
    have hInr_2 : HasFDerivAt (fun w : Euc 2 => euc4SndCLM (H_BC (euc2ProdToEuc4 (0, w))))
        (fderiv ℝ ψ v) v := by
      have hEq : (fun w : Euc 2 => euc4SndCLM (H_BC (euc2ProdToEuc4 (0, w)))) = ψ := by
        funext w; rw [hHBC_zero, childBAnn_euc4Snd_mk]
      rw [hEq]; exact hψ_d
    suffices hinj : Function.Injective (fderiv ℝ H_BC z0) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]; intro h hh
    let hξ := euc4FstCLM h
    let hv := euc4SndCLM h
    have hh_split : h = childBAnnInl4 hξ + childBAnnInr4 hv := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4CLM (hξ, hv) =
        euc2ProdToEuc4CLM (hξ, 0) + euc2ProdToEuc4CLM (0, hv)
      rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
    have hinl0 : HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (x, v)) childBAnnInl4 0 := by
      have h0 := childBAnn_hasFDerivAt_prod_inl (0 : Euc 2) v 0
      simpa only [zero_add] using h0
    have hH_d0 : HasFDerivAt H_BC (fderiv ℝ H_BC z0) (euc2ProdToEuc4 (0, v)) := hH_d.hasFDerivAt
    have hH_inl : HasFDerivAt (fun x : Euc 2 => H_BC (euc2ProdToEuc4 (x, v)))
        ((fderiv ℝ H_BC z0).comp childBAnnInl4) 0 := by
      simpa only [Function.comp_def] using hH_d0.comp (0 : Euc 2) hinl0
    have hH_inr : HasFDerivAt (fun w : Euc 2 => H_BC (euc2ProdToEuc4 (0, w)))
        ((fderiv ℝ H_BC z0).comp childBAnnInr4) v := by
      simpa only [Function.comp_def] using hH_d0.comp v (childBAnn_hasFDerivAt_prod_inr 0 v)
    have hcomp_inl1 := (HasFDerivAt.comp (0 : Euc 2) euc4FstCLM.hasFDerivAt hH_inl).unique hInl_1
    have hcomp_inl2 := (HasFDerivAt.comp (0 : Euc 2) euc4SndCLM.hasFDerivAt hH_inl).unique hInl_2
    have hcomp_inr1 := (HasFDerivAt.comp v euc4FstCLM.hasFDerivAt hH_inr).unique hInr_1
    have hcomp_inr2 := (HasFDerivAt.comp v euc4SndCLM.hasFDerivAt hH_inr).unique hInr_2
    have hrow1 : A_T v hξ + (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) hv = 0 := by
      have h0 : euc4FstCLM (fderiv ℝ H_BC z0 h) = 0 := by rw [hh, map_zero]
      rw [hh_split, map_add, map_add] at h0
      have e1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L hξ) hcomp_inl1
      have e2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L hv) hcomp_inr1
      simp only [ContinuousLinearMap.comp_apply] at e1 e2
      rw [e1, e2] at h0; exact h0
    have hrow2 : χ_C v • (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)) hξ +
        fderiv ℝ ψ v hv = 0 := by
      have h0 : euc4SndCLM (fderiv ℝ H_BC z0 h) = 0 := by rw [hh, map_zero]
      rw [hh_split, map_add, map_add] at h0
      have e1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L hξ) hcomp_inl2
      have e2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L hv) hcomp_inr2
      simp only [ContinuousLinearMap.comp_apply, smul_apply] at e1 e2
      rw [e1, e2] at h0; exact h0
    have h1_bd : c_A * ‖hξ‖ ≤ (c_A / (32 * M_T)) * ‖hv‖ := by
      have hA_eq : A_T v hξ = -(euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) hv :=
        eq_neg_of_add_eq_zero_left hrow1
      have hca : c_A * ‖hξ‖ ≤ ‖A_T v hξ‖ := (hBox_est _ hqv_box).1 hξ
      rw [hA_eq, norm_neg] at hca
      have hmax_le : max 0 (‖v‖ - 1) ≤ r_mid - 1 := max_le (by linarith) (by linarith)
      have hnr : ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤ c_A / (32 * M_T) :=
        ((hDeriv_bd v hv_eps).1.trans (by gcongr)).trans (hSmall_B1.trans (min_le_right _ _))
      exact hca.trans ((ContinuousLinearMap.le_opNorm _ hv).trans (mul_le_mul_of_nonneg_right hnr (norm_nonneg hv)))
    have h2_bd : (3 / 4 : ℝ) * ‖hv‖ ≤ M_T * ‖hξ‖ := by
      have hψ_eq : fderiv ℝ ψ v hv =
          -(χ_C v • (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)) hξ) :=
        eq_neg_of_add_eq_zero_right hrow2
      have h34 : (3 / 4 : ℝ) * ‖hv‖ ≤ ‖fderiv ℝ ψ v hv‖ := (hψ_fd v (mem_closedBall_zero_iff.mpr hv2)).2.1 hv
      rw [hψ_eq, norm_neg, norm_smul, Real.norm_of_nonneg (hχC_01 v).1] at h34
      have hsn : ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)‖ ≤ M_T :=
        (childBAnn_opNorm_snd_inl _).trans (hBox_est _ hqv_box).2
      calc (3 / 4 : ℝ) * ‖hv‖ ≤ χ_C v * ‖(euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)) hξ‖ := h34
        _ ≤ 1 * (M_T * ‖hξ‖) := mul_le_mul (hχC_01 v).2
            ((ContinuousLinearMap.le_opNorm _ hξ).trans (mul_le_mul_of_nonneg_right hsn (norm_nonneg hξ)))
            (norm_nonneg _) zero_le_one
        _ = M_T * ‖hξ‖ := one_mul _
    have hξ_le : ‖hξ‖ ≤ ‖hv‖ / (32 * M_T) := by
      have h3 : c_A * ‖hξ‖ ≤ c_A * (‖hv‖ / (32 * M_T)) := by
        simpa only [div_mul_eq_mul_div, mul_div_assoc] using h1_bd
      exact le_of_mul_le_mul_left h3 hcA
    have hMξ : M_T * ‖hξ‖ ≤ ‖hv‖ / 32 := by
      have h1 := mul_le_mul_of_nonneg_left hξ_le (by linarith : (0 : ℝ) ≤ M_T)
      have h2 : M_T * (‖hv‖ / (32 * M_T)) = ‖hv‖ / 32 := by field_simp [show M_T ≠ 0 by linarith]
      linarith
    have hv0 : hv = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg hv))
    have hξ0 : hξ = 0 := by
      rw [hv0, norm_zero, zero_div] at hξ_le
      exact norm_eq_zero.mp (le_antisymm hξ_le (norm_nonneg hξ))
    rw [hh_split, hξ0, hv0, map_zero, map_zero, add_zero]
  -- Open bijective domain + compact local injectivity extension (`r2b_injOn_open_nhds_of_compact`)!
  let U_bij : Set Euc4 := U_0 ∩ {z : Euc4 | Function.Bijective (fderiv ℝ H_BC z)}
  have hUbij_open : IsOpen U_bij := childBAnn_isOpen_bij_fderiv4D hU0_open hHBC_cd
  have hKBC_sub : K_BC ⊆ U_bij := fun z hz => by
    obtain ⟨⟨_, v⟩, ⟨rfl, _, hv2⟩, rfl⟩ := hz
    exact ⟨⟨by rw [childBAnn_euc4Fst_mk, norm_zero]; positivity,
      by rw [childBAnn_euc4Snd_mk]; linarith⟩, hKBC_bij _ ⟨(0, v), ⟨rfl, by assumption, hv2⟩, rfl⟩⟩
  obtain ⟨r_inj, hr_inj0, hTh_sub, hTh_inj⟩ :=
    r2b_injOn_open_nhds_of_compact (M := Euc4) hUbij_open hKBC_cpt hKBC_sub
      (hHBC_cd.mono inter_subset_left).contMDiffOn
      (fun z hz => by simpa using hz.2) hKBC_inj
  let δ_BC : ℝ := min (r_inj / 2) (min (δ_0 / 4) (Δ_B / (16 * M_T)))
  refine ⟨δ_BC, lt_min (half_pos hr_inj0) (lt_min (by positivity) (by positivity)), ?_⟩
  intro δ_tor hδtor0 hδtor_le
  have hδ_rinj : δ_tor < r_inj := hδtor_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_inj0))
  have hδ_δ0 : δ_tor ≤ δ_0 / 4 := hδtor_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_ΔB : M_T * δ_tor ≤ Δ_B / 16 := by
    have h1 : δ_tor ≤ Δ_B / (16 * M_T) := hδtor_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ M_T)
    have h3 : M_T * (Δ_B / (16 * M_T)) = Δ_B / 16 := by field_simp [show M_T ≠ 0 by linarith]
    linarith
  -- Radial reversal `ρ_BC : 1 ≤ ‖u‖ ≤ 3/2 → r_end ≤ ‖v‖ ≤ r_mid`:
  obtain ⟨hUρ_open, hUρ_sub, hρ_cd, hρ_bij, hρ_inj, hρ_norm⟩ :=
    cdx25p1_radialReverse2D_regular (by linarith : 0 < r_end) (by linarith : r_end < r_mid)
  let r_of : ℝ → ℝ := fun s => r_mid - 2 * (r_mid - r_end) * (s - 1)
  let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
  let Uρ : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
  let preBC : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), ρ (euc4FstCLM z))
  let Φ_BC : Euc4 → Euc4 := H_BC ∘ preBC
  let U_BC : Set Euc4 := euc4FstCLM ⁻¹' Uρ ∩ preBC ⁻¹' U_bij
  have hpre_cont : ContinuousOn preBC (euc4FstCLM ⁻¹' Uρ) :=
    euc2ProdToEuc4CLM.continuous.comp_continuousOn
      (((continuous_const (y := δ_tor)).smul (L_end.continuous.comp euc4SndCLM.continuous)).continuousOn.prodMk
        (hρ_cd.continuousOn.comp euc4FstCLM.continuous.continuousOn fun _ hz => hz))
  have hUBC_open : IsOpen U_BC :=
    hpre_cont.isOpen_inter_preimage (hUρ_open.preimage euc4FstCLM.continuous) hUbij_open
  have hAnn_Th : ∀ z ∈ cdx25B_annulus, preBC z ∈ Metric.thickening r_inj K_BC := fun z hz => by
    have hz1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hz2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have hzw : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    have hv_norm := hρ_norm (euc4FstCLM z) hz1 hz2
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (0, ρ (euc4FstCLM z)),
      ⟨(0, ρ (euc4FstCLM z)), ⟨rfl, by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz1, hz2, hrm1, hrm],
        by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz1, hz2, hrm1, hrm]⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, show preBC z - euc2ProdToEuc4 (0, ρ (euc4FstCLM z)) =
        euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), 0) by
      change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
      rw [← map_sub]; congr 1; exact Prod.ext (sub_zero _) (sub_self _)]
    have hsq := childBAnn_euc2ProdToEuc4_norm_eq (δ_tor • L_end (euc4SndCLM z)) 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    have hn : ‖euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), 0)‖ = δ_tor * ‖euc4SndCLM z‖ := by
      have h1 : ‖δ_tor • L_end (euc4SndCLM z)‖ = δ_tor * ‖euc4SndCLM z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
      rw [h1] at hsq
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), 0)),
        mul_nonneg hδtor0.le (norm_nonneg (euc4SndCLM z))]
    rw [hn]
    exact (mul_le_of_le_one_right hδtor0.le hzw).trans_lt hδ_rinj
  have hAnn_UBC : cdx25B_annulus ⊆ U_BC := fun z hz =>
    ⟨hUρ_sub ⟨hz.1, hz.2.1⟩, hTh_sub (hAnn_Th z hz)⟩
  have hpre_cd : ContDiffOn ℝ ∞ preBC U_BC :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (((contDiffOn_const (c := δ_tor)).smul (L_end.contDiff.comp euc4SndCLM.contDiff).contDiffOn).prodMk
        (hρ_cd.comp euc4FstCLM.contDiff.contDiffOn fun (_ : Euc4) (hz : _ ∈ U_BC) => hz.1))
  have hΦ_cd : ContDiffOn ℝ ∞ Φ_BC U_BC :=
    (hHBC_cd.mono inter_subset_left).comp hpre_cd fun _ hz => hz.2
  have hΦ_bij : ∀ z ∈ U_BC, Function.Bijective (fderiv ℝ Φ_BC z) := fun z hz => by
    have hHd := ((hHBC_cd.mono inter_subset_left).contDiffAt (hUbij_open.mem_nhds hz.2)).differentiableAt (by simp)
    have hpd := (hpre_cd.contDiffAt (hUBC_open.mem_nhds hz)).differentiableAt (by simp)
    have hpre_bij : Function.Bijective (fderiv ℝ preBC z) := by
      suffices hinj : Function.Injective (fderiv ℝ preBC z) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hρd := ((hρ_cd.contDiffAt (hUρ_open.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
      have hd : HasFDerivAt preBC (euc2ProdToEuc4CLM.comp
          (((δ_tor • L_end).comp euc4SndCLM).prod ((fderiv ℝ ρ (euc4FstCLM z)).comp euc4FstCLM))) z :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp z
          (((δ_tor • L_end).hasFDerivAt.comp z euc4SndCLM.hasFDerivAt).prodMk (hρd.comp z euc4FstCLM.hasFDerivAt))
      rw [hd.fderiv, injective_iff_map_eq_zero]; intro h hh
      have h1 := congrArg euc4FstCLM hh
      have h2 := congrArg euc4SndCLM hh
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply, map_zero] at h1 h2
      change euc4FstCLM (euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM h), (fderiv ℝ ρ (euc4FstCLM z)) (euc4FstCLM h))) = 0 at h1
      change euc4SndCLM (euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM h), (fderiv ℝ ρ (euc4FstCLM z)) (euc4FstCLM h))) = 0 at h2
      rw [childBAnn_euc4Fst_mk] at h1
      rw [childBAnn_euc4Snd_mk] at h2
      have hf0 : euc4FstCLM h = 0 := (injective_iff_map_eq_zero _).mp (hρ_bij _ hz.1).1 _ h2
      have hs0 : euc4SndCLM h = 0 :=
        (injective_iff_map_eq_zero _).mp hLend_bij.1 _ ((smul_eq_zero.mp h1).resolve_left hδtor0.ne')
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = 0
      rw [hf0, hs0]; exact map_zero euc2ProdToEuc4CLM
    change Function.Bijective (fderiv ℝ (H_BC ∘ preBC) z)
    rw [fderiv_comp z hHd hpd]
    exact hz.2.2.comp hpre_bij
  have hΦ_inj : Set.InjOn Φ_BC cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hpre_eq := hTh_inj (hAnn_Th z₁ hz₁) (hAnn_Th z₂ hz₂) hEq
    have h1 := congrArg euc4FstCLM hpre_eq
    have h2 := congrArg euc4SndCLM hpre_eq
    simp only [preBC, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk] at h1 h2
    have hu_eq := hρ_inj ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩ h2
    have hw_eq := hLend_bij.1 (smul_right_injective (Euc 2) hδtor0.ne' h1)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hw_eq)
  refine ⟨U_BC, Φ_BC, hUBC_open, hAnn_UBC, hΦ_cd, hΦ_bij, hΦ_inj, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hρ1 : ρ q.1.1.1 = r_mid • q.1.1.1 := by dsimp only [ρ, r_of]; rw [hu1]; simp
    have hnormM : ‖r_mid • (q.1.1 : Euc 2)‖ = r_mid := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have hχ0 : χ_C (r_mid • q.1.1.1) = 0 := hχC_0 _ (by rw [hnormM]; dsimp only [Δ_C]; linarith)
    have hψM : ψ (r_mid • q.1.1.1) = r_mid • q.1.1.1 := hψ_hi _ (by rw [hnormM]; linarith)
    dsimp only [Φ_BC, Function.comp_apply, preBC]
    have hfst : euc4FstCLM (handleToEuc4 q.1) = q.1.1.1 := childBAnn_euc4Fst_mk _ _
    have hsnd : euc4SndCLM (handleToEuc4 q.1) = q.1.2.1 := childBAnn_euc4Snd_mk _ _
    rw [hfst, hsnd, hρ1]; dsimp only [H_BC]
    simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hχ0, zero_smul, add_zero, hψM, map_smul]
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hnorm32 : ‖(3 / 2 : ℝ) • (q.1.1 : Euc 2)‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have hρ32 : ρ ((3 / 2 : ℝ) • q.1.1.1) = r_end • q.1.1.1 := by
      dsimp only [ρ, r_of]; rw [hnorm32, smul_smul]; congr 1; ring
    have hnormE : ‖r_end • (q.1.1 : Euc 2)‖ = r_end := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have hχ1 : χ_C (r_end • q.1.1.1) = 1 := hχC_1 _ (by rw [hnormE]; linarith)
    have hψE : ψ (r_end • q.1.1.1) = euc4SndCLM (T (euc2ProdToEuc4 (q_ex, r_end • q.1.1.1))) :=
      hψ_lo _ (by rw [hnormE]; linarith)
    dsimp only [Φ_BC, Function.comp_apply, preBC]
    rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hρ32]; dsimp only [H_BC]
    simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hχ1, one_smul, hψE]
    rw [show euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_end • q.1.1.1))) + A_T (r_end • q.1.1.1) (δ_tor • L_end q.1.2.1) +
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_end • q.1.1.1))) - A_T (r_end • q.1.1.1) (δ_tor • L_end q.1.2.1)) =
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) by abel,
      show euc4SndCLM (T (euc2ProdToEuc4 (q_ex, r_end • q.1.1.1))) +
        (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) -
          euc4SndCLM (T (euc2ProdToEuc4 (q_ex, r_end • q.1.1.1)))) =
        euc4SndCLM (T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) by abel]
    exact euc2ProdToEuc4_euc4ToEuc2Prod _
  · intro z hz
    have hz1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hz2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have hzw : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    let v_z := ρ (euc4FstCLM z)
    let ξ := δ_tor • L_end (euc4SndCLM z)
    have hξ_norm : ‖ξ‖ ≤ δ_tor := by
      dsimp only [ξ]; rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
      exact mul_le_of_le_one_right hδtor0.le hzw
    have hv_norm : ‖v_z‖ = r_of ‖euc4FstCLM z‖ := hρ_norm (euc4FstCLM z) hz1 hz2
    have hv_lo : r_end ≤ ‖v_z‖ := by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz1, hz2, hrm1, hrm]
    have hv_hi : ‖v_z‖ ≤ r_mid := by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz1, hz2, hrm1, hrm]
    -- Mean-value Lipschitz bound `‖T(q_ex + ξ, v_z) - T(q_ex, v_z)‖ ≤ M_T * δ_tor`:
    have hT_lip : ‖T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z))‖ ≤ M_T * δ_tor := by
      have hconv : Convex ℝ (childBAnnProdBox p_0 δ_0 (1 + ε_0)) := by
        have hEq : childBAnnProdBox p_0 δ_0 (1 + ε_0) =
            euc2ProdToEuc4CLM '' (Metric.closedBall p_0 δ_0 ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε_0)) := rfl
        rw [hEq]
        exact ((convex_closedBall p_0 δ_0).prod (convex_closedBall (0 : Euc 2) (1 + ε_0))).linear_image
          euc2ProdToEuc4CLM.toLinearMap
      have h1_mem : euc2ProdToEuc4 (q_ex, v_z) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
        ⟨(q_ex, v_z), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
          mem_closedBall_zero_iff.mpr (hv_hi.trans hrm_le)⟩, rfl⟩
      have h2_mem : euc2ProdToEuc4 (q_ex + ξ, v_z) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) := by
        refine ⟨(q_ex + ξ, v_z), ⟨?_, mem_closedBall_zero_iff.mpr (hv_hi.trans hrm_le)⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
        exact (norm_add_le _ _).trans (by linarith [show ‖q_ex - p_0‖ ≤ δ_0 / 2 by simpa [Metric.mem_closedBall, dist_eq_norm] using hqex])
      have hdiff_on : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0), DifferentiableAt ℝ T q := fun q hq =>
        (hT_cd.contDiffAt (hWt_open.mem_nhds (hBox_sub (by
          obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hq
          exact ⟨(u, v), ⟨Metric.closedBall_subset_closedBall (by linarith) hu,
            Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩)))).differentiableAt (by simp)
      have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff_on
        (fun q hq => (hBox_est q hq).2) h1_mem h2_mem
      rw [childBAnn_euc4_dist_inl] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left hξ_norm (by linarith))
    have hAT_ξ : ‖A_T v_z ξ‖ ≤ M_T * δ_tor := by
      have h1_mem : euc2ProdToEuc4 (q_ex, v_z) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
        ⟨(q_ex, v_z), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
          mem_closedBall_zero_iff.mpr (hv_hi.trans hrm_le)⟩, rfl⟩
      exact (ContinuousLinearMap.le_opNorm _ ξ).trans
        (mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (hBox_est _ h1_mem).2) hξ_norm (norm_nonneg _) (by linarith))
    have hfst_bd : ‖(euc4ToEuc2Prod (Φ_BC z)).1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * M_T * δ_tor := by
      have hEq : (euc4ToEuc2Prod (Φ_BC z)).1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) =
          (1 - χ_C v_z) • A_T v_z ξ +
            χ_C v_z • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z)))) := by
        change euc4FstCLM (H_BC (preBC z)) - _ = _
        dsimp only [H_BC, preBC]
        simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
        change (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) + A_T v_z ξ +
          χ_C v_z • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) -
            euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - A_T v_z ξ)) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) = _
        simp only [map_sub, sub_smul, one_smul, smul_sub]; abel
      rw [hEq]
      have h1 : ‖(1 - χ_C v_z) • A_T v_z ξ‖ ≤ M_T * δ_tor := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [(hχC_01 v_z).2])]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχC_01 v_z).1])).trans hAT_ξ
      have h2 : ‖χ_C v_z • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z))))‖ ≤ M_T * δ_tor := by
        rw [norm_smul, Real.norm_of_nonneg (hχC_01 v_z).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v_z).2).trans
          ((childBAnn_euc4Fst_norm_le _).trans hT_lip)
      linarith [norm_add_le ((1 - χ_C v_z) • A_T v_z ξ)
        (χ_C v_z • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z)))))]
    have hsnd_bd : ‖(euc4ToEuc2Prod (Φ_BC z)).2 - v_z‖ ≤
        2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor := by
      have hEq : (euc4ToEuc2Prod (Φ_BC z)).2 - v_z =
          (ψ v_z - v_z) + χ_C v_z • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z)))) := by
        change euc4SndCLM (H_BC (preBC z)) - v_z = _
        dsimp only [H_BC, preBC]
        simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, map_sub]
        change (ψ v_z + χ_C v_z • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) -
          euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))))) - v_z = _
        abel
      rw [hEq]
      have h1 := hψ_err v_z (mem_closedBall_zero_iff.mpr hv_hi)
      have h2 : ‖χ_C v_z • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z))))‖ ≤ M_T * δ_tor := by
        rw [norm_smul, Real.norm_of_nonneg (hχC_01 v_z).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v_z).2).trans
          ((childBAnn_euc4Snd_norm_le _).trans hT_lip)
      linarith [norm_add_le (ψ v_z - v_z)
        (χ_C v_z • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z)))))]
    have hp2_le : ‖(euc4ToEuc2Prod (Φ_BC z)).2‖ ≤ r_mid := by
      by_cases hhi : r_mid - Δ_B / 4 ≤ ‖v_z‖
      · have hχ0 : χ_C v_z = 0 := hχC_0 _ (by dsimp only [Δ_B, Δ_C] at *; linarith)
        have hψid : ψ v_z = v_z := hψ_hi _ hhi
        have hEq : (euc4ToEuc2Prod (Φ_BC z)).2 = v_z := by
          change euc4SndCLM (H_BC (preBC z)) = v_z
          dsimp only [H_BC, preBC]; simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
          change ψ v_z + χ_C v_z • _ = v_z; rw [hχ0, zero_smul, add_zero, hψid]
        rw [hEq]; exact hv_hi
      · have hlt : ‖v_z‖ < r_mid - Δ_B / 4 := not_le.mp hhi
        have herr_B : 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) ≤ Δ_B / 16 := by
          have h1 : 2 * M_st * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ Δ_B / 8 := by
            have h2 : 2 * M_st * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) / Δ_B ≤ 1 / 8 := by
              rw [← div_mul_eq_mul_div]; exact hSmall_B2
            have := (div_le_iff₀ hΔB).mp h2
            linarith
          nlinarith [hMst1, show 0 ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) by positivity]
        have htri := norm_sub_norm_le (euc4ToEuc2Prod (Φ_BC z)).2 v_z
        linarith
    refine ⟨hfst_bd, hsnd_bd, hp2_le, fun hlo => ?_⟩
    have hχ1 : χ_C v_z = 1 := hχC_1 _ (by rw [hv_norm]; exact hlo)
    have hψE : ψ v_z = euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))) :=
      hψ_lo _ (by
        rw [hv_norm]; dsimp only [r_of, Δ_B, Δ_C]
        change r_mid - 2 * (r_mid - r_end) * (‖euc4FstCLM z‖ - 1) ≤ r_end + (r_mid_1 - r_end) / 4 at hlo
        linarith [hrm1, hrm])
    change H_BC (preBC z) = _
    dsimp only [H_BC, preBC]
    simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
    change euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) + A_T v_z ξ +
        χ_C v_z • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - A_T v_z ξ),
      ψ v_z + χ_C v_z • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) -
        euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))))) = _
    rw [hχ1, one_smul, one_smul, hψE,
      show euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) + A_T v_z ξ +
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - A_T v_z ξ) =
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) by abel,
      show euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))) +
        (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) -
          euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z)))) =
        euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) by abel]
    exact euc2ProdToEuc4_euc4ToEuc2Prod _

end SeamBridgePrimitives

#print axioms Poincare4DModern.Core.cdx25p1_radialReverse2D_regular
#print axioms Poincare4DModern.Core.cdx25p1_affineFiber4D_bij
#print axioms Poincare4DModern.Core.cdx25p1_seamPhaseA_regular
#print axioms Poincare4DModern.Core.cdx25p1_seamPhaseBC_regular

end Poincare4DModern.Core
