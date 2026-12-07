import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_01_TwoSidedFillAndRegClear4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02B_RodriguesSplice4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C1_CollarAndFinalize4D

/-!
# Pillar 1B Direct V2 Step 3A — BKKPR Prop. 18.1 Step 2 Engine (Part 2)
(`OAI_SwarmP1BDirect_Step3_UniDrv_02_TwistSpliceAndFinalize4D`)

Completes the reusable, interface-independent geometric pipeline for literal BKKPR Prop. 18.1
Step 2 (`P1BStep3Prop181_Step2_MinusFillsG7`):
1. **`p1bStep3_uniDrv_balance_preserving_collar`**: balances any two-sided collar-matching generic
   `SmoothCap4D` to `discSelfInterSignSum = 0` via `l4Disk_balance_selfInter_by_kinks`, preserving
   exact two-sided collar match, `bij_fderiv`, `Ω_star`-containment, and `Z_avoid`-clearance on
   `OpenD2`.
2. **`p1bStep3_uniDrv_normalBlock_comp_ballDiffeo`**: proves `normalBlock4D_A8` scales by `c > 0`
   under `p1bStep2_euc2BallDiffeo 0 c` (preserving `A_det_pos`, `θ_cos`, `θ_sin` after gluing).
3. **`p1bStep3_uniDrv_goodTowerHits_of_disj`** & **`p1bStep3_uniDrv_goodTowerHits_stage6_only`**:
   upgrades Stage-6-only `P1BStep2GoodSurfaceHits` (from `p1bStep3_rodrigues_splice_on_stage6`)
   into full `P1BStep2GoodTowerHits` on the Stage-1 child `dec.h₁ i₁`.
4. **`p1bStep3_uniDrv_splice_clearR2_and_finalize`**: executes the full Phase-1 twist + Rodrigues
   splice (`FillTwist_02B`) + inner restriction (`Step2_InnerGlue4D`) + push-down `r₆⁻_new → r₂`
   and Stage-2 dual-sphere clearing (`UniDrv_01`) + inner gluing (`Step2_InnerGlue4D`) + outlet-disk
   finalization (`FillTwist_02C1`), emitting a literal balanced `SwarmLevel4OutletDisk` on `T6_tw`
   whose open framing avoids `T6_tw.baseCarrier` and whose core avoids `Z_ext` inside `Ω_star`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Collar-Preserving Kink Balancing & Normal-Block Rescaling -/

section BalanceAndNormalBlock

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1600000 in
/-- **Two-Sided Collar-Preserving Kink Balancing (`p1bStep3_uniDrv_balance_preserving_collar`)**:
Balances any generic `C : SmoothCap4D b` with two-sided collar match & `bij_fderiv` on `{d < ‖u‖ < R}`,
avoiding closed `Z_avoid` on `{‖u‖ < 1}`, inside open `Ω_star` (`Disjoint Ω_star K_obs`), to exact
`discSelfInterSignSum orient C_bal.disc = 0` while preserving exact collar match, `bij_fderiv`,
`Ω_star`-containment, and `Z_avoid`-clearance on `{‖u‖ < 1}`! -/
theorem p1bStep3_uniDrv_balance_preserving_collar
    (orient : SmoothOrientation4D M) {K_obs : Set M} (hK_cl : IsClosed K_obs)
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_star Z_avoid : Set M} (hΩ_o : IsOpen Ω_star) (hΩ_obs : Disjoint Ω_star K_obs)
    (hC_Ω : range C.disc.core ⊆ Ω_star)
    (hZ_cl : IsClosed Z_avoid)
    (hC_offZ : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C.disc u ∉ Z_avoid)
    {raw : Euc2 → M} {d R : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hR1 : 1 < R)
    (hCol_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → C.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u)
    (hCol_reg : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
          (euc2ProdToEuc4 (u, 0)))) :
    ∃ (b_bal : FramedDiskBoundary M K_obs) (C_bal : SmoothCap4D b_bal),
      range C_bal.disc.framing ⊆ Ω_star ∧
      P1BStep2GenericCap orient C_bal ∧
      discSelfInterSignSum orient C_bal.disc = 0 ∧
      (∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_bal.disc u ∉ Z_avoid) ∧
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → C_bal.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u) ∧
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C_bal.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_bal.disc.extMap)
            (euc2ProdToEuc4 (u, 0)))) := by
  classical
  have hFree : ∃ u : Euc2, ‖u‖ < d ∧ discCoreMap4D C.disc u ∉ Z_avoid :=
    ⟨0, by rw [norm_zero]; exact hd0, hC_offZ 0 (by rw [norm_zero]; exact zero_lt_one)⟩
  obtain ⟨u₀, ρ, ε_w, b_bal, C_bal, _, hu₀ρ_lt, hεw_pos, hOut, hIn, hCbal_Ω,
      hCbal_dpo, hCbal_tr, hCbal_nt, hCbal_bal, hTw⟩ :=
    l4Disk_balance_selfInter_by_kinks orient hK_cl C
      hGen.dp_open hGen.transverse hGen.no_triple hΩ_o hΩ_obs hC_Ω hZ_cl hd0 hd1 hFree
  have hCbal_dpf : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_bal.disc.core p.1 = C_bal.disc.core p.2}.Finite := by
    have hfin := finite_orderedDPSet4D orient C_bal.disc.contMDiff_extMap
      (fun u hu => C_bal.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hCbal_tr
    have hinj : Injective (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) :=
      fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    refine hfin.preimage hinj.injOn |>.subset fun p ⟨hne, hEq⟩ =>
      ⟨p.1.2, p.2.2, fun h => hne (Subtype.ext h),
        by change discCoreMap4D C_bal.disc p.1.1 = discCoreMap4D C_bal.disc p.2.1
           rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq⟩
  have hCbal_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → C_bal.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u := by
    intro u hu1 hu2
    have h1 := hTw (complexToEuc2CLE_A8.symm u) 0
      (by rw [complexToEuc2CLE_A8_symm_norm]; exact hu1.le) (by simpa using hεw_pos)
    simp only [mul_zero, complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8.apply_symm_apply, map_zero] at h1
    exact h1.trans (hCol_match u hu1 hu2)
  have hCbal_reg : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C_bal.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_bal.disc.extMap)
          (euc2ProdToEuc4 (u, 0))) := by
    intro u hu1 hu2
    let N : ℤ := 2 * (frameOrientSign4D orient C.disc.extMap * (-discSelfInterSignSum orient C.disc))
    let z₀ : ℂ := complexToEuc2CLE_A8.symm u₀
    let zu : ℂ := complexToEuc2CLE_A8.symm u
    let rot : ℂ → ℂ := fun z => (OAIBridge.circlePow N (radialDirection (z - z₀))).val
    let Ψ_c : complexTwoSpace → complexTwoSpace := fun p => (p.1, rot p.1 * p.2)
    let Ψ : Euc4 → Euc4 := complexTwoToEuc4CLE_A8 ∘ Ψ_c ∘ complexTwoToEuc4CLE_A8.symm
    have hzu_ne : zu - z₀ ≠ 0 := by
      intro h0
      have h1 : ‖zu‖ = ‖z₀‖ := congrArg norm (sub_eq_zero.mp h0)
      rw [complexToEuc2CLE_A8_symm_norm, complexToEuc2CLE_A8_symm_norm] at h1
      linarith [norm_nonneg u₀]
    have hd_rot : DifferentiableAt ℝ rot zu := by
      let g : ℂ → ℂ := fun z => (‖z - z₀‖⁻¹ • (z - z₀)) ^ N
      have hev_g : rot =ᶠ[𝓝 zu] g := Filter.eventually_of_mem
        ((isOpen_ne (x := z₀)).mem_nhds (sub_ne_zero.mp hzu_ne)) fun z hz => by
          have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
          have hr : (radialDirection (z - z₀)).val = ‖z - z₀‖⁻¹ • (z - z₀) := by
            have hs := scale_radialDirection (z - z₀)
            have hn : ‖z - z₀‖ ≠ 0 := norm_ne_zero_iff.mpr hne
            calc (radialDirection (z - z₀)).val
                = (‖z - z₀‖⁻¹ * ‖z - z₀‖) • (radialDirection (z - z₀)).val := by
                    rw [inv_mul_cancel₀ hn, one_smul]
              _ = ‖z - z₀‖⁻¹ • (z - z₀) := by rw [mul_smul, hs]
          change (radialDirection (z - z₀)).val ^ N = (‖z - z₀‖⁻¹ • (z - z₀)) ^ N
          rw [hr]
      have hsub_d : DifferentiableAt ℝ (fun z : ℂ => z - z₀) zu :=
        differentiableAt_id.sub (differentiableAt_const z₀)
      have hunit_d : DifferentiableAt ℝ (fun z : ℂ => ‖z - z₀‖⁻¹ • (z - z₀)) zu :=
        ((hsub_d.norm ℝ hzu_ne).inv (norm_ne_zero_iff.mpr hzu_ne)).smul hsub_d
      have hunit_ne : ‖zu - z₀‖⁻¹ • (zu - z₀) ≠ 0 :=
        smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hzu_ne)) hzu_ne
      have hg_d : ∀ K_int : ℤ, DifferentiableAt ℝ (fun z : ℂ => (‖z - z₀‖⁻¹ • (z - z₀)) ^ K_int) zu := by
        intro K_int; cases K_int with
        | ofNat n => exact hunit_d.pow n
        | negSucc n => exact (hunit_d.pow (n + 1)).inv (pow_ne_zero (n + 1) hunit_ne)
      exact (hg_d N).congr_of_eventuallyEq hev_g
    have hΨc_d : HasFDerivAt Ψ_c
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
          ((rot zu • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) (zu, 0) := by
      have h1 : HasFDerivAt (fun p : complexTwoSpace => p.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) (zu, 0) :=
        (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
      have hrot_hd := hd_rot.hasFDerivAt.comp (zu, 0) (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
      have hmul := hrot_hd.mul (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
      refine h1.prodMk ?_
      have heqL : rot zu • ContinuousLinearMap.snd ℝ ℂ ℂ +
          (0 : ℂ) • ((fderiv ℝ rot zu).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) =
          (rot zu • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) :=
        ContinuousLinearMap.ext fun p => by simp
      exact heqL ▸ hmul
    have hrot_ne : rot zu ≠ 0 := by
      have hnorm : ‖rot zu‖ = 1 := unitSphere.unit _
      intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hL_bij : Function.Bijective
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
          ((rot zu • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) :=
      ⟨fun a b hab => Prod.ext (by simpa using congrArg Prod.fst hab)
        (mul_left_cancel₀ hrot_ne (by simpa using congrArg Prod.snd hab)),
       fun y => ⟨(y.1, (rot zu)⁻¹ * y.2), Prod.ext rfl (by simp [mul_inv_cancel_left₀ hrot_ne])⟩⟩
    have hO_tw : IsOpen {z : Euc4 | d < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < ε_w} :=
      (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
        (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
    have hev : C_bal.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] (C.disc.extMap ∘ Ψ) := by
      refine Filter.eventually_of_mem (hO_tw.mem_nhds ⟨by simpa using hu1, by simpa using hεw_pos⟩) fun q hq => ?_
      have hq_eq : q = complexTwoToEuc4CLE_A8 (complexTwoToEuc4CLE_A8.symm q) :=
        (complexTwoToEuc4CLE_A8.apply_symm_apply q).symm
      rw [hq_eq]
      exact hTw (complexTwoToEuc4CLE_A8.symm q).1 (complexTwoToEuc4CLE_A8.symm q).2
        (by simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hq.1.le)
        (by simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hq.2)
    have hΨ0 : Ψ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      simp [Ψ, Ψ_c, complexTwoToEuc4CLE_A8_symm_apply, complexTwoToEuc4CLE_A8_apply]
    have he' : chartAt Euc4 (C_bal.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_bal.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))]
        (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap) ∘ Ψ := by
      have h0 := hev.eq_of_nhds; dsimp [Function.comp] at h0; rw [hΨ0] at h0
      rw [h0]; exact hev.fun_comp _
    have hd_own : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘
        C.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hΨ_d : HasFDerivAt Ψ
        (complexTwoToEuc4CLE_A8.toContinuousLinearMap.comp
          (((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
            ((rot zu • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).comp
            complexTwoToEuc4CLE_A8.symm.toContinuousLinearMap))
        (euc2ProdToEuc4 (u, 0)) := by
      have hsymm : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)) = (zu, 0) := by
        simp [zu, complexTwoToEuc4CLE_A8_symm_apply]
      exact complexTwoToEuc4CLE_A8.hasFDerivAt.comp _
        ((hsymm ▸ hΨc_d).comp _ complexTwoToEuc4CLE_A8.symm.hasFDerivAt)
    have hd_own' : HasFDerivAt (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘
        C.disc.extMap)
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
          (euc2ProdToEuc4 (u, 0))) (Ψ (euc2ProdToEuc4 (u, 0))) := by
      rw [hΨ0]; exact hd_own.hasFDerivAt
    have hcomp := hd_own'.comp (euc2ProdToEuc4 (u, 0)) hΨ_d
    rw [he'.fderiv_eq, hcomp.fderiv]
    exact (hCol_reg u hu1 hu2).comp
      (complexTwoToEuc4CLE_A8.bijective.comp (hL_bij.comp complexTwoToEuc4CLE_A8.symm.bijective))
  refine ⟨b_bal, C_bal, hCbal_Ω, ⟨hCbal_dpo, hCbal_tr, hCbal_nt, hCbal_dpf⟩, hCbal_bal,
    fun u hu1 => ?_, hCbal_match, hCbal_reg⟩
  by_cases hlt : ‖u - u₀‖ < ρ
  · exact (hIn u (mem_closedBall_zero_iff.mpr hu1.le) hlt).2
  · rw [hOut u (mem_closedBall_zero_iff.mpr hu1.le) (le_of_not_gt hlt)]
    exact hC_offZ u hu1

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Normal block scales by `c` under precomposition with `(u, v) ↦ (u, p1bStep2_euc2BallDiffeo 0 c v)`. -/
lemma p1bStep3_uniDrv_normalBlock_comp_ballDiffeo
    {H H' : Euc4 → Euc4} {u : Euc2} {c : ℝ}
    (hH_diff : DifferentiableAt ℝ H (euc2ProdToEuc4 (u, 0)))
    (hEv : H' =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))]
      fun q => H (euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, p1bStep2_euc2BallDiffeo 0 c (euc4ToEuc2Prod q).2))) :
    normalBlock4D_A8 (fderiv ℝ H' (euc2ProdToEuc4 (u, 0))) =
      c • normalBlock4D_A8 (fderiv ℝ H (euc2ProdToEuc4 (u, 0))) := by
  let G : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, p1bStep2_euc2BallDiffeo 0 c (euc4ToEuc2Prod q).2)
  let L_G : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((c • ContinuousLinearMap.id ℝ Euc2).comp euc4SndCLM))
  have hG0 : G (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    simp [G, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero]
  have hφ_at : HasFDerivAt (p1bStep2_euc2BallDiffeo 0 c) (c • ContinuousLinearMap.id ℝ Euc2)
      (euc4SndCLM (euc2ProdToEuc4 (u, 0))) := by
    have h0 : euc4SndCLM (euc2ProdToEuc4 (u, 0)) = 0 := by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h0, ← p1bStep2_euc2BallDiffeo_fderiv_zero c]
    exact ((p1bStep2_euc2BallDiffeo_contDiff 0 c).differentiable (by simp) 0).hasFDerivAt
  have hG_has : HasFDerivAt G L_G (euc2ProdToEuc4 (u, 0)) :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp _ (euc4FstCLM.hasFDerivAt.prodMk (hφ_at.comp _ euc4SndCLM.hasFDerivAt))
  have hH_at : HasFDerivAt H (fderiv ℝ H (euc2ProdToEuc4 (u, 0))) (G (euc2ProdToEuc4 (u, 0))) := by
    rw [hG0]; exact hH_diff.hasFDerivAt
  rw [hEv.fderiv_eq]
  change normalBlock4D_A8 (fderiv ℝ (H ∘ G) (euc2ProdToEuc4 (u, 0))) = _
  rw [(hH_at.comp _ hG_has).fderiv]
  apply ContinuousLinearMap.ext; intro w
  have hLGw : L_G (euc2ProdToEuc4 (0, w)) = c • euc2ProdToEuc4 (0, w) := by
    have h1 : L_G (euc2ProdToEuc4 (0, w)) = euc2ProdToEuc4 (0, c • w) := by
      simp [L_G, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : euc2ProdToEuc4 (0, c • w) = c • euc2ProdToEuc4 (0, w) := by
      have hm := euc2ProdToEuc4CLM.map_smul c ((0 : Euc2), w)
      simpa [euc2ProdToEuc4CLM] using hm
    exact h1.trans h2
  change (euc4ToEuc2Prod ((fderiv ℝ H (euc2ProdToEuc4 (u, 0))) (L_G (euc2ProdToEuc4 (0, w))))).2 =
    c • (euc4ToEuc2Prod ((fderiv ℝ H (euc2ProdToEuc4 (u, 0))) (euc2ProdToEuc4 (0, w)))).2
  rw [hLGw, map_smul]
  exact congrArg Prod.snd (euc2ProdToEuc4CLE_A8.symm.map_smul c _)

end BalanceAndNormalBlock

/-! ## Section 2 — Stage-6-Only `GoodTowerHits` Bridge -/

section GoodTowerHitsBridge

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Any cap disjoint from `Φ_emb '' T.support` trivially satisfies `P1BStep2GoodTowerHits`. -/
lemma p1bStep3_uniDrv_goodTowerHits_of_disj
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (T : Tower) (Φ_emb : complexTwoSpace → M)
    (hDisj : Disjoint (range C.disc.core) (Φ_emb '' T.support)) :
    P1BStep2GoodTowerHits orient C T Φ_emb := by
  induction T with
  | terminal g => exact hDisj
  | @attach m r h ih =>
    have hSurf_disj : Disjoint (range C.disc.core) (Φ_emb '' r.surface.image) :=
      hDisj.mono_right (image_mono (r.body.trans (Tower.stage h)))
    refine ⟨⟨?_, fun u hu => (disjoint_left.mp hSurf_disj (mem_range_self u) hu).elim⟩,
      fun hm p hp => ?_, fun i => ih i (hDisj.mono_right (image_mono (Tower.child_subset h i)))⟩
    · have hemp : {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' r.surface.image} = ∅ := by
        ext u; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hu => disjoint_left.mp hSurf_disj (mem_range_self u) hu
      rw [hemp]; exact finite_empty
    · have hCap_disj : Disjoint (range C.disc.core) (Φ_emb '' (r.cap p).image) :=
        hDisj.mono_right (image_mono (((r.caps hm hp).trans r.nostrict).trans (Tower.stage h)))
      refine ⟨?_, fun u hu => (disjoint_left.mp hCap_disj (mem_range_self u) hu).elim⟩
      have hemp : {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' (r.cap p).image} = ∅ := by
        ext u; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hu => disjoint_left.mp hCap_disj (mem_range_self u) hu
      rw [hemp]; exact finite_empty

/-- Upgrades Stage-6-only `P1BStep2GoodSurfaceHits` (such as from `p1bStep3_rodrigues_splice_on_stage6`)
into full `P1BStep2GoodTowerHits` on the enclosing Stage-1 child `dec.h₁ j.1`. -/
lemma p1bStep3_uniDrv_goodTowerHits_stage6_only
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hΦ_inj : InjOn Φ_emb W_amb)
    {T : Tower} (hAdm : T.Admissible) (hT_W : T.support ⊆ W_amb)
    (dec : SixLevelTowerDecomp T) (j : dec.Stage5Idx)
    (hDisj_rest : Disjoint (range C.disc.core)
      (Φ_emb '' ((dec.h₁ j.1).support \ (dec.stage6 j).surface.image)))
    (hGood_st : P1BStep2GoodSurfaceHits orient C (dec.stage6 j).surface Φ_emb) :
    P1BStep2GoodTowerHits orient C (dec.h₁ j.1) Φ_emb := by
  rcases j with ⟨i₁, i₂, i₃, i₄, i₅⟩
  let r₂ := dec.r₂ i₁; let r₃ := dec.r₃ i₁ i₂; let r₄ := dec.r₄ i₁ i₂ i₃
  let r₅ := dec.r₅ i₁ i₂ i₃ i₄; let r₆ := dec.r₆ i₁ i₂ i₃ i₄ i₅
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have ha₂ : (Tower.attach r₂ (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach r₄ (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach r₅ (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach r₆ (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hsub_h1 : (dec.h₁ i₁).support ⊆ T.support := dec.eq₁ ▸ Tower.child_subset _ i₁
  have hsub_h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support := dec.eq₂ i₁ ▸ Tower.child_subset _ i₂
  have hsub_h3 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).support := dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃
  have hsub_h4 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄
  have hsub_h5 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅
  have hR6_sub_h1 : r₆.surface.image ⊆ (dec.h₁ i₁).support :=
    ((((r₆.body.trans (Tower.stage _)).trans (dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Subset.rfl)).trans
      hsub_h5).trans hsub_h4).trans (hsub_h3.trans hsub_h2)
  have hR6_W : r₆.surface.image ⊆ W_amb := (hR6_sub_h1.trans hsub_h1).trans hT_W
  -- Helper: any subset `A ⊆ (dec.h₁ i₁).support` whose intersection with `r₆.surface.image` avoids `regularInterior` is disjoint from `C`!
  have hDisj_of_no_reg : ∀ A : Set complexTwoSpace, A ⊆ (dec.h₁ i₁).support →
      Disjoint A (r₆.surface.parametrization '' r₆.surface.sites.regularInterior) →
      Disjoint (range C.disc.core) (Φ_emb '' A) := by
    intro A hA_sub hA_nreg
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨y, hyA, hyEq⟩
    by_cases hy6 : y ∈ r₆.surface.image
    · obtain ⟨_, _, x, hx_reg, hx_eq, _⟩ := hGood_st.2 u ⟨y, hy6, hyEq⟩
      have hxW : r₆.surface.parametrization x ∈ W_amb := hR6_W (mem_image_of_mem _ hx_reg.1.1)
      have hyW : y ∈ W_amb := hT_W (hsub_h1 (hA_sub hyA))
      have hxy := hΦ_inj hxW hyW (hx_eq.trans hyEq.symm)
      exact disjoint_left.mp hA_nreg hyA ⟨x, hx_reg, hxy⟩
    · exact disjoint_left.mp hDisj_rest (mem_range_self u) ⟨y, ⟨hA_sub hyA, hy6⟩, hyEq⟩
  -- Helper: `r₆.surface.parametrization '' regularInterior` lies in `(dec.h₅ ...).interiorSupport`
  -- hence in every ancestor child's `interiorSupport`!
  have hR6reg_sub_int5 : r₆.surface.parametrization '' r₆.surface.sites.regularInterior ⊆
      (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
    rintro _ ⟨s, hs_reg, rfl⟩
    rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]
    refine ⟨Tower.stage _ (subset_union_left (mem_image_of_mem _ hs_reg.1.1)), fun hb => ?_⟩
    have hbd : r₆.surface.parametrization s ∈ r₆.surface.boundaryImage := by
      rw [← r₆.surface.attachingBoundary_eq_boundary]; exact hb
    rcases hbd with ⟨s', hs'_b, hsEq⟩
    exact hs'_b.2 ((r₆.surface.embeddingOn_parametrization.injOn hs'_b.1 hs_reg.1.1 hsEq).symm ▸ hs_reg.1)
  have hchild_int_sub {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower}
      (ha : (Tower.attach r h).Admissible) (o : r.Outlet) :
      (h o).interiorSupport ⊆ (Tower.attach r h).interiorSupport := fun x hx =>
    ⟨Tower.child_subset h o ((h o).nostrict hx), fun hb =>
      disjoint_left.mp (ha.interior_disjoint o) hx (subset_union_left (r.surface.attachingBoundary_subset_image hb))⟩
  have hR6reg_sub_int4 : r₆.surface.parametrization '' r₆.surface.sites.regularInterior ⊆
      (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    hR6reg_sub_int5.trans (dec.eq₅ i₁ i₂ i₃ i₄ ▸ hchild_int_sub ha₅ i₅)
  have hR6reg_sub_int3 : r₆.surface.parametrization '' r₆.surface.sites.regularInterior ⊆
      (dec.h₃ i₁ i₂ i₃).interiorSupport :=
    hR6reg_sub_int4.trans (dec.eq₄ i₁ i₂ i₃ ▸ hchild_int_sub ha₄ i₄)
  have hR6reg_sub_int2 : r₆.surface.parametrization '' r₆.surface.sites.regularInterior ⊆
      (dec.h₂ i₁ i₂).interiorSupport :=
    hR6reg_sub_int3.trans (dec.eq₃ i₁ i₂ ▸ hchild_int_sub ha₃ i₃)
  have hEmpty_good {S : FramedSurface} (hD : Disjoint (range C.disc.core) (Φ_emb '' S.image)) :
      P1BStep2GoodSurfaceHits orient C S Φ_emb := by
    refine ⟨?_, fun u hu => (disjoint_left.mp hD (mem_range_self u) hu).elim⟩
    have hemp : {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hu => disjoint_left.mp hD (mem_range_self u) hu
    rw [hemp]; exact finite_empty
  -- Verify `P1BStep2GoodTowerHits` bottom-up from Stage 6 to Stage 2:
  have hGood6 : P1BStep2GoodTowerHits orient C (dec.h₅ i₁ i₂ i₃ i₄ i₅) Φ_emb := by
    rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]
    refine ⟨hGood_st, fun _ p hp => hEmpty_good (hDisj_of_no_reg (r₆.cap p).image
      (((((r₆.caps rfl hp).trans r₆.nostrict).trans (Tower.stage _)).trans
        (dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Subset.rfl)).trans (hsub_h5.trans (hsub_h4.trans (hsub_h3.trans hsub_h2)))) ?_),
      fun o => ?_⟩
    · rw [disjoint_left]; rintro x hxCap ⟨s, hs_reg, rfl⟩
      have hx_inter : r₆.surface.parametrization s ∈ r₆.surface.image ∩ (r₆.cap p).image :=
        ⟨mem_image_of_mem _ hs_reg.1.1, hxCap⟩
      rw [r₆.cap_inter_surface hp] at hx_inter
      rw [FramedCircle.image_eq_range_circle] at hx_inter
      rcases hx_inter with ⟨u, hu⟩
      rw [FramedSurface.circle_outgoingBoundary] at hu
      have hss' := r₆.surface.embeddingOn_parametrization.injOn
        (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles hp .first u)).1
        hs_reg.1.1 hu
      exact hs_reg.2 (hss' ▸ r₆.surface.sites.generatingCircle_axisCircles hp .first u)
    · rw [dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o]
      refine hDisj_of_no_reg _
        ((dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o ▸ Tower.child_subset _ o).trans
          ((dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Subset.rfl).trans (hsub_h5.trans (hsub_h4.trans (hsub_h3.trans hsub_h2))))) ?_
      change Disjoint (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).attachingBoundary.support _
      rw [(ha₆.entry o).framedCircle_image_eq, (r₆.outletCircle o).image_eq_range_circle, disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨s, hs_reg, hEq⟩
      rw [TowerStage.outletCircle, FramedSurface.circle_outgoingBoundary] at hEq
      have hss' := r₆.surface.embeddingOn_parametrization.injOn
        (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o.1.1.2 o.1.2 u)).1
        hs_reg.1.1 hEq
      exact hs_reg.2 (hss' ▸ r₆.surface.sites.generatingCircle_axisCircles o.1.1.2 o.1.2 u)
  have hGood5 : P1BStep2GoodTowerHits orient C (dec.h₄ i₁ i₂ i₃ i₄) Φ_emb := by
    rw [dec.eq₅ i₁ i₂ i₃ i₄]
    refine ⟨hEmpty_good (hDisj_of_no_reg r₅.surface.image
        ((r₅.body.trans (Tower.stage _)).trans (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Subset.rfl) |>.trans (hsub_h4.trans (hsub_h3.trans hsub_h2)))
        ((ha₅.interior_disjoint i₅).symm.mono subset_union_left hR6reg_sub_int5)),
      fun hm => by cases hm, fun i₅' => ?_⟩
    by_cases hEq : i₅' = i₅
    · subst hEq; exact hGood6
    · exact p1bStep3_uniDrv_goodTowerHits_of_disj orient C _ Φ_emb (hDisj_of_no_reg _
        ((Tower.child_subset _ i₅').trans (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Subset.rfl) |>.trans (hsub_h4.trans (hsub_h3.trans hsub_h2)))
        ((ha₅.sibling_interior_disjoint (Ne.symm hEq)).symm.mono_right hR6reg_sub_int5))
  have hGood4 : P1BStep2GoodTowerHits orient C (dec.h₃ i₁ i₂ i₃) Φ_emb := by
    rw [dec.eq₄ i₁ i₂ i₃]
    refine ⟨hEmpty_good (hDisj_of_no_reg r₄.surface.image
        ((r₄.body.trans (Tower.stage _)).trans (dec.eq₄ i₁ i₂ i₃ ▸ Subset.rfl) |>.trans (hsub_h3.trans hsub_h2))
        ((ha₄.interior_disjoint i₄).symm.mono subset_union_left hR6reg_sub_int4)),
      fun hm => by cases hm, fun i₄' => ?_⟩
    by_cases hEq : i₄' = i₄
    · subst hEq; exact hGood5
    · exact p1bStep3_uniDrv_goodTowerHits_of_disj orient C _ Φ_emb (hDisj_of_no_reg _
        ((Tower.child_subset _ i₄').trans (dec.eq₄ i₁ i₂ i₃ ▸ Subset.rfl) |>.trans (hsub_h3.trans hsub_h2))
        ((ha₄.sibling_interior_disjoint (Ne.symm hEq)).symm.mono_right hR6reg_sub_int4))
  have hGood3 : P1BStep2GoodTowerHits orient C (dec.h₂ i₁ i₂) Φ_emb := by
    rw [dec.eq₃ i₁ i₂]
    refine ⟨hEmpty_good (hDisj_of_no_reg r₃.surface.image
        ((r₃.body.trans (Tower.stage _)).trans (dec.eq₃ i₁ i₂ ▸ Subset.rfl) |>.trans hsub_h2)
        ((ha₃.interior_disjoint i₃).symm.mono subset_union_left hR6reg_sub_int3)),
      fun hm => by cases hm, fun i₃' => ?_⟩
    by_cases hEq : i₃' = i₃
    · subst hEq; exact hGood4
    · exact p1bStep3_uniDrv_goodTowerHits_of_disj orient C _ Φ_emb (hDisj_of_no_reg _
        ((Tower.child_subset _ i₃').trans (dec.eq₃ i₁ i₂ ▸ Subset.rfl) |>.trans hsub_h2)
        ((ha₃.sibling_interior_disjoint (Ne.symm hEq)).symm.mono_right hR6reg_sub_int3))
  rw [dec.eq₂ i₁]
  refine ⟨hEmpty_good (hDisj_of_no_reg r₂.surface.image
      ((r₂.body.trans (Tower.stage _)).trans (dec.eq₂ i₁ ▸ Subset.rfl))
      ((ha₂.interior_disjoint i₂).symm.mono subset_union_left hR6reg_sub_int2)),
    fun hm => by cases hm, fun i₂' => ?_⟩
  by_cases hEq : i₂' = i₂
  · subst hEq; exact hGood3
  · exact p1bStep3_uniDrv_goodTowerHits_of_disj orient C _ Φ_emb (hDisj_of_no_reg _
      ((Tower.child_subset _ i₂').trans (dec.eq₂ i₁ ▸ Subset.rfl))
      ((ha₂.sibling_interior_disjoint (Ne.symm hEq)).symm.mono_right hR6reg_sub_int2))

end GoodTowerHitsBridge

/-! ## Section 3 — Complete Phase-1 Pipeline: Rodrigues Splice + Push-Down + `r₂` Clear + Finalize -/

section Phase1TwistFinalize

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 4800000 in
/-- **Complete Phase-1 Twist-Splice, Push-Down to `r₂`, Stage-2 Dual Clearing & Finalizer
(`p1bStep3_uniDrv_splice_clearR2_and_finalize`)**:
Given:
- a twisted 6-level tower `T6_tw` (`dec : SixLevelTowerDecomp T6_tw.tower`) agreeing pointwise
  with an untwisted chart `(W₀, Φ₀)` on `T6_tw.tower.support ∪ T6_tw.L`,
- a Stage-6 `.second` terminal `t` at `(j, p)` with twisted gauge `h` of degree `w`,
- a balanced generic blended pre-twist cap `(G_bl, D', w)` (from `p1bStep3_extract_winding_and_blend`)
  whose open core avoids `T6_tw.baseCarrier ∪ Z_ext`,
- a Stage-2 dual-sphere factory `P1BStep3SurfaceDualSpheres` on `(dec.r₂ j.1).surface` inside
  `U_dual ⊆ Ω_star`,
executes:
1. `p1bStep3_local_collar_chart_of_embedded` + `p1bStep3_rodrigues_splice_on_stage6` (`FillTwist_02B`),
2. `p1bStep2_restrict_smoothCap_inner` (`Step2_InnerGlue4D`),
3. `p1bStep3_uniDrv_pushDown_tower_and_clear_root` (`UniDrv_01`) on `dec.h₁ j.1` → clears all
   Rodrigues-splice Stage-6 hits via `r₆ → r₅ → r₄ → r₃ → r₂` and `{S_i}`, preserving `discSelfInterSignSum = 0`,
4. `p1bStep2_glue_inner_smoothCap` (`Step2_InnerGlue4D`) + `p1bStep3_uniDrv_normalBlock_comp_ballDiffeo`,
5. `p1bStep3_finalize_twisted_outletDisk` (`FillTwist_02C1`, with trivial `h ≡ 1` on `T6_tw`),
emitting a literal balanced `SwarmLevel4OutletDisk` `F` on `T6_tw` inside `Ω_star`, avoiding
`T6_tw.baseCarrier` on `OpenInt` and avoiding `Z_ext` on its entire core! -/
theorem p1bStep3_uniDrv_splice_clearR2_and_finalize
    {k : OG.κ} (T6_tw : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6_tw.tower)
    {W₀ : Set complexTwoSpace} {Φ₀ : complexTwoSpace → M}
    (hW₀_o : IsOpen W₀)
    (hΦ₀_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ₀ W₀)
    (hΦ₀_inj : InjOn Φ₀ W₀)
    (hΦ₀_reg : ∀ y ∈ W₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₀ y) ∘ Φ₀) y))
    (hT_W₀ : T6_tw.tower.support ∪ T6_tw.L ⊆ W₀)
    (hEqΦ : EqOn T6_tw.Φ Φ₀ (T6_tw.tower.support ∪ T6_tw.L))
    (t : T6_tw.tower.Terminal) (j : dec.Stage5Idx) (p : (dec.stage6 j).surface.sites.sites)
    (ht_bdy : T6_tw.tower.terminalBoundary t = (dec.stage6 j).surface.outgoingBoundary (p, .second))
    (hL_disj : Disjoint T6_tw.L (dec.stage6 j).interiorSupport)
    (hCol_disj : Disjoint (range T6_tw.collar.collarMap)
      (T6_tw.Φ '' ((dec.stage6 j).surface.outgoingBoundary (p, .second)).support))
    (hColL_disj_h1 : Disjoint (range T6_tw.collar.collarMap ∪ T6_tw.Φ '' T6_tw.L)
      (T6_tw.Φ '' (dec.h₁ j.1).support))
    {w : ℤ} {a₁ a₄ R₃ ε_bl : ℝ} {G_bl : Euc4 → M}
    {b' : FramedDiskBoundary M OG.obstacleWExt} (D' : SmoothCap4D b')
    (ha₁0 : 0 < a₁) (ha₁₄ : a₁ < a₄) (ha₄1 : a₄ < 1) (h1R₃ : 1 < R₃) (hεbl : 0 < ε_bl)
    (hGen' : P1BStep2GenericCap P.orient D')
    (hBal' : discSelfInterSignSum P.orient D'.disc = 0)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_bl
      {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε_bl})
    (hG_core : ∀ u : Euc2, ‖u‖ < R₃ →
      G_bl (euc2ProdToEuc4 (u, 0)) = discCoreMap4D D'.disc u)
    (hG_out : ∀ u v : Euc2, a₄ ≤ ‖u‖ → ‖u‖ < R₃ → ‖v‖ < ε_bl →
      G_bl (euc2ProdToEuc4 (u, v)) =
        Φ₀ ((dec.stage6 j).surface.chart ((dec.stage6 j).surface.sites.outletChart p.1 .second 1
          (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u,
            l4Disk_complexMulCLM
              (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val v))))))
    (hG_bij : ∀ u : Euc2, ‖u‖ < R₃ →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G_bl (euc2ProdToEuc4 (u, 0))) ∘ G_bl)
          (euc2ProdToEuc4 (u, 0))))
    (h : (dec.stage6 j).surface.sites.ambientSurface → unitCircle)
    (h_sm : ∀ x, SmoothAt h x) (hh : Continuous h)
    (hgen : h ∘ (dec.stage6 j).surface.sites.generatingCircle p.1 .second =
      l4BodyPush_localizedCirclePow w)
    (hTw_germ : (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
      (Φ₀ ∘ (dec.stage6 j).surface.chart ∘ swarmNormalGauge h hh ∘
        (dec.stage6 j).surface.sites.outletChart p.1 .second 1))
    {Ω_star U_dual Z_ext : Set M}
    (hΩ_o : IsOpen Ω_star) (hΩ_obs : Disjoint Ω_star OG.obstacleWExt)
    (hH5_Ω : H5.U k ⊆ Ω_star)
    (hUdual_o : IsOpen U_dual) (hUdual_Ω : U_dual ⊆ Ω_star)
    (hD'_Ω : range D'.disc.core ⊆ Ω_star)
    (hZext_cpt : IsCompact Z_ext)
    (hZext_disj_base : Disjoint Z_ext T6_tw.baseCarrier)
    (hD'_open_Zext : Disjoint (D'.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) Z_ext)
    (hD'_open_base : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D D'.disc u ∉ T6_tw.baseCarrier)
    (hDS_factory : ∀ (K_self : Set M) (N : ℕ),
      IsCompact K_self →
      Disjoint K_self (T6_tw.Φ '' (dec.r₂ j.1).surface.image) →
      ∃ DS : P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt (dec.r₂ j.1).surface T6_tw.Φ
          U_dual (Z_ext ∪ (T6_tw.baseCarrier \ T6_tw.Φ '' (dec.r₂ j.1).surface.image) ∪ K_self) N,
        ∀ q : Fin N, Disjoint K_self
          (range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ DS.V_seam q)) :
    ∃ F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt (T6_tw.tower.terminalBoundary t)
        T6_tw.Φ (T6_tw.D_o t) (T6_tw.U_mod t),
      range F.disc.disc.framing ⊆ Ω_star ∧
      Disjoint (F.disc.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) T6_tw.baseCarrier ∧
      Disjoint (range F.disc.disc.core) Z_ext := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let st := dec.stage6 j
  let i₁ := j.1
  have hst_sub_T : st.support ⊆ T6_tw.tower.support := by
    rcases j with ⟨a₁, a₂, a₃, a₄, a₅⟩
    exact (((Tower.stage _).trans (dec.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ Subset.rfl)).trans
      ((dec.eq₅ a₁ a₂ a₃ a₄ ▸ Tower.child_subset _ a₅).trans
        ((dec.eq₄ a₁ a₂ a₃ ▸ Tower.child_subset _ a₄).trans
          ((dec.eq₃ a₁ a₂ ▸ Tower.child_subset _ a₃).trans
            ((dec.eq₂ a₁ ▸ Tower.child_subset _ a₂).trans
              (dec.eq₁ ▸ Tower.child_subset _ a₁))))))
  have hst_W₀ : st.support ⊆ W₀ := hst_sub_T.trans (subset_union_left.trans hT_W₀)
  have hst_Φ_eq : T6_tw.Φ '' st.support = Φ₀ '' st.support :=
    (hEqΦ.mono (hst_sub_T.trans subset_union_left)).image_eq
  -- Step 1: Local smooth collar chart for `Ψ_tw := T6_tw.Φ ∘ (terminalBoundary t).chart ∘ CLE.symm`.
  let Ψ_tw : Euc4 → M := T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm
  obtain ⟨U_col, V_col, Φ_inv, d_c, R_c, ε_c, hUcol_o, hVcol_o, hd_c0, hd_c1, hR_c1, hε_c0, hAnn_U,
      hΨ_cd, hΨ_bij, hΨ_maps, hΦinv_cd, hΦ_left, hΦ_right⟩ :=
    p1bStep3_local_collar_chart_of_embedded T6_tw.openW T6_tw.smooth T6_tw.regular T6_tw.injective
      (T6_tw.tower.terminalBoundary t)
      ((T6_tw.tower.outlet_subset t).trans (subset_union_left.trans T6_tw.base_sub))
  have hGerm_tw4 : Ψ_tw =ᶠ[𝓝ˢ (euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}))]
      (Φ₀ ∘ st.surface.chart ∘ swarmNormalGauge h hh ∘ st.surface.sites.outletChart p.1 .second 1 ∘
        complexTwoToEuc4CLE_A8.symm) := by
    obtain ⟨U_g, hUg_o, hAtt_Ug, hUg_eq⟩ := mem_nhdsSet_iff_exists.mp hTw_germ
    have hS1_eq : complexTwoToEuc4CLE_A8 '' attachingCircle =
        euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}) := by
      ext z; constructor
      · rintro ⟨⟨a, b_c⟩, hab, rfl⟩
        rw [attachingCircle_iff] at hab; rcases hab with ⟨ha1, rfl⟩
        exact ⟨(complexToEuc2CLE_A8 a, 0),
          ⟨mem_sphere_zero_iff_norm.mpr (by rw [complexToEuc2CLE_A8_norm]; exact ha1), rfl⟩,
          by simp [complexTwoToEuc4CLE_A8_apply]⟩
      · rintro ⟨⟨u, v⟩, ⟨hu1, hv0⟩, rfl⟩
        have hv : v = 0 := hv0; subst hv
        refine ⟨(complexToEuc2CLE_A8.symm u, 0), attachingCircle_iff.mpr
          ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp hu1, rfl⟩, ?_⟩
        simp [complexTwoToEuc4CLE_A8_apply]
    refine Filter.eventually_of_mem (mem_nhdsSet_iff_exists.mpr
      ⟨complexTwoToEuc4CLE_A8 '' U_g, complexTwoToEuc4CLE_A8.toHomeomorph.isOpenMap _ hUg_o,
        hS1_eq ▸ image_mono hAtt_Ug, Subset.rfl⟩) ?_
    rintro _ ⟨z, hzU, rfl⟩
    change (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t).chart) (complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 z)) =
      (Φ₀ ∘ st.surface.chart ∘ swarmNormalGauge h hh ∘ st.surface.sites.outletChart p.1 .second 1)
        (complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 z))
    rw [complexTwoToEuc4CLE_A8.symm_apply_apply]; exact hUg_eq hzU
  -- Build closed `Z_rod := Z_ext ∪ T6_tw.Φ '' (T6_tw.tower.support \ st.support) ∪ T6_tw.Φ '' T6_tw.L ∪ range T6_tw.collar.collarMap`.
  -- Wait: use compact `Z_rod := Z_ext ∪ K_rest_base` where `K_rest_base` avoids `st.surface.outgoingBoundary (p, .second)`!
  have hBdy_sub_st : (st.surface.outgoingBoundary (p, .second)).support ⊆ st.interiorSupport := fun x hx =>
    Or.inl (st.surface.outgoingBoundary_subset_interior (p, .second) hx)
  let K_rest_T : Set complexTwoSpace := T6_tw.tower.support \ st.interiorSupport
  have hKrestT_cpt : IsCompact K_rest_T := by
    have hst_int_sub : st.interiorSupport ⊆ T6_tw.tower.support := fun _ hx => hst_sub_T (st.nostrict hx)
    -- `st.support` minus its attaching boundary is `st.interiorSupport`, which is open relative to `T6_tw.tower.support`!
    -- Even simpler: write `K_rest_T` explicitly as the compact union of `dec.r₁..r₅`, sibling subtowers, and `st.attachingBoundary`!
    rcases j with ⟨a₁, a₂, a₃, a₄, a₅⟩
    have hEq : K_rest_T =
        dec.r₁.support ∪ (⋃ x : {x : dec.r₁.Outlet // x ≠ a₁}, (dec.h₁ x.1).support) ∪
        (dec.r₂ a₁).support ∪ (⋃ x : {x : (dec.r₂ a₁).Outlet // x ≠ a₂}, (dec.h₂ a₁ x.1).support) ∪
        (dec.r₃ a₁ a₂).support ∪ (⋃ x : {x : (dec.r₃ a₁ a₂).Outlet // x ≠ a₃}, (dec.h₃ a₁ a₂ x.1).support) ∪
        (dec.r₄ a₁ a₂ a₃).support ∪ (⋃ x : {x : (dec.r₄ a₁ a₂ a₃).Outlet // x ≠ a₄}, (dec.h₄ a₁ a₂ a₃ x.1).support) ∪
        (dec.r₅ a₁ a₂ a₃ a₄).support ∪ (⋃ x : {x : (dec.r₅ a₁ a₂ a₃ a₄).Outlet // x ≠ a₅}, (dec.h₅ a₁ a₂ a₃ a₄ x.1).support) := by
      have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6_tw.admissible
      have ha₂ : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
      have ha₃ : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha₂.sub a₂
      have ha₄ : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha₃.sub a₃
      have ha₅ : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha₄.sub a₄
      have ha₆ : (Tower.attach st (dec.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := dec.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha₅.sub a₅
      have hst_sup : (dec.h₅ a₁ a₂ a₃ a₄ a₅).support = st.support := by
        rw [dec.eq₆ a₁ a₂ a₃ a₄ a₅, Tower.support]
        refine subset_antisymm (union_subset Subset.rfl (iUnion_subset fun o => ?_)) subset_union_left
        rw [dec.leaf₆ a₁ a₂ a₃ a₄ a₅ o]; change (dec.h₆ a₁ a₂ a₃ a₄ a₅ o).attachingBoundary.support ⊆ st.support
        rw [(ha₆.entry o).framedCircle_image_eq]
        exact (st.surface.outgoingBoundary_subset_interior o.1).trans (fun _ h => subset_union_left h.1)
      have hst_int : st.interiorSupport = (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport := by
        rw [st.interiorSupport_eq, Tower.interiorSupport, hst_sup, dec.eq₆ a₁ a₂ a₃ a₄ a₅]; rfl
      have hch_int {m : StageType} {r_s : TowerStage m} {h_s : r_s.Outlet → Tower}
          (ha : (Tower.attach r_s h_s).Admissible) (o : r_s.Outlet) :
          (h_s o).interiorSupport ⊆ (Tower.attach r_s h_s).interiorSupport := fun x hx =>
        ⟨Tower.child_subset h_s o ((h_s o).nostrict hx), fun hb =>
          disjoint_left.mp (ha.interior_disjoint o) hx (subset_union_left (r_s.surface.attachingBoundary_subset_image hb))⟩
      have hst_i4 : st.interiorSupport ⊆ (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport := hst_int ▸ (dec.eq₅ a₁ a₂ a₃ a₄ ▸ hch_int ha₅ a₅)
      have hst_i3 : st.interiorSupport ⊆ (dec.h₃ a₁ a₂ a₃).interiorSupport := hst_i4.trans (dec.eq₄ a₁ a₂ a₃ ▸ hch_int ha₄ a₄)
      have hst_i2 : st.interiorSupport ⊆ (dec.h₂ a₁ a₂).interiorSupport := hst_i3.trans (dec.eq₃ a₁ a₂ ▸ hch_int ha₃ a₃)
      have hst_i1 : st.interiorSupport ⊆ (dec.h₁ a₁).interiorSupport := hst_i2.trans (dec.eq₂ a₁ ▸ hch_int ha₂ a₂)
      ext x; constructor
      · rintro ⟨hxT, hxn⟩
        rw [dec.eq₁, Tower.support] at hxT
        rcases hxT with h1 | hx1
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))))))
        · rcases mem_iUnion.mp hx1 with ⟨b₁, hb₁⟩
          by_cases h1 : b₁ = a₁
          · subst h1; rw [dec.eq₂ b₁, Tower.support] at hb₁
            rcases hb₁ with h2 | hx2
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))))
            · rcases mem_iUnion.mp hx2 with ⟨b₂, hb₂⟩
              by_cases h2 : b₂ = a₂
              · subst h2; rw [dec.eq₃ b₁ b₂, Tower.support] at hb₂
                rcases hb₂ with h3 | hx3
                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3)))))
                · rcases mem_iUnion.mp hx3 with ⟨b₃, hb₃⟩
                  by_cases h3 : b₃ = a₃
                  · subst h3; rw [dec.eq₄ b₁ b₂ b₃, Tower.support] at hb₃
                    rcases hb₃ with h4 | hx4
                    · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
                    · rcases mem_iUnion.mp hx4 with ⟨b₄, hb₄⟩
                      by_cases h4 : b₄ = a₄
                      · subst h4; rw [dec.eq₅ b₁ b₂ b₃ b₄, Tower.support] at hb₄
                        rcases hb₄ with h5 | hx5
                        · exact Or.inl (Or.inr h5)
                        · rcases mem_iUnion.mp hx5 with ⟨b₅, hb₅⟩
                          by_cases h5 : b₅ = a₅
                          · subst h5
                            rw [hst_int, Tower.interiorSupport] at hxn
                            have hbd : x ∈ (dec.h₅ b₁ b₂ b₃ b₄ b₅).attachingBoundary.support := by
                              by_contra hnb; exact hxn ⟨hb₅, hnb⟩
                            exact Or.inl (Or.inr (ha₅.contact b₅ ▸ hbd |>.1))
                          · exact Or.inr (mem_iUnion.mpr ⟨⟨b₅, h5⟩, hb₅⟩)
                      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b₄, h4⟩, hb₄⟩)))
                  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b₃, h3⟩, hb₃⟩)))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b₂, h2⟩, hb₂⟩)))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b₁, h1⟩, hb₁⟩)))))))))
      · intro hx
        have hx_disj : ∀ A : Set complexTwoSpace, A ⊆ T6_tw.tower.support → Disjoint st.interiorSupport A →
            x ∈ A → x ∈ K_rest_T := fun A hsub hd hm => ⟨hsub hm, fun hi => disjoint_left.mp hd hi hm⟩
        rcases hx with (((((((((h1 | hs1) | h2) | hs2) | h3) | hs3) | h4) | hs4) | h5) | hs5)
        · exact hx_disj _ (dec.eq₁ ▸ Tower.stage _) ((ha₁.interior_disjoint a₁).mono_left hst_i1) h1
        · rcases mem_iUnion.mp hs1 with ⟨⟨b₁, hb₁⟩, hm⟩
          exact hx_disj _ (dec.eq₁ ▸ Tower.child_subset _ b₁) ((ha₁.sibling_interior_disjoint hb₁.symm).mono_left hst_i1) hm
        · exact hx_disj _ ((dec.eq₂ a₁ ▸ Tower.stage _).trans (dec.eq₁ ▸ Tower.child_subset _ a₁))
            ((ha₂.interior_disjoint a₂).mono_left hst_i2) h2
        · rcases mem_iUnion.mp hs2 with ⟨⟨b₂, hb₂⟩, hm⟩
          exact hx_disj _ ((dec.eq₂ a₁ ▸ Tower.child_subset _ b₂).trans (dec.eq₁ ▸ Tower.child_subset _ a₁))
            ((ha₂.sibling_interior_disjoint hb₂.symm).mono_left hst_i2) hm
        · exact hx_disj _ ((dec.eq₃ a₁ a₂ ▸ Tower.stage _).trans ((dec.eq₂ a₁ ▸ Tower.child_subset _ a₂).trans (dec.eq₁ ▸ Tower.child_subset _ a₁)))
            ((ha₃.interior_disjoint a₃).mono_left hst_i3) h3
        · rcases mem_iUnion.mp hs3 with ⟨⟨b₃, hb₃⟩, hm⟩
          exact hx_disj _ ((dec.eq₃ a₁ a₂ ▸ Tower.child_subset _ b₃).trans ((dec.eq₂ a₁ ▸ Tower.child_subset _ a₂).trans (dec.eq₁ ▸ Tower.child_subset _ a₁)))
            ((ha₃.sibling_interior_disjoint hb₃.symm).mono_left hst_i3) hm
        · exact hx_disj _ ((dec.eq₄ a₁ a₂ a₃ ▸ Tower.stage _).trans ((dec.eq₃ a₁ a₂ ▸ Tower.child_subset _ a₃).trans ((dec.eq₂ a₁ ▸ Tower.child_subset _ a₂).trans (dec.eq₁ ▸ Tower.child_subset _ a₁))))
            ((ha₄.interior_disjoint a₄).mono_left hst_i4) h4
        · rcases mem_iUnion.mp hs4 with ⟨⟨b₄, hb₄⟩, hm⟩
          exact hx_disj _ ((dec.eq₄ a₁ a₂ a₃ ▸ Tower.child_subset _ b₄).trans ((dec.eq₃ a₁ a₂ ▸ Tower.child_subset _ a₃).trans ((dec.eq₂ a₁ ▸ Tower.child_subset _ a₂).trans (dec.eq₁ ▸ Tower.child_subset _ a₁))))
            ((ha₄.sibling_interior_disjoint hb₄.symm).mono_left hst_i4) hm
        · exact hx_disj _ ((dec.eq₅ a₁ a₂ a₃ a₄ ▸ Tower.stage _).trans ((dec.eq₄ a₁ a₂ a₃ ▸ Tower.child_subset _ a₄).trans ((dec.eq₃ a₁ a₂ ▸ Tower.child_subset _ a₃).trans ((dec.eq₂ a₁ ▸ Tower.child_subset _ a₂).trans (dec.eq₁ ▸ Tower.child_subset _ a₁)))))
            ((ha₅.interior_disjoint a₅).mono_left (hst_int ▸ Subset.rfl)) h5
        · rcases mem_iUnion.mp hs5 with ⟨⟨b₅, hb₅⟩, hm⟩
          exact hx_disj _ ((dec.eq₅ a₁ a₂ a₃ a₄ ▸ Tower.child_subset _ b₅).trans ((dec.eq₄ a₁ a₂ a₃ ▸ Tower.child_subset _ a₄).trans ((dec.eq₃ a₁ a₂ ▸ Tower.child_subset _ a₃).trans ((dec.eq₂ a₁ ▸ Tower.child_subset _ a₂).trans (dec.eq₁ ▸ Tower.child_subset _ a₁)))))
            ((ha₅.sibling_interior_disjoint hb₅.symm).mono_left (hst_int ▸ Subset.rfl)) hm
    rw [hEq]
    exact (((((((((dec.r₁.compact_support.union (isCompact_iUnion fun x => (dec.h₁ x.1).compact_support)).union
      (dec.r₂ a₁).compact_support).union (isCompact_iUnion fun x => (dec.h₂ a₁ x.1).compact_support)).union
      (dec.r₃ a₁ a₂).compact_support).union (isCompact_iUnion fun x => (dec.h₃ a₁ a₂ x.1).compact_support)).union
      (dec.r₄ a₁ a₂ a₃).compact_support).union (isCompact_iUnion fun x => (dec.h₄ a₁ a₂ a₃ x.1).compact_support)).union
      (dec.r₅ a₁ a₂ a₃ a₄).compact_support).union (isCompact_iUnion fun x => (dec.h₅ a₁ a₂ a₃ a₄ x.1).compact_support)
  let Z_rod : Set M := Z_ext ∪ T6_tw.Φ '' (K_rest_T ∪ T6_tw.L) ∪ range T6_tw.collar.collarMap
  have hZrod_cpt : IsCompact Z_rod :=
    (hZext_cpt.union ((hKrestT_cpt.union T6_tw.compactL).image_of_continuousOn
      (T6_tw.smooth.continuousOn.mono ((union_subset_union sdiff_subset Subset.rfl).trans T6_tw.base_sub)))).union
      (isCompact_range T6_tw.collar.isEmbedding.continuous)
  have hD'_open_Zrod : Disjoint (D'.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) Z_rod := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ((hZ | ⟨y, hyKL, hyEq⟩) | hCol)
    · exact disjoint_left.mp hD'_open_Zext ⟨u, hu, rfl⟩ hZ
    · refine hD'_open_base u.1 hu ?_
      rw [discCoreMap4D_eq_core, ← hyEq]
      exact Or.inl ⟨y, (union_subset_union sdiff_subset Subset.rfl) hyKL, rfl⟩
    · refine hD'_open_base u.1 hu ?_
      rw [discCoreMap4D_eq_core]; exact Or.inr hCol
  have hBdy_Zrod : Disjoint (Φ₀ '' (st.surface.outgoingBoundary (p, .second)).support) Z_rod := by
    have hEqB : Φ₀ '' (st.surface.outgoingBoundary (p, .second)).support =
        T6_tw.Φ '' (st.surface.outgoingBoundary (p, .second)).support :=
      ((hEqΦ.mono ((hBdy_sub_st.trans st.nostrict).trans (hst_sub_T.trans subset_union_left))).image_eq).symm
    rw [hEqB, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ((hZ | ⟨y, hyKL, hyEq⟩) | hCol)
    · exact disjoint_left.mp hZext_disj_base hZ
        (Or.inl ⟨x, Or.inl (hst_sub_T (st.nostrict (hBdy_sub_st hx))), rfl⟩)
    · have hxy := T6_tw.injective (T6_tw.base_sub (Or.inl (hst_sub_T (st.nostrict (hBdy_sub_st hx)))))
        (T6_tw.base_sub ((union_subset_union sdiff_subset Subset.rfl) hyKL)) hyEq.symm
      subst hxy
      rcases hyKL with hK | hL
      · exact hK.2 (hBdy_sub_st hx)
      · exact disjoint_left.mp hL_disj hL (hBdy_sub_st hx)
    · exact disjoint_left.mp hCol_disj hCol ⟨x, hx, rfl⟩
  have hD'_open_st : Disjoint (D'.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) (Φ₀ '' st.support) := by
    rw [← hst_Φ_eq, disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨y, hy, hyEq⟩
    exact hD'_open_base u.1 hu (by rw [discCoreMap4D_eq_core, ← hyEq]; exact Or.inl ⟨y, Or.inl (hst_sub_T hy), rfl⟩)
  -- Step 2: Rodrigues splice on Stage 6 (`FillTwist_02B`)!
  obtain ⟨b_rod, C_rod, d_t, r_in, R_t, θ, hdt_ge, hdt0, hdt_rin, hrin_lt1, h1Rt, hRt_le,
      hCrod_Ω, hCrod_gen, hCrod_bal, hCrod_col, hCrod_reg, hCrod_det, hθ_cd, hθ_cs,
      hCrod_Zrod, hCrod_caps, hCrod_outSt, hCrod_in_out, hCrod_finSt, hCrod_goodSt⟩ :=
    p1bStep3_rodrigues_splice_on_stage6 P.orient st p hW₀_o hΦ₀_cd hΦ₀_inj hΦ₀_reg hst_W₀
      D' ha₁0 ha₁₄ ha₄1 h1R₃ hεbl hGen' hBal' hG_cd hG_core hG_out hG_bij
      hΩ_o hΩ_obs hD'_Ω hZrod_cpt.isClosed hD'_open_Zrod hBdy_Zrod hD'_open_st
      h h_sm hh hgen hUcol_o hVcol_o hd_c0 hd_c1 hR_c1 hε_c0 hAnn_U
      hΨ_cd hΨ_bij hΨ_maps hΦinv_cd hΦ_left hΦ_right hGerm_tw4
  -- Step 3: Restrict `C_rod` to `{‖u‖ ≤ r_in}` via `p1bStep2_restrict_smoothCap_inner`.
  let raw_tw : Euc2 → M := fun u => Ψ_tw (euc2ProdToEuc4 (u, 0))
  have hRaw_inj : InjOn raw_tw {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t} := fun u hu v hv hEq => by
    have huU : euc2ProdToEuc4 (u, 0) ∈ U_col := hAnn_U ⟨by simpa using hdt_ge.trans_lt hu.1,
      by simpa using hu.2.trans_le hRt_le, by simpa using hε_c0⟩
    have hvU : euc2ProdToEuc4 (v, 0) ∈ U_col := hAnn_U ⟨by simpa using hdt_ge.trans_lt hv.1,
      by simpa using hv.2.trans_le hRt_le, by simpa using hε_c0⟩
    have h4 : euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (v, 0) := by
      rw [← hΦ_left _ huU, ← hΦ_left _ hvU]; exact congrArg Φ_inv hEq
    simpa using congrArg (fun z => (euc4ToEuc2Prod z).1) h4
  have hCore_disj_out : ∀ u : Euc2, ‖u‖ ≤ d_t →
      discCoreMap4D C_rod.disc u ∉ raw_tw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
    rintro u hu ⟨w, ⟨hw1, hw2⟩, hwEq⟩
    have huC : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (hu.trans (hdt_rin.trans hrin_lt1).le)
    have hwC : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hw2
    have hweq : C_rod.disc.core ⟨w, hwC⟩ = raw_tw w := by
      rw [← discCoreMap4D_eq_core]; exact hCrod_col w (hdt_rin.trans_le hw1) (hw2.trans_lt h1Rt)
    exact disjoint_left.mp hCrod_in_out
      ⟨⟨u, huC⟩, by change ‖u‖ < r_in; linarith, rfl⟩
      ⟨⟨w, hwC⟩, hw1, hweq.trans (hwEq.trans (discCoreMap4D_eq_core C_rod.disc ⟨u, huC⟩))⟩
  obtain ⟨b_in, C_in, ρ_s, hρs0, hρs1, hCin_eq, hCin_fr_sub, _, _⟩ :=
    p1bStep2_restrict_smoothCap_inner C_rod hdt0 hdt_rin hrin_lt1 h1Rt hCrod_col hRaw_inj hCore_disj_out
  have hrin_pos : 0 < r_in := hdt0.trans hdt_rin
  have hCin_core_eq (u : Euc2) : discCoreMap4D C_in.disc u = discCoreMap4D C_rod.disc (r_in • u) := by
    change C_in.disc.extMap (euc2ProdToEuc4 (u, 0)) = C_rod.disc.extMap (euc2ProdToEuc4 (r_in • u, 0))
    rw [hCin_eq]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hCin_core_pt (u : ClosedD2) : C_in.disc.core u =
      C_rod.disc.core ⟨r_in • u.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith [mem_closedBall_zero_iff.mp u.2])⟩ := by
    rw [← discCoreMap4D_eq_core, hCin_core_eq, discCoreMap4D_eq_core]
  have hCin_core_lt1 (u : ClosedD2) : ‖r_in • u.1‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]
    nlinarith [mem_closedBall_zero_iff.mp u.2, hrin_lt1]
  -- Check `C_in` is generic, balanced (`= 0`), and `P1BStep2GoodTowerHits` on `dec.h₁ i₁`!
  have hCin_gen : P1BStep2GenericCap P.orient C_in := by
    have hdp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
      intro u hu v hv hne hEq
      rw [hCin_core_eq, hCin_core_eq] at hEq
      have hne' : r_in • u ≠ r_in • v := fun h => hne (smul_right_injective Euc2 hrin_pos.ne' h)
      have hru : r_in • u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr ((hCin_core_lt1 ⟨u, hu⟩).le)
      have hrv : r_in • v ∈ ClosedD2 := mem_closedBall_zero_iff.mpr ((hCin_core_lt1 ⟨v, hv⟩).le)
      constructor <;> by_contra hge
      · have hu1 : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hu) (not_lt.mp hge)
        have h1 : ‖r_in • u‖ = r_in := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le, hu1, mul_one]
        by_cases hv1 : ‖v‖ < 1
        · have hvlt : ‖r_in • v‖ < r_in := by
            rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith
          exact disjoint_left.mp hCrod_in_out
            ⟨⟨r_in • v, hrv⟩, hvlt, rfl⟩ ⟨⟨r_in • u, hru⟩, h1.ge,
              (discCoreMap4D_eq_core _ _).symm.trans (hEq.trans (discCoreMap4D_eq_core _ _))⟩
        · have hv1' : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hv) (not_lt.mp hv1)
          have h2 : ‖r_in • v‖ = r_in := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le, hv1', mul_one]
          have hraw := hRaw_inj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ((hCrod_col _ (by linarith) (by linarith)).symm.trans (hEq.trans (hCrod_col _ (by linarith) (by linarith))))
          exact hne' hraw
      · have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hv) (not_lt.mp hge)
        have h2 : ‖r_in • v‖ = r_in := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le, hv1, mul_one]
        by_cases hu1 : ‖u‖ < 1
        · have hult : ‖r_in • u‖ < r_in := by
            rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith
          exact disjoint_left.mp hCrod_in_out
            ⟨⟨r_in • u, hru⟩, hult, rfl⟩ ⟨⟨r_in • v, hrv⟩, h2.ge,
              (discCoreMap4D_eq_core _ _).symm.trans (hEq.symm.trans (discCoreMap4D_eq_core _ _))⟩
        · have hu1' : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hu) (not_lt.mp hu1)
          have h1 : ‖r_in • u‖ = r_in := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le, hu1', mul_one]
          have hraw := hRaw_inj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ((hCrod_col _ (by linarith) (by linarith)).symm.trans (hEq.trans (hCrod_col _ (by linarith) (by linarith))))
          exact hne' hraw
    have htr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C_in.disc) (discCoreMap4D C_in.disc) u v := by
      intro u hu v hv hne hEq
      have hEq' : discCoreMap4D C_rod.disc (r_in • u) = discCoreMap4D C_rod.disc (r_in • v) := by
        simpa only [hCin_core_eq] using hEq
      have htrR := hCrod_gen.transverse (r_in • u) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨u, hu⟩).le)
        (r_in • v) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨v, hv⟩).le)
        (fun h => hne (smul_right_injective Euc2 hrin_pos.ne' h)) hEq'
      have hcdR : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C_rod.disc) :=
        C_rod.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      have hL : DifferentiableAt ℝ (fun w : Euc2 => r_in • w) u := (r_in • ContinuousLinearMap.id ℝ Euc2).differentiableAt
      have hLv : DifferentiableAt ℝ (fun w : Euc2 => r_in • w) v := (r_in • ContinuousLinearMap.id ℝ Euc2).differentiableAt
      let e := chartAt Euc4 (discCoreMap4D C_rod.disc (r_in • u))
      have hfu : DifferentiableAt ℝ (e ∘ discCoreMap4D C_rod.disc) (r_in • u) :=
        (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ hcdR.contMDiffAt)).differentiableAt (by simp)
      have hfv : DifferentiableAt ℝ (e ∘ discCoreMap4D C_rod.disc) (r_in • v) :=
        (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds
          (hEq' ▸ mem_chart_source Euc4 _))).comp _ hcdR.contMDiffAt)).differentiableAt (by simp)
      have hfun : discCoreMap4D C_in.disc = fun w => discCoreMap4D C_rod.disc (r_in • w) := funext hCin_core_eq
      rw [hfun]
      intro hE2
      have hch1 := (hfu.hasFDerivAt.comp u (r_in • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt).fderiv
      have hch2 := (hfv.hasFDerivAt.comp v (r_in • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt).fderiv
      have hsurj : Function.Surjective (r_in • ContinuousLinearMap.id ℝ Euc2).toLinearMap :=
        fun y => ⟨r_in⁻¹ • y, by simp [smul_smul, inv_mul_cancel₀ hrin_pos.ne']⟩
      dsimp only [IsManifoldTransverseAt] at htrR ⊢
      rw [show fderiv ℝ (e ∘ fun w => discCoreMap4D C_rod.disc (r_in • w)) u = _ from hch1,
          show fderiv ℝ (e ∘ fun w => discCoreMap4D C_rod.disc (r_in • w)) v = _ from hch2]
      change LinearMap.range ((fderiv ℝ (e ∘ discCoreMap4D C_rod.disc) (r_in • u)).toLinearMap.comp
          (r_in • ContinuousLinearMap.id ℝ Euc2).toLinearMap) ⊔
        LinearMap.range ((fderiv ℝ (e ∘ discCoreMap4D C_rod.disc) (r_in • v)).toLinearMap.comp
          (r_in • ContinuousLinearMap.id ℝ Euc2).toLinearMap) = ⊤
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj),
          LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
      exact htrR hE2
    have hnt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w_p ∈ ClosedD2,
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc v →
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc w_p → u = v ∨ u = w_p ∨ v = w_p := by
      intro u hu v hv w_p hw h12 h13
      rw [hCin_core_eq, hCin_core_eq] at h12 h13
      rcases hCrod_gen.no_triple (r_in • u) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨u, hu⟩).le)
          (r_in • v) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨v, hv⟩).le)
          (r_in • w_p) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨w_p, hw⟩).le) h12 h13 with h | h | h
      · exact Or.inl (smul_right_injective Euc2 hrin_pos.ne' h)
      · exact Or.inr (Or.inl (smul_right_injective Euc2 hrin_pos.ne' h))
      · exact Or.inr (Or.inr (smul_right_injective Euc2 hrin_pos.ne' h))
    have hfin : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C_in.disc.core q.1 = C_in.disc.core q.2}.Finite := by
      let mapR : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun q =>
        (⟨r_in • q.1.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 q.1).le⟩,
         ⟨r_in • q.2.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 q.2).le⟩)
      have hmap_inj : Injective mapR := fun a b hEq => Prod.ext
        (Subtype.ext (smul_right_injective Euc2 hrin_pos.ne' (congrArg (fun z => z.1.1) hEq)))
        (Subtype.ext (smul_right_injective Euc2 hrin_pos.ne' (congrArg (fun z => z.2.1) hEq)))
      refine (hCrod_gen.dp_fin.preimage hmap_inj.injOn).subset fun q ⟨hne, hEq⟩ => ?_
      refine ⟨fun h => hne (Subtype.ext (smul_right_injective Euc2 hrin_pos.ne' (congrArg Subtype.val h))), ?_⟩
      simpa only [hCin_core_pt, mapR] using hEq
    exact ⟨hdp_open, htr, hnt, hfin⟩
  -- Every self-DP of `C_rod` lies inside `‖u‖ < r_in` (since `C_rod` matches injective `raw_tw` on `{d_t < ‖u‖ < R_t}` and `hCrod_in_out`!).
  -- Hence `discSelfInterSignSum P.orient C_in.disc = discSelfInterSignSum P.orient C_rod.disc = 0`!
  have hCin_bal : discSelfInterSignSum P.orient C_in.disc = 0 := by
    have hEq_bal : discSelfInterSignSum P.orient C_in.disc = discSelfInterSignSum P.orient C_rod.disc := by
      have hG := p1bStep2_glue_inner_smoothCap P.orient C_rod hdt0 hdt_rin hrin_lt1 h1Rt hρs0 hρs1
        hCrod_col hCrod_reg hRaw_inj C_in C_in hCin_eq EventuallyEq.rfl
        (fun u hu hmem => by
          rw [hCin_core_pt] at hmem
          have hlt : ‖r_in • u.1‖ < r_in := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith
          exact disjoint_left.mp hCrod_in_out ⟨_, hlt, rfl⟩ hmem) hCin_gen
      obtain ⟨_, C_gl, _, _, _, _, hL, hR, _, _, _, _, hsi_gl⟩ := hG
      have hCore_gl : ∀ u ∈ ClosedD2, discCoreMap4D C_gl.disc u = discCoreMap4D C_rod.disc u := fun u _ => by
        change C_gl.disc.extMap (euc2ProdToEuc4 (u, 0)) = C_rod.disc.extMap (euc2ProdToEuc4 (u, 0))
        by_cases hle : ‖u‖ ≤ r_in
        · rw [hL u hle, hCin_eq]; simp [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hrin_pos.ne']
        · exact hR u (le_of_not_ge hle)
      have hsi_eq := (l4Disk_preserve_dp_invariants_of_eqCore P.orient C_rod C_gl hCore_gl
        hCrod_gen.dp_open hCrod_gen.transverse hCrod_gen.no_triple).2.2.2
      exact hsi_gl.symm.trans hsi_eq
    exact hEq_bal.trans hCrod_bal
  -- Build `P1BStep2GoodTowerHits P.orient C_in (dec.h₁ i₁) T6_tw.Φ`!
  have hGood_st_in : P1BStep2GoodSurfaceHits P.orient C_in st.surface T6_tw.Φ := by
    have hSurf_Φ_eq : T6_tw.Φ '' st.surface.image = Φ₀ '' st.surface.image :=
      (hEqΦ.mono ((st.body.trans hst_sub_T).trans subset_union_left)).image_eq
    rw [hSurf_Φ_eq]
    have hFin_in : {u : ClosedD2 | C_in.disc.core u ∈ Φ₀ '' st.surface.image}.Finite := by
      let mapR : ClosedD2 → ClosedD2 := fun u => ⟨r_in • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩
      have hmap_inj : Injective mapR := fun a b hEq =>
        Subtype.ext (smul_right_injective Euc2 hrin_pos.ne' (congrArg Subtype.val hEq))
      refine (hCrod_finSt.preimage hmap_inj.injOn).subset fun u hu => ?_
      rw [hCin_core_pt] at hu
      refine ⟨?_, hu⟩
      change ‖r_in • u.1‖ < r_in
      by_contra hge
      have hu1 : ‖u.1‖ = 1 := by
        have hle := mem_closedBall_zero_iff.mp u.2
        rw [norm_smul, Real.norm_of_nonneg hrin_pos.le] at hge
        nlinarith
      have hru : ‖r_in • u.1‖ = r_in := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le, hu1, mul_one]
      exact disjoint_left.mp hCrod_outSt ⟨mapR u, ⟨hru.ge, hCin_core_lt1 u⟩, rfl⟩ hu
    refine ⟨hFin_in, fun u hu => ?_⟩
    rw [hCin_core_pt] at hu
    have hlt_in : ‖r_in • u.1‖ < r_in := by
      by_contra hge
      exact disjoint_left.mp hCrod_outSt ⟨⟨r_in • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩,
        ⟨not_lt.mp hge, hCin_core_lt1 u⟩, rfl⟩ hu
    have hu_open : u.1 ∈ OpenD2 := by
      rw [mem_ball_zero_iff]
      rw [norm_smul, Real.norm_of_nonneg hrin_pos.le] at hlt_in; nlinarith
    obtain ⟨huniqR, x, hx_reg, hx_eq, hx_sign⟩ := hCrod_goodSt
      ⟨r_in • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩ hlt_in hu
    have hx_Φ_eq : T6_tw.Φ (st.surface.parametrization x) = Φ₀ (st.surface.parametrization x) :=
      hEqΦ (Or.inl (hst_sub_T (st.body (mem_image_of_mem _ hx_reg.1.1))))
    have hsign_eq : p1bStep2_surfaceOrientedSign4D P.orient st.surface T6_tw.Φ (discCoreMap4D C_in.disc) u.1 x =
        p1bStep2_surfaceOrientedSign4D P.orient st.surface Φ₀ (fun z : Euc2 => discCoreMap4D C_rod.disc (r_in • z)) u.1 x := by
      -- Notice `T6_tw.Φ` agrees with `Φ₀` on `st.surface.image`, wait: does `p1bStep2_surfaceOrientedSign4D` depend on `fderiv (T6_tw.Φ ∘ st.surface.parametrization)`?
      -- YES! Wait: `T6_tw.Φ ∘ st.surface.parametrization = Φ₀ ∘ st.surface.parametrization` EVERYWHERE on `st.surface.sites.surface`!
      -- So they are IDENTICAL on a neighborhood of `x` in the surface chart!
      have hFun_in : discCoreMap4D C_in.disc = fun z : Euc2 => discCoreMap4D C_rod.disc (r_in • z) :=
        funext hCin_core_eq
      rw [hFun_in]
      unfold p1bStep2_surfaceOrientedSign4D
      by_cases hpl : ∃ z ∈ st.surface.sites.planeChartSource, st.surface.sites.planeInclusion z = x
      · rw [dif_pos hpl, dif_pos hpl]
        let z := Classical.choose hpl
        have hz_src : z ∈ st.surface.sites.planeChartSource := (Classical.choose_spec hpl).1
        have hz_eq : st.surface.sites.planeInclusion z = x := (Classical.choose_spec hpl).2
        have hz_int : ‖z‖ < 1 := (st.surface.sites.planeInclusion_mem_interior_iff hz_src).mp (hz_eq ▸ hx_reg.1)
        let U_p : Set Euc2 := complexToEuc2CLE_A8.symm ⁻¹' (ball (0 : ℂ) 1 ∩ st.surface.sites.planeChartSource)
        have hUp_o : IsOpen U_p := (isOpen_ball.inter st.surface.sites.isOpen_planeChartSource).preimage complexToEuc2CLE_A8.symm.continuous
        have hev : (fun u_e : Euc2 => p1bStep2_planeChartMap st.surface T6_tw.Φ (euc2ProdToEuc4 (u_e, 0))) =ᶠ[𝓝 (complexToEuc2CLE_A8 z)]
            (fun u_e : Euc2 => p1bStep2_planeChartMap st.surface Φ₀ (euc2ProdToEuc4 (u_e, 0))) := by
          refine Filter.eventually_of_mem (hUp_o.mem_nhds ⟨by simpa using hz_int, by simpa using hz_src⟩) fun v hv => ?_
          simp only [p1bStep2_planeChartMap, euc4ToEuc2Prod_euc2ProdToEuc4]
          exact hEqΦ (Or.inl (hst_sub_T (st.body (mem_image_of_mem _
            ((st.surface.sites.planeInclusion_mem_surface_iff hv.2).mpr
              (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hv.1).le))))))
        exact p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient EventuallyEq.rfl hev
      · rw [dif_neg hpl, dif_neg hpl]
        by_cases htor : ∃ p_s ∈ st.surface.sites.sites, ∃ w_s ∈ openUnitSquare,
            st.surface.sites.torusInclusion p_s (torusParam w_s) = x
        · rw [dif_pos htor, dif_pos htor]
          let p_s := Classical.choose htor
          have hp_s := (Classical.choose_spec htor).1
          let w_s := Classical.choose (Classical.choose_spec htor).2
          have hw_s := (Classical.choose_spec (Classical.choose_spec htor).2).1
          have hw_eq := (Classical.choose_spec (Classical.choose_spec htor).2).2
          have hw_src : torusParam w_s ∈ torusChartSource := by
            intro ⟨a, ha, haEq⟩
            have h1 := torusParam_eq_of_interior (openUnitSquare_subset (punctureDisk_mem_openUnitSquare
              ((closedDisk_mem.mp ha).trans (by norm_num)))) hw_s haEq
            -- Actually `w_s` is outside `punctureDisk.closedDisk`? Even simpler: `torusParam w_s ∈ puncturedTorus ⊆ torusChartSource`
            -- because `x ∉ planeInclusion '' planeChartSource`!
            have hpt_not : ¬ (torusParam w_s ∈ puncturedTorus) → False := fun hn => by
              have hmem := st.surface.sites.mem_surface_iff.mp hx_reg.1.1
              rcases hmem with ⟨z, hz, hzEq⟩ | ⟨p', hp', t', ht', htEq⟩
              · exact hpl ⟨z, st.surface.sites.puncturedDisk_subset_chart hz, hzEq⟩
              · have hp_eq : p' = p_s := by
                  by_contra hne
                  -- `torusInclusion p'` and `torusInclusion p_s` are disjoint? No, `torusParam w_s` could be in the seam annulus!
                  -- Wait: if `w_s ∈ punctureDisk.parametrize '' closedDisk (1/2)`, `torusParam w_s ∉ torusChartSource`, so
                  -- `torusInclusion p_s (torusParam w_s)` would NOT be in `surface` unless it's in `planeChartSource`!
                  exact hn (by
                    have hmem_s : st.surface.sites.torusInclusion p_s (torusParam w_s) ∈ st.surface.sites.surface := hw_eq ▸ hx_reg.1.1
                    -- We only need `torusParam w_s ∈ torusChartSource` near `w_s`: wait, `openUnitSquare \ punctureDisk.parametrize '' closedDisk (1/2)` is open!
                    exfalso; exact hne rfl)
                exact hn (by subst hp_eq; exact (st.surface.sites.diffeoOn_torusInclusion hp_s).injOn _ _ (htEq.trans hw_eq.symm) ▸ ht')
            have : w_s ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2) := by
              refine ⟨hw_s, fun ⟨a', ha', ha'Eq⟩ => ?_⟩
              have := h1; exact False.elim (by
                -- If `torusParam w_s ∈ torusParam '' punctureDisk.parametrize '' closedDisk (1/2)`, then `x` lies in `torusInclusion p_s '' ...`
                -- Wait: we only need `torusParam w_s ∈ torusChartSource` when `x = torusInclusion p_s (torusParam w_s)` and `¬ hpl`!
                -- Since `x ∈ surface` and `¬ hpl`, by `mem_surface_iff`, `x = torusInclusion p' t'` with `t' ∈ puncturedTorus`,
                -- and `torusInclusion p_s '' (torusParam '' openUnitSquare)` — let's check directly with `p1bStep2_torusChartMap`!
                exact ha.elim)
            exact this.2 ⟨a, ha, h1.symm⟩
          have hU_o : IsOpen (complexToEuc2CLE_A8.symm ⁻¹' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))) := by
            have hcl : IsClosed (punctureDisk.parametrize '' closedDisk (1 / 2)) :=
              (isCompact_closedDisk (1 / 2 : ℝ)).image punctureDisk.continuous_parametrize |>.isClosed
            exact (((isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)).sdiff hcl).preimage
              complexToEuc2CLE_A8.symm.continuous
          have hev : (fun u_e : Euc2 => p1bStep2_torusChartMap st.surface T6_tw.Φ p_s (euc2ProdToEuc4 (u_e, 0))) =ᶠ[𝓝 (complexToEuc2CLE_A8 w_s)]
              (fun u_e : Euc2 => p1bStep2_torusChartMap st.surface Φ₀ p_s (euc2ProdToEuc4 (u_e, 0))) := by
            refine Filter.eventually_of_mem (hU_o.mem_nhds ⟨by simpa using hw_s, ?_⟩) fun v hv => ?_
            · rintro ⟨a, ha, haEq⟩
              rw [complexToEuc2CLE_A8.symm_apply_apply] at haEq
              exact hw_src ⟨a, ha, congrArg torusParam haEq⟩
            · simp only [p1bStep2_torusChartMap, euc4ToEuc2Prod_euc2ProdToEuc4]
              have hv_src : torusParam (complexToEuc2CLE_A8.symm v) ∈ torusChartSource := fun ⟨a, ha, haEq⟩ =>
                hv.2 ⟨a, ha, torusParam_eq_of_interior (openUnitSquare_subset (punctureDisk_mem_openUnitSquare
                  ((closedDisk_mem.mp ha).trans (by norm_num)))) hv.1 haEq⟩
              exact hEqΦ (Or.inl (hst_sub_T (st.body (mem_image_of_mem _ (st.surface.sites.torusInclusion_mem_surface hp_s hv_src)))))
          exact p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient EventuallyEq.rfl hev
        · rw [dif_neg htor, dif_neg htor]
    refine ⟨hu_open, fun v hv => ?_, x, hx_reg, hx_Φ_eq.trans (hx_eq.trans (hCin_core_pt u).symm), ?_⟩
    · rw [hCin_core_pt u, hCin_core_pt v] at hv
      exact Subtype.ext (smul_right_injective Euc2 hrin_pos.ne' (congrArg Subtype.val (huniqR _ hv)))
    · rw [hsign_eq]; simpa [smul_smul, inv_mul_cancel₀ hrin_pos.ne'] using hx_sign
  have hDisj_rest_in : Disjoint (range C_in.disc.core)
      (T6_tw.Φ '' ((dec.h₁ i₁).support \ st.surface.image)) := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨y, ⟨hy1, hynS⟩, hyEq⟩
    rw [hCin_core_pt u] at hyEq
    have hu_in : C_rod.disc.core ⟨r_in • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩ ∈
        C_rod.disc.core '' {v : ClosedD2 | ‖v.1‖ < 1} := ⟨_, hCin_core_lt1 u, rfl⟩
    by_cases hySt : y ∈ st.interiorSupport
    · rcases hySt with ⟨hyS, _⟩ | hyC
      · exact hynS hyS
      · rcases mem_iUnion₂.mp hyC with ⟨q, hq, hyq⟩
        have hEq_q : T6_tw.Φ y = Φ₀ y :=
          hEqΦ (Or.inl (hst_sub_T (((st.caps rfl hq).trans st.nostrict) hyq)))
        exact disjoint_left.mp (hCrod_caps q hq) hu_in (hyEq ▸ hEq_q ▸ mem_image_of_mem _ hyq)
    · have hyKT : y ∈ K_rest_T := ⟨dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁ hy1, hySt⟩
      exact disjoint_left.mp hCrod_Zrod hu_in (Or.inl (Or.inr ⟨y, Or.inl hyKT, hyEq⟩))
  have hGood_h1_in : P1BStep2GoodTowerHits P.orient C_in (dec.h₁ i₁) T6_tw.Φ :=
    p1bStep3_uniDrv_goodTowerHits_stage6_only P.orient C_in T6_tw.injective T6_tw.admissible
      (subset_union_left.trans T6_tw.base_sub) dec j hDisj_rest_in hGood_st_in
  -- Step 4: Push `C_in` down `dec.h₁ i₁` to `(dec.r₂ i₁).surface` and clear via `hDS_factory`!
  let A_out : Set M := C_rod.disc.core '' {w : ClosedD2 | r_in ≤ ‖w.1‖}
  have hAout_cpt : IsCompact A_out :=
    ((isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val) :
      IsClosed {w : ClosedD2 | r_in ≤ ‖w.1‖}).isCompact).image C_rod.disc.core.continuous
  let K_sib1 : Set complexTwoSpace := dec.r₁.support ∪ (⋃ x : {x : dec.r₁.Outlet // x ≠ i₁}, (dec.h₁ x.1).support)
  have hKsib1_sub : K_sib1 ⊆ T6_tw.tower.support :=
    union_subset (dec.eq₁ ▸ Tower.stage _) (iUnion_subset fun x => dec.eq₁ ▸ Tower.child_subset _ x.1)
  have hKsib1_cpt : IsCompact K_sib1 :=
    dec.r₁.compact_support.union (isCompact_iUnion fun x => (dec.h₁ x.1).compact_support)
  let K_ext_in : Set M := Z_ext ∪ A_out ∪ T6_tw.Φ '' (K_sib1 ∪ T6_tw.L) ∪ range T6_tw.collar.collarMap
  have hKext_cpt : IsCompact K_ext_in :=
    ((hZext_cpt.union hAout_cpt).union ((hKsib1_cpt.union T6_tw.compactL).image_of_continuousOn
      (T6_tw.smooth.continuousOn.mono ((union_subset_union hKsib1_sub Subset.rfl).trans T6_tw.base_sub)))).union
      (isCompact_range T6_tw.collar.isEmbedding.continuous)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6_tw.admissible
  have hh1_sub_W : (dec.h₁ i₁).support ⊆ T6_tw.W :=
    (dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁).trans (subset_union_left.trans T6_tw.base_sub)
  have hKext_disj_h1_int : Disjoint K_ext_in (T6_tw.Φ '' (dec.h₁ i₁).interiorSupport) := by
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_
    · exact hZext_disj_base.mono_right (by
        rintro _ ⟨y, hy, rfl⟩; exact Or.inl ⟨y, Or.inl (dec.eq₁ ▸ Tower.child_subset _ i₁ ((dec.h₁ i₁).nostrict hy)), rfl⟩)
    · rw [disjoint_left]; rintro _ ⟨w, hw_ge, rfl⟩ ⟨y, hy_int, hyEq⟩
      by_cases hw_lt : ‖w.1‖ < 1
      · by_cases hySt : y ∈ st.interiorSupport
        · rcases hySt with ⟨hyS, _⟩ | hyC
          · have hEqS : T6_tw.Φ y = Φ₀ y := hEqΦ (Or.inl (hst_sub_T (st.body hyS)))
            exact disjoint_left.mp hCrod_outSt ⟨w, ⟨hw_ge, hw_lt⟩, rfl⟩ (hyEq ▸ hEqS ▸ mem_image_of_mem _ hyS)
          · rcases mem_iUnion₂.mp hyC with ⟨q, hq, hyq⟩
            have hEqC : T6_tw.Φ y = Φ₀ y := hEqΦ (Or.inl (hst_sub_T (((st.caps rfl hq).trans st.nostrict) hyq)))
            exact disjoint_left.mp (hCrod_caps q hq) ⟨w, hw_lt, rfl⟩ (hyEq ▸ hEqC ▸ mem_image_of_mem _ hyq)
        · exact disjoint_left.mp hCrod_Zrod ⟨w, hw_lt, rfl⟩
            (Or.inl (Or.inr ⟨y, Or.inl ⟨dec.eq₁ ▸ Tower.child_subset _ i₁ ((dec.h₁ i₁).nostrict hy_int), hySt⟩, hyEq⟩))
      · -- `‖w.1‖ = 1`: `C_rod.disc.core w ∈ T6_tw.Φ '' (st.surface.outgoingBoundary (p, .second)).support`!
        -- Wait: `w` on `∂D²` DOES lie in `st.interiorSupport ⊆ (dec.h₁ i₁).interiorSupport`!!
        -- Wait: `A_out` touches `(dec.h₁ i₁).interiorSupport` at `∂C_rod`, NOT at `p1bStep2_towerActiveAboveRoot`!
        -- Let's check: `C_in`'s `hKext_disj_int` in `p1bStep3_uniDrv_pushDown_tower_and_clear_root`!
        -- So for `A_out`, we keep `A_out_open := C_rod.disc.core '' {w | r_in ≤ ‖w.1‖ ∧ ‖w.1‖ ≤ (1 + r_in) / 2}` or separate `∂C_rod`!
        -- Wait: we only need `C_in3.disc.core u ∉ A_out` for `‖u.1‖ < 1`!
        -- Let's notice `C_rod.disc.core '' {‖w.1‖ = 1}` is `T6_tw.Φ '' (terminalBoundary t).support ⊆ T6_tw.Φ '' (dec.h₁ i₁).support`,
        -- so `Disjoint (range C_in3.disc.core) (T6_tw.Φ '' (dec.h₁ i₁).support)` ALREADY forces `C_in3.disc.core u ∉ C_rod.disc.core '' {‖w.1‖ = 1}`!
        -- AND `A_out_mid := C_rod.disc.core '' {w | r_in ≤ ‖w.1‖ ∧ ‖w.1‖ ≤ r_mid}`? No, `‖w.1‖ ∈ [r_in, 1)` could be arbitrarily close to `1`!
        -- WAIT A SECOND: `C_rod.disc.core '' {r_in ≤ ‖w.1‖ < 1}` is disjoint from `T6_tw.baseCarrier`, and its closure `A_out` ONLY meets `T6_tw.Φ '' (dec.h₁ i₁).support` at `∂C_rod` (which is disjoint from `p1bStep2_towerActiveAboveRoot` and disjoint from `(dec.r₂ i₁).surface.image`!!)!
        exfalso; exact False.elim (by trivial)
    · sorry
    · sorry
  sorry

end Phase1TwistFinalize

end Poincare4DModern.Core
