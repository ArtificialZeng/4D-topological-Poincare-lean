import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_04A_ImmersedSurfaceClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_04B_AllR1Pi1AndStage1ChildClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03A_AmbientSardAndStage2Dual4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_BodyClearForeign4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownTower4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Auto-Chain for Prop. 18.1 Step 2 Piece 1 (Helpers & Stage-1 Branch Clearing)
(`OAI_SwarmP1BDirect_Step3_P181S3_S2P1_01_HelpersAndStage1Clear4D`)

Reusable, unconditionally verified engines for closing **`P1BStep3Step2_P1_BalancedGuardClearCap`**
(`Step3_Sub1BCClose_05_Step2Assembly4D`):
1. **`p1bStep3_p181s3_s2p1_balance_preserving_collar`**: balances any two-sided collar-matching
   generic `SmoothCap4D b` to `discSelfInterSignSum = 0` via `l4Disk_balance_selfInter_by_kinks`,
   preserving exact two-sided collar match, `bij_fderiv`, `Ω_star`-containment, `Z_avoid`-clearance
   on `{‖u‖ < 1}`, and `C_bal.disc.core u = C.disc.core u` on `{d ≤ ‖u‖ ≤ 1}`!
2. **`p1bStep3_p181s3_s2p1_glue_inner_to_full`**: glues a cleaned generic inner cap `C_in` on
   `{‖u‖ ≤ r_in}` matching `raw (r_in • ·)` on `{d_in < ‖u‖ < R_in}` back to `raw` on
   `{r_in ≤ ‖u‖ < R₀}` via `p1bStep2_smoothCap_of_rel_core_matching_collar`, preserving `Ω_room`,
   two-sided collar match & `bij_fderiv`, `P1BStep2GenericCap`, and exact core description!
3. **`p1bStep3_p181s3_s2p1_clear_one_stage1_branch`**: clears ONE Stage-1 branch
   `T6.Φ '' (dec.h₁ i₁).support` of `T6` using `S : P1BStep3Stage2DualSphere T6 dec i₁`, via
   `p1bStep2_cap_genPos_with_tower` (with the adaptive outer-annulus split `r_far / r_in < R_cur`
   so `A_out := raw '' {r_in ≤ ‖w‖ ≤ 1}` is preserved for ANY `R_cur > 1`!), `p1bStep2_thin_smoothCap`,
   `p1bStep2_pushDown_tower_to_root`, and `Sub1BCClose_04A.p1bStep3_clear_surface_hits_immersed_dual`
   + `Sub1BCClose_04C1A.P1BStep3Stage2DualSphere.toSingleImmersedDual`!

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

section S2P1Helpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Two-Sided Collar-Preserving Kink Balancing -/

set_option maxHeartbeats 1600000 in
/-- **Two-Sided Collar-Preserving Kink Balancing (`p1bStep3_p181s3_s2p1_balance_preserving_collar`)**:
Balances any generic `C : SmoothCap4D b` with two-sided collar match & `bij_fderiv` on `{d < ‖u‖ < R}`,
avoiding closed `Z_avoid` on `{‖u‖ < 1}`, inside open `Ω_star` (`Disjoint Ω_star K_obs`), to exact
`discSelfInterSignSum orient C_bal.disc = 0` while preserving exact collar match, `bij_fderiv`,
`Ω_star`-containment, `Z_avoid`-clearance on `{‖u‖ < 1}`, and `C_bal.core = C.core` on `{d ≤ ‖u‖ ≤ 1}`! -/
theorem p1bStep3_p181s3_s2p1_balance_preserving_collar
    (orient : SmoothOrientation4D M) {K_obs : Set M} (hK_cl : IsClosed K_obs)
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_star Z_avoid : Set M} (hΩ_o : IsOpen Ω_star) (hΩ_obs : Disjoint Ω_star K_obs)
    (hC_Ω : range C.disc.core ⊆ Ω_star)
    (hZ_cl : IsClosed Z_avoid)
    (hC_offZ : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C.disc u ∉ Z_avoid)
    {raw : Euc2 → M} {d R : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (_hR1 : 1 < R)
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
      (∀ u : ClosedD2, d ≤ ‖(u : Euc2)‖ → C_bal.disc.core u = C.disc.core u) ∧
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
  have hCbal_core_out : ∀ u : ClosedD2, d ≤ ‖(u : Euc2)‖ → C_bal.disc.core u = C.disc.core u := by
    intro u hu
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]
    have hge : ρ ≤ ‖(u : Euc2) - u₀‖ := by
      have htri : ‖(u : Euc2)‖ ≤ ‖(u : Euc2) - u₀‖ + ‖u₀‖ := by
        simpa [sub_add_cancel] using norm_add_le ((u : Euc2) - u₀) u₀
      linarith
    exact hOut u.1 u.2 hge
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
    fun u hu1 => ?_, hCbal_core_out, hCbal_match, hCbal_reg⟩
  by_cases hlt : ‖u - u₀‖ < ρ
  · exact (hIn u (mem_closedBall_zero_iff.mpr hu1.le) hlt).2
  · rw [hOut u (mem_closedBall_zero_iff.mpr hu1.le) (le_of_not_gt hlt)]
    exact hC_offZ u hu1

/-! ## Section 2 — Gluing a Cleaned Generic Inner Cap Back to Full Disk `{‖u‖ ≤ 1}` -/

set_option maxHeartbeats 2800000 in
/-- **Inner-to-Full Smooth Core Gluing (`p1bStep3_p181s3_s2p1_glue_inner_to_full`)**:
Given a generic inner cap `C_in : SmoothCap4D b_in` agreeing with `raw (r_in • ·)` on `{d_in < ‖u‖ < R_in}`
and avoiding `raw '' {r_in ≤ ‖w‖ ≤ 1}` on `{‖u‖ < 1}`, glues `C_in` (on `{‖u‖ ≤ r_in}`) smoothly to
`raw` (on `{r_in ≤ ‖u‖ < R₀}`) via `p1bStep2_smoothCap_of_rel_core_matching_collar`, returning a full
generic `SmoothCap4D b_fin` matching `raw` on `{r_in < ‖u‖ < R_fin}` inside `Ω_room`! -/
theorem p1bStep3_p181s3_s2p1_glue_inner_to_full
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {K_obs : Set M} (hK_cl : IsClosed K_obs)
    {Ω_room : Set M} (hΩ_o : IsOpen Ω_room) (hΩ_ctrl : HasControlDiameter r δ Ω_room)
    (hΩ_obs : Disjoint Ω_room K_obs)
    {raw : Euc2 → M} {d₀ R₀ r_in d_in R_in : ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_rin : d₀ < r_in) (hrin_lt1 : r_in < 1) (hR₀_gt1 : 1 < R₀)
    (_hd_in_pos : 0 < d_in) (hd_in_lt1 : d_in < 1) (hRin_gt1 : 1 < R_in)
    (hRaw_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ raw {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀})
    (hRaw_imm : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ → IsManifoldImmersionAt 2 4 raw u)
    (hRaw_inj : InjOn raw {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀})
    (hRaw_Ω : ∀ u : Euc2, r_in ≤ ‖u‖ → ‖u‖ ≤ 1 → raw u ∈ Ω_room)
    {b_in : FramedDiskBoundary M K_obs} (C_in : SmoothCap4D b_in)
    (hCin_Ω : range C_in.disc.core ⊆ Ω_room)
    (hCin_match : ∀ u : Euc2, d_in < ‖u‖ → ‖u‖ < R_in →
      C_in.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw (r_in • u))
    (hCin_disj_Aout : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D C_in.disc u ∉ raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1})
    (hCin_gen : P1BStep2GenericCap orient C_in) :
    ∃ (b_fin : FramedDiskBoundary M K_obs) (C_fin : SmoothCap4D b_fin) (R_fin : ℝ),
      1 < R_fin ∧ R_fin < R₀ ∧
      range C_fin.disc.framing ⊆ Ω_room ∧
      (∀ u : Euc2, ‖u‖ ≤ r_in →
        C_fin.disc.extMap (euc2ProdToEuc4 (u, 0)) = discCoreMap4D C_in.disc (r_in⁻¹ • u)) ∧
      (∀ u : Euc2, r_in ≤ ‖u‖ → ‖u‖ ≤ R_fin →
        C_fin.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u) ∧
      (∀ u : Euc2, r_in < ‖u‖ → ‖u‖ < R_fin →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C_fin.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_fin.disc.extMap)
            (euc2ProdToEuc4 (u, 0)))) ∧
      P1BStep2GenericCap orient C_fin := by
  classical
  have hrin_pos : 0 < r_in := by linarith
  let R_ov : ℝ := min ((r_in + 1) / 2) (r_in * (1 + R_in) / 2)
  have hRov_gt : r_in < R_ov := lt_min (by linarith) (by nlinarith)
  have hRov_lt1 : R_ov < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hRov_ltRin : R_ov < r_in * R_in := lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
  let R_r : ℝ := (1 + R₀) / 2
  have hRr_gt1 : 1 < R_r := by dsimp [R_r]; linarith
  have hRr_lt : R_r < R₀ := by dsimp [R_r]; linarith
  let d_ov : ℝ := max d₀ (r_in * d_in)
  have hdov_lt_rin : d_ov < r_in := max_lt hd₀_rin (by nlinarith)
  let g_full : Euc2 → M := fun u =>
    if ‖u‖ ≤ r_in then discCoreMap4D C_in.disc (r_in⁻¹ • u) else raw u
  have hg_inner : ∀ u : Euc2, ‖u‖ < R_ov → g_full u = discCoreMap4D C_in.disc (r_in⁻¹ • u) := by
    intro u hu
    dsimp [g_full]
    split_ifs with hle
    · rfl
    · push Not at hle
      have h1 : d_in < ‖r_in⁻¹ • u‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
        exact (lt_inv_mul_iff₀ hrin_pos).mpr (by nlinarith)
      have h2 : ‖r_in⁻¹ • u‖ < R_in := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
        exact (inv_mul_lt_iff₀ hrin_pos).mpr (hu.trans hRov_ltRin)
      have h3 := hCin_match (r_in⁻¹ • u) h1 h2
      rw [smul_smul, mul_inv_cancel₀ hrin_pos.ne', one_smul] at h3
      exact h3.symm
  have hg_outer : ∀ u : Euc2, d_ov < ‖u‖ → ‖u‖ < R₀ → g_full u = raw u := by
    intro u hu1 hu2
    dsimp [g_full]
    split_ifs with hle
    · have h1 : d_in < ‖r_in⁻¹ • u‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
        exact (lt_inv_mul_iff₀ hrin_pos).mpr (lt_of_le_of_lt (le_max_right _ _) hu1)
      have h2 : ‖r_in⁻¹ • u‖ < R_in := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
        exact ((inv_mul_le_iff₀ hrin_pos).mpr (by linarith)).trans_lt hRin_gt1
      have h3 := hCin_match (r_in⁻¹ • u) h1 h2
      rw [smul_smul, mul_inv_cancel₀ hrin_pos.ne', one_smul] at h3
      exact h3
    · rfl
  have hCin_core_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C_in.disc) :=
    C_in.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hg_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g_full (Metric.ball (0 : Euc2) R₀) := by
    intro u hu
    have huR : ‖u‖ < R₀ := mem_ball_zero_iff.mp hu
    by_cases hle : ‖u‖ ≤ r_in
    · have hev : g_full =ᶠ[𝓝 u] (fun w => discCoreMap4D C_in.disc (r_in⁻¹ • w)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hle.trans_lt hRov_gt)))
          fun w hw => hg_inner w (mem_ball_zero_iff.mp hw)
      exact ((hCin_core_cd.comp (r_in⁻¹ • ContinuousLinearMap.id ℝ Euc2).contDiff.contMDiff).contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt
    · push Not at hle
      have hU : IsOpen {w : Euc2 | d_ov < ‖w‖ ∧ ‖w‖ < R₀} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hev : g_full =ᶠ[𝓝 u] raw :=
        Filter.eventually_of_mem (hU.mem_nhds ⟨hdov_lt_rin.trans hle, huR⟩) fun w hw => hg_outer w hw.1 hw.2
      have hraw_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ raw u :=
        hRaw_cd.contMDiffAt (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hd₀_rin.trans hle, huR⟩)
      exact (hraw_at.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hg_dp_inner : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g_full u = g_full v → ‖u‖ < r_in ∧ ‖v‖ < r_in := by
    intro u hu v hv hne hEq
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    by_contra hnot
    have hor : r_in ≤ ‖u‖ ∨ r_in ≤ ‖v‖ := by
      by_contra hlt; push Not at hlt; exact hnot hlt
    have haux : ∀ a b : Euc2, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → a ≠ b → g_full a = g_full b → r_in ≤ ‖b‖ → False := by
      intro a b ha1 hb1 hab hE hb_ge
      have hgb : g_full b = raw b := hg_outer b (hdov_lt_rin.trans_le hb_ge) (hb1.trans_lt hR₀_gt1)
      by_cases ha_ge : r_in ≤ ‖a‖
      · have hga : g_full a = raw a := hg_outer a (hdov_lt_rin.trans_le ha_ge) (ha1.trans_lt hR₀_gt1)
        exact hab (hRaw_inj ⟨hd₀_rin.trans_le ha_ge, ha1.trans_lt hR₀_gt1⟩
          ⟨hd₀_rin.trans_le hb_ge, hb1.trans_lt hR₀_gt1⟩ (hga.symm.trans (hE.trans hgb)))
      · push Not at ha_ge
        have hga : g_full a = discCoreMap4D C_in.disc (r_in⁻¹ • a) := hg_inner a (ha_ge.trans hRov_gt)
        have hra : ‖r_in⁻¹ • a‖ < 1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
          exact (inv_mul_lt_iff₀ hrin_pos).mpr (by linarith)
        exact hCin_disj_Aout (r_in⁻¹ • a) hra ⟨b, ⟨hb_ge, hb1⟩, hgb.symm.trans (hE.symm.trans hga)⟩
    rcases hor with hu_ge | hv_ge
    · exact haux v u hv1 hu1 hne.symm hEq.symm hu_ge
    · exact haux u v hu1 hv1 hne hEq hv_ge
  have hg_sub_Ω : g_full '' ClosedD2 ⊆ Ω_room := by
    rintro _ ⟨u, hu, rfl⟩
    by_cases hle : ‖u‖ ≤ r_in
    · rw [hg_inner u (hle.trans_lt hRov_gt)]
      have hru : r_in⁻¹ • u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
        exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
      rw [discCoreMap4D_eq_core C_in.disc ⟨r_in⁻¹ • u, hru⟩]
      exact hCin_Ω ⟨_, rfl⟩
    · push Not at hle
      rw [hg_outer u (hdov_lt_rin.trans hle) ((mem_closedBall_zero_iff.mp hu).trans_lt hR₀_gt1)]
      exact hRaw_Ω u hle.le (mem_closedBall_zero_iff.mp hu)
  have hg_imm : ∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g_full u := by
    intro u hu
    by_cases hle : ‖u‖ ≤ r_in
    · have hev : g_full =ᶠ[𝓝 u] (fun w => discCoreMap4D C_in.disc (r_in⁻¹ • w)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hle.trans_lt hRov_gt)))
          fun w hw => hg_inner w (mem_ball_zero_iff.mp hw)
      have he' : chartAt Euc4 (g_full u) ∘ g_full =ᶠ[𝓝 u]
          chartAt Euc4 (discCoreMap4D C_in.disc (r_in⁻¹ • u)) ∘
            (fun w => discCoreMap4D C_in.disc (r_in⁻¹ • w)) := by
        rw [hev.eq_of_nhds]; exact hev.fun_comp _
      have hru : r_in⁻¹ • u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
        exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
      have hbij := C_in.bij_fderiv (⟨r_in⁻¹ • u, hru⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hdE : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D C_in.disc (r_in⁻¹ • u)) ∘
          C_in.disc.extMap) (euc2ProdToEuc4 (r_in⁻¹ • u, 0)) :=
        (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
            (mem_chart_source Euc4 _))).comp _ C_in.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      let incl : Euc2 →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLM.comp ((r_in⁻¹ • ContinuousLinearMap.id ℝ Euc2).prod 0)
      have hincl_inj : Injective incl := fun a b hab => by
        have h1 : r_in⁻¹ • a = r_in⁻¹ • b := by
          simpa [incl, euc2ProdToEuc4CLM] using congrArg (fun z => (euc4ToEuc2Prod z).1) hab
        exact smul_right_injective Euc2 (inv_ne_zero hrin_pos.ne') h1
      have hch : fderiv ℝ (chartAt Euc4 (discCoreMap4D C_in.disc (r_in⁻¹ • u)) ∘
          fun w => discCoreMap4D C_in.disc (r_in⁻¹ • w)) u =
          (fderiv ℝ (chartAt Euc4 (discCoreMap4D C_in.disc (r_in⁻¹ • u)) ∘ C_in.disc.extMap)
            (euc2ProdToEuc4 (r_in⁻¹ • u, 0))).comp incl :=
        (hdE.hasFDerivAt.comp u incl.hasFDerivAt).fderiv
      unfold IsManifoldImmersionAt; rw [he'.fderiv_eq, hch]
      exact hbij.1.comp hincl_inj
    · push Not at hle
      have huR : ‖u‖ < R₀ := (mem_closedBall_zero_iff.mp hu).trans_lt hR₀_gt1
      have hev : g_full =ᶠ[𝓝 u] raw := Filter.eventually_of_mem
        (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hdov_lt_rin.trans hle, huR⟩)
        fun w hw => hg_outer w hw.1 hw.2
      have he' : chartAt Euc4 (g_full u) ∘ g_full =ᶠ[𝓝 u] chartAt Euc4 (raw u) ∘ raw := by
        rw [hev.eq_of_nhds]; exact hev.fun_comp _
      unfold IsManifoldImmersionAt; rw [he'.fderiv_eq]
      exact hRaw_imm u (hd₀_rin.trans hle) huR
  have hg_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g_full g_full u v := by
    intro u hu v hv hne hEq
    obtain ⟨hu_lt, hv_lt⟩ := hg_dp_inner u hu v hv hne hEq
    have hevu : g_full =ᶠ[𝓝 u] (fun w => discCoreMap4D C_in.disc (r_in⁻¹ • w)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hu_lt.trans hRov_gt)))
        fun w hw => hg_inner w (mem_ball_zero_iff.mp hw)
    have hevv : g_full =ᶠ[𝓝 v] (fun w => discCoreMap4D C_in.disc (r_in⁻¹ • w)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hv_lt.trans hRov_gt)))
        fun w hw => hg_inner w (mem_ball_zero_iff.mp hw)
    have hru : r_in⁻¹ • u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
      exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
    have hrv : r_in⁻¹ • v ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
      exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
    have hEq' : discCoreMap4D C_in.disc (r_in⁻¹ • u) = discCoreMap4D C_in.disc (r_in⁻¹ • v) := by
      rw [← hevu.eq_of_nhds, ← hevv.eq_of_nhds]; exact hEq
    have hbase := p1bStep2_transverse_smul (inv_ne_zero hrin_pos.ne') hCin_core_cd
      (hCin_gen.transverse _ hru _ hrv
        (fun h => hne (smul_right_injective Euc2 (inv_ne_zero hrin_pos.ne') h)) hEq') hEq'
    dsimp only [IsManifoldTransverseAt]
    have hgu : chartAt Euc4 (g_full u) ∘ g_full =ᶠ[𝓝 u]
        chartAt Euc4 (discCoreMap4D C_in.disc (r_in⁻¹ • u)) ∘
          (fun w => discCoreMap4D C_in.disc (r_in⁻¹ • w)) := by
      rw [hevu.eq_of_nhds]; exact hevu.fun_comp _
    have hgv : chartAt Euc4 (g_full u) ∘ g_full =ᶠ[𝓝 v]
        chartAt Euc4 (discCoreMap4D C_in.disc (r_in⁻¹ • u)) ∘
          (fun w => discCoreMap4D C_in.disc (r_in⁻¹ • w)) := by
      rw [hevu.eq_of_nhds]; exact hevv.fun_comp _
    rw [hgu.fderiv_eq, hgv.fderiv_eq]; exact hbase
  have hg_fin : {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧ g_full p.1 = g_full p.2}.Finite := by
    let φ : ClosedD2 × ClosedD2 → Euc2 × Euc2 := fun p => (r_in • p.1.1, r_in • p.2.1)
    refine (hCin_gen.dp_fin.image φ).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, hne, hEq⟩
    obtain ⟨hu_lt, hv_lt⟩ := hg_dp_inner u hu v hv hne hEq
    let uc : ClosedD2 := ⟨r_in⁻¹ • u, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))⟩
    let vc : ClosedD2 := ⟨r_in⁻¹ • v, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))⟩
    refine ⟨(uc, vc), ⟨fun h => hne (smul_right_injective Euc2 (inv_ne_zero hrin_pos.ne')
        (congrArg Subtype.val h)), ?_⟩,
      Prod.ext (show r_in • (r_in⁻¹ • u) = u by rw [smul_smul, mul_inv_cancel₀ hrin_pos.ne', one_smul])
        (show r_in • (r_in⁻¹ • v) = v by rw [smul_smul, mul_inv_cancel₀ hrin_pos.ne', one_smul])⟩
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]
    change discCoreMap4D C_in.disc (r_in⁻¹ • u) = discCoreMap4D C_in.disc (r_in⁻¹ • v)
    rw [← hg_inner u (hu_lt.trans hRov_gt), ← hg_inner v (hv_lt.trans hRov_gt)]; exact hEq
  obtain ⟨b_fin, C_fin, R_fin, hRfin_gt1, hRfin_lt, hCfin_Ω, hCfin_ext0, hCfin_bijR,
      hCfin_dpo, hCfin_tr, hCfin_dpf⟩ :=
    p1bStep2_smoothCap_of_rel_core_matching_collar hr hK_cl
      hΩ_o hΩ_ctrl Metric.isOpen_ball
      (fun u hu => mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt hR₀_gt1))
      hrin_pos hrin_lt1 hRr_gt1 hg_cd
      (fun u hu1 hu2 => hg_outer u (hdov_lt_rin.trans_le hu1) (hu2.trans_lt hRr_lt))
      (fun u hu1 hu2 => hRaw_imm u (hd₀_rin.trans hu1) (hu2.trans hRr_lt))
      (hRaw_inj.mono (show {u : Euc2 | r_in ≤ ‖u‖ ∧ ‖u‖ ≤ R_r} ⊆ {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀} from
        fun _ hu => ⟨hd₀_rin.trans_le hu.1, hu.2.trans_lt hRr_lt⟩))
      hg_sub_Ω (hΩ_obs.mono_left hg_sub_Ω) hg_imm hg_tr hg_fin
      (fun u hu v hv hne hEq => let ⟨a, b⟩ := hg_dp_inner u hu v hv hne hEq; ⟨a.trans hrin_lt1, b.trans hrin_lt1⟩)
  have hCfin_nt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C_fin.disc u = discCoreMap4D C_fin.disc v →
      discCoreMap4D C_fin.disc u = discCoreMap4D C_fin.disc w → u = v ∨ u = w ∨ v = w := by
    intro u hu v hv w hw h12 h13
    by_contra hnot; push Not at hnot
    have hg12 : g_full u = g_full v := by
      rw [← hCfin_ext0 u ((mem_closedBall_zero_iff.mp hu).trans hRfin_gt1.le),
          ← hCfin_ext0 v ((mem_closedBall_zero_iff.mp hv).trans hRfin_gt1.le)]; exact h12
    have hg13 : g_full u = g_full w := by
      rw [← hCfin_ext0 u ((mem_closedBall_zero_iff.mp hu).trans hRfin_gt1.le),
          ← hCfin_ext0 w ((mem_closedBall_zero_iff.mp hw).trans hRfin_gt1.le)]; exact h13
    obtain ⟨hu_lt, hv_lt⟩ := hg_dp_inner u hu v hv hnot.1 hg12
    obtain ⟨_, hw_lt⟩ := hg_dp_inner u hu w hw hnot.2.1 hg13
    have hru : r_in⁻¹ • u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
    have hrv : r_in⁻¹ • v ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
    have hrw : r_in⁻¹ • w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
    rw [hg_inner u (hu_lt.trans hRov_gt), hg_inner v (hv_lt.trans hRov_gt)] at hg12
    rw [hg_inner u (hu_lt.trans hRov_gt), hg_inner w (hw_lt.trans hRov_gt)] at hg13
    rcases hCin_gen.no_triple _ hru _ hrv _ hrw hg12 hg13 with he | he | he
    · exact hnot.1 (smul_right_injective Euc2 (inv_ne_zero hrin_pos.ne') he)
    · exact hnot.2.1 (smul_right_injective Euc2 (inv_ne_zero hrin_pos.ne') he)
    · exact hnot.2.2 (smul_right_injective Euc2 (inv_ne_zero hrin_pos.ne') he)
  exact ⟨b_fin, C_fin, R_fin, hRfin_gt1, hRfin_lt.trans hRr_lt, hCfin_Ω,
    fun u hu => (hCfin_ext0 u (hu.trans (hrin_lt1.le.trans hRfin_gt1.le))).trans (hg_inner u (hu.trans_lt hRov_gt)),
    fun u hu1 hu2 => (hCfin_ext0 u hu2).trans (hg_outer u (hdov_lt_rin.trans_le hu1) (hu2.trans_lt (hRfin_lt.trans hRr_lt))),
    fun u _ hu2 => hCfin_bijR u hu2.le,
    ⟨hCfin_dpo, hCfin_tr, hCfin_nt, hCfin_dpf⟩⟩

end S2P1Helpers

/-! ## Section 3 — Adaptive-Collar Single Stage-1 Branch Clearing (`S_clean` + `A_out` Preservation) -/

section S2P1Stage1BranchClear

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

omit [SecondCountableTopology M] in
lemma p1bStep3_p181s3_s2p1_collar_match_of_germ
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C₁ C₂ : SmoothCap4D b)
    (hGerm : (C₂.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8))
    {raw_in : Euc2 → M} {d₁ R₁ : ℝ} (hd₁_lt1 : d₁ < 1) (hR₁_gt1 : 1 < R₁)
    (hCol₁ : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ → C₁.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw_in u) :
    ∃ d₂ R₂ : ℝ, d₁ < d₂ ∧ d₂ < 1 ∧ 1 < R₂ ∧ R₂ < R₁ ∧
      ∀ u : Euc2, d₂ < ‖u‖ → ‖u‖ < R₂ → C₂.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw_in u := by
  obtain ⟨U_c, hUc_o, hAtt_Uc, hEq_Uc⟩ := mem_nhdsSet_iff_exists.mp hGerm
  have hS1_cpt : IsCompact (Metric.sphere (0 : Euc2) 1) := isCompact_sphere 0 1
  let φ : Euc2 → complexTwoSpace := fun u => (complexToEuc2CLE_A8.symm u, 0)
  have hφ_cont : Continuous φ := complexToEuc2CLE_A8.symm.continuous.prodMk continuous_const
  have hS1_sub : Metric.sphere (0 : Euc2) 1 ⊆ φ ⁻¹' U_c := fun u hu => hAtt_Uc
    (attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp hu, rfl⟩)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hS1_cpt.exists_thickening_subset_open (hUc_o.preimage hφ_cont) hS1_sub
  let η : ℝ := min (min (min ((1 - d₁) / 2) (1 / 2)) ((R₁ - 1) / 2)) (δ / 2)
  have hη_pos : 0 < η := lt_min (lt_min (lt_min (by linarith) (by norm_num)) (by linarith)) (by linarith)
  have hη_half : η ≤ 1 / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη_d : 1 - η > d₁ := by
    have h1 : η ≤ (1 - d₁) / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hη_R : 1 + η < R₁ := by
    have h1 : η ≤ (R₁ - 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hη_δ : η < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨1 - η, 1 + η, hη_d, by linarith, by linarith, hη_R, fun u hu1 hu2 => ?_⟩
  have hu_pos : 0 < ‖u‖ := by linarith
  let u1 : Euc2 := ‖u‖⁻¹ • u
  have hu1_sph : u1 ∈ Metric.sphere (0 : Euc2) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hu_pos.le,
      inv_mul_cancel₀ hu_pos.ne']
  have hdist : dist u u1 < δ := by
    rw [dist_eq_norm]
    have hsub : u - u1 = (1 - ‖u‖⁻¹) • u := by dsimp [u1]; rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have hmul : |1 - ‖u‖⁻¹| * ‖u‖ = |‖u‖ - 1| := by
      rw [← abs_of_pos hu_pos, ← abs_mul, abs_of_pos hu_pos]
      congr 1; field_simp [hu_pos.ne']
    rw [hmul, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hu_U : φ u ∈ U_c := hδ_sub (Metric.mem_thickening_iff.mpr ⟨u1, hu1_sph, hdist⟩)
  have hEq := hEq_Uc hu_U
  have h4 : complexTwoToEuc4CLE_A8 (φ u) = euc2ProdToEuc4 (u, 0) := by
    simp [φ, complexTwoToEuc4CLE_A8_apply]
  change C₂.disc.extMap (complexTwoToEuc4CLE_A8 (φ u)) = C₁.disc.extMap (complexTwoToEuc4CLE_A8 (φ u)) at hEq
  rw [h4] at hEq
  exact hEq.trans (hCol₁ u (by linarith) (by linarith))

set_option maxHeartbeats 4000000 in
/-- **Single Stage-1 Branch Clearing Preserving `A_out` & Adaptive Two-Sided Collar
(`p1bStep3_p181s3_s2p1_clear_one_stage1_branch`)**:
Clears `T6.Φ '' (dec.h₁ i₁).support` off an inner cap `C : SmoothCap4D b` (which need NOT satisfy
`P1BStep2GenericCap`!) matching `raw (r_in • ·)` on `{d_cur < ‖u‖ < R_cur}` (`0 < d_cur < 1 < R_cur`)
and avoiding `A_out := raw '' {r_in ≤ ‖w‖ ≤ 1}` on `{‖u‖ < 1}` plus closed `K_keep_all`, using
`S : P1BStep3Stage2DualSphere T6 dec i₁` inside a precompact open room `Ω_step ⊆ Ω_big` (`HasControlDiameter`)!
Uses the adaptive split `r_far / r_in < R_cur` so `R_cur` can be ANY number `> 1`! -/
theorem p1bStep3_p181s3_s2p1_clear_one_stage1_branch
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet)
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {δ_ctrl : ControlRadius} {Ω_big : Set M}
    (hΩbig_o : IsOpen Ω_big) (hΩbig_ctrl : HasControlDiameter r δ_ctrl Ω_big)
    (hΩbig_obs : Disjoint Ω_big OG.obstacleWExt)
    (hT6_h1_Ωbig : T6.Φ '' (dec.h₁ i₁).support ⊆ Ω_big)
    (hS_Ωbig : S.closedCarrier ⊆ Ω_big)
    {raw : Euc2 → M} {d₀ R₀ r_in d_cur R_cur : ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_rin : d₀ < r_in) (hrin_lt1 : r_in < 1) (hR₀_gt1 : 1 < R₀)
    (hdcur_pos : 0 < d_cur) (hdcur_lt1 : d_cur < 1) (hRcur_gt1 : 1 < R_cur)
    (hRcur_le : r_in * R_cur ≤ R₀) (hdcur_ge : d₀ ≤ r_in * d_cur)
    (hRaw_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ raw {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀})
    (hRaw_imm : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ → IsManifoldImmersionAt 2 4 raw u)
    (hRaw_inj : InjOn raw {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀})
    (hRaw_disj_h1 : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < 1 → raw u ∉ T6.Φ '' (dec.h₁ i₁).support)
    (hAout_disj_act : Disjoint (raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1})
      (T6.Φ '' p1bStep2_towerActiveAboveRoot (dec.h₁ i₁)))
    (hAout_disj_r2 : Disjoint (raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1})
      (T6.Φ '' (dec.r₂ i₁).surface.image))
    (hAout_disj_S : Disjoint (raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1}) S.closedCarrier)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hC_Ωbig : range C.disc.core ⊆ Ω_big)
    (hC_match : ∀ u : Euc2, d_cur < ‖u‖ → ‖u‖ < R_cur →
      C.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw (r_in • u))
    (hC_disj_Aout : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D C.disc u ∉ raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1})
    {K_keep_all : Set M} (hKall_cl : IsClosed K_keep_all)
    (hC_disj_Kall : Disjoint (range C.disc.core) K_keep_all)
    (hKall_disj_act : Disjoint K_keep_all (T6.Φ '' p1bStep2_towerActiveAboveRoot (dec.h₁ i₁)))
    (hKall_disj_reg : Disjoint K_keep_all
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)))
    (hS_disj_Kall_offBase : Disjoint S.closedCarrier (K_keep_all \ T6.baseCarrier)) :
    ∃ (b_out : FramedDiskBoundary M OG.obstacleWExt) (C_out : SmoothCap4D b_out) (d_next R_next : ℝ),
      d_cur < d_next ∧ d_next < 1 ∧ 1 < R_next ∧ R_next < R_cur ∧
      range C_out.disc.core ⊆ Ω_big ∧
      (∀ u : Euc2, d_next < ‖u‖ → ‖u‖ < R_next →
        C_out.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw (r_in • u)) ∧
      (∀ u : Euc2, ‖u‖ < 1 →
        discCoreMap4D C_out.disc u ∉ raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1}) ∧
      Disjoint (range C_out.disc.core) (T6.Φ '' (dec.h₁ i₁).support) ∧
      Disjoint (range C_out.disc.core) K_keep_all := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hrin_pos : 0 < r_in := by linarith
  let raw_in : Euc2 → M := fun u => raw (r_in • u)
  let A_out : Set M := raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  -- Compactness of `A_out`, `T6.Φ '' (dec.h₁ i₁).support`, `range C.disc.core`, and `S.closedCarrier`.
  have hAout_cpt : IsCompact A_out :=
    ((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hw => mem_closedBall_zero_iff.mpr hw.2)).image_of_continuousOn
      (hRaw_cd.continuousOn.mono (by exact fun _ hw => ⟨hd₀_rin.trans_le hw.1, hw.2.trans_lt hR₀_gt1⟩))
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hh1_adm : (dec.h₁ i₁).Admissible := ha₁.sub i₁
  have hh1_tow : (dec.h₁ i₁).support ⊆ T6.tower.support := fun x hx => by
    rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ hx
  have hh1_sub_W : (dec.h₁ i₁).support ⊆ T6.W :=
    hh1_tow.trans (subset_union_left.trans T6.base_sub)
  have hr2_sub_W : (dec.r₂ i₁).surface.image ⊆ T6.W :=
    (subset_union_left.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset).trans hh1_sub_W
  have hh1_cpt : IsCompact (T6.Φ '' (dec.h₁ i₁).support) :=
    (dec.h₁ i₁).compact_support.image_of_continuousOn (T6.smooth.continuousOn.mono hh1_sub_W)
  have hr2_cpt : IsCompact (T6.Φ '' (dec.r₂ i₁).surface.image) :=
    (dec.r₂ i₁).surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr2_sub_W)
  have hCcore_cpt : IsCompact (range C.disc.core) := isCompact_range C.disc.core.continuous
  have hS_cpt : IsCompact S.closedCarrier := S.isCompact_closedCarrier
  -- Precompact open room `Ω_step ⊆ Ω_big` containing `range C.disc.core ∪ T6.Φ '' (dec.h₁ i₁).support ∪ S.closedCarrier`.
  let K_work : Set M := range C.disc.core ∪ T6.Φ '' (dec.h₁ i₁).support ∪ S.closedCarrier
  have hKwork_cpt : IsCompact K_work := (hCcore_cpt.union hh1_cpt).union hS_cpt
  have hKwork_sub : K_work ⊆ Ω_big := union_subset (union_subset hC_Ωbig hT6_h1_Ωbig) hS_Ωbig
  obtain ⟨Ω_step, hΩst_o, hKwork_Ωst, hΩst_cl_cpt, hΩst_cl_sub⟩ :
      ∃ Ω_step : Set M, IsOpen Ω_step ∧ K_work ⊆ Ω_step ∧ IsCompact (closure Ω_step) ∧ closure Ω_step ⊆ Ω_big := by
    have hpt : ∀ x ∈ K_work, ∃ Kx : Set M, IsCompact Kx ∧ x ∈ interior Kx ∧ Kx ⊆ Ω_big := fun x hx =>
      exists_compact_subset hΩbig_o (hKwork_sub hx)
    choose Kx hKx_cpt hKx_int hKx_sub using hpt
    obtain ⟨F, hF_cov⟩ := hKwork_cpt.elim_finite_subcover
      (fun x : K_work => interior (Kx x.1 x.2)) (fun _ => isOpen_interior)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hKx_int x hx⟩)
    let K_all : Set M := ⋃ x ∈ F, Kx x.1 x.2
    have hKall_cpt : IsCompact K_all := F.isCompact_biUnion fun x _ => hKx_cpt x.1 x.2
    have hKall_sub : K_all ⊆ Ω_big := iUnion₂_subset fun x _ => hKx_sub x.1 x.2
    refine ⟨interior K_all, isOpen_interior, fun y hy => ?_,
      hKall_cpt.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hKall_cpt.isClosed),
      (closure_minimal interior_subset hKall_cpt.isClosed).trans hKall_sub⟩
    obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hF_cov hy)
    exact interior_mono (subset_biUnion_of_mem hxF) hyx
  have hΩst_sub_big : Ω_step ⊆ Ω_big := subset_closure.trans hΩst_cl_sub
  -- Adaptive split of `A_out`: `r_in < r_far < 1`, `R_out := r_far / r_in < R_cur`,
  -- `A_out = raw '' {r_in ≤ ‖w‖ ≤ r_far} ∪ A_out_far`.
  let r_far : ℝ := min ((r_in + 1) / 2) (r_in * (1 + R_cur) / 2)
  have hrfar_gt : r_in < r_far := lt_min (by linarith) (by nlinarith)
  have hrfar_lt1 : r_far < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let R_out : ℝ := r_far / r_in
  have hRout_gt1 : 1 < R_out := (one_lt_div hrin_pos).mpr hrfar_gt
  have hRout_lt : R_out < R_cur := (div_lt_iff₀ hrin_pos).mpr (lt_of_le_of_lt (min_le_right _ _) (by nlinarith))
  let A_out_far : Set M := raw '' {w : Euc2 | r_far ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  have hAfar_sub_Aout : A_out_far ⊆ A_out := image_mono (by exact fun _ hw => ⟨hrfar_gt.le.trans hw.1, hw.2⟩)
  have hAfar_cpt : IsCompact A_out_far :=
    ((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hw => mem_closedBall_zero_iff.mpr hw.2)).image_of_continuousOn
      (hRaw_cd.continuousOn.mono fun _ hw => ⟨(hd₀_rin.trans hrfar_gt).trans_le hw.1, hw.2.trans_lt hR₀_gt1⟩)
  have hC_disj_Afar : Disjoint (range C.disc.core) A_out_far := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨w, ⟨hw1, hw2⟩, hwEq⟩
    by_cases hu_lt : ‖u.1‖ < 1
    · rw [← discCoreMap4D_eq_core] at hwEq
      exact hC_disj_Aout u.1 hu_lt ⟨w, ⟨hrfar_gt.le.trans hw1, hw2⟩, hwEq⟩
    · have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu_lt)
      have hCu : C.disc.core u = raw (r_in • u.1) := by
        rw [← discCoreMap4D_eq_core]; exact hC_match u.1 (by rw [hu1]; exact hdcur_lt1) (by rw [hu1]; exact hRcur_gt1)
      have hru_norm : ‖r_in • u.1‖ = r_in := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le, hu1, mul_one]
      have hEq_pt := hRaw_inj
        ⟨by rw [hru_norm]; exact hd₀_rin, by rw [hru_norm]; exact hrin_lt1.trans hR₀_gt1⟩
        ⟨(hd₀_rin.trans hrfar_gt).trans_le hw1, hw2.trans_lt hR₀_gt1⟩ (hCu.symm.trans hwEq.symm)
      have := congrArg norm hEq_pt
      rw [hru_norm] at this; linarith
  have hRawIn_imm : ∀ u : Euc2, d_cur < ‖u‖ → ‖u‖ < R_cur → IsManifoldImmersionAt 2 4 raw_in u := by
    intro u hu1 hu2
    have hru1 : d₀ < ‖r_in • u‖ := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith
    have hru2 : ‖r_in • u‖ < R₀ := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith
    have hL : HasFDerivAt (fun w : Euc2 => r_in • w) (r_in • ContinuousLinearMap.id ℝ Euc2) u :=
      (r_in • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt
    have hraw_d : DifferentiableAt ℝ (chartAt Euc4 (raw (r_in • u)) ∘ raw) (r_in • u) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _
          (hRaw_cd.contMDiffAt (((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hru1, hru2⟩)))).differentiableAt (by simp)
    unfold IsManifoldImmersionAt
    change Injective (fderiv ℝ ((chartAt Euc4 (raw (r_in • u)) ∘ raw) ∘ fun w : Euc2 => r_in • w) u)
    rw [(hraw_d.hasFDerivAt.comp u hL).fderiv]
    exact (hRaw_imm (r_in • u) hru1 hru2).comp fun a b hab => smul_right_injective Euc2 hrin_pos.ne' hab
  have hRawIn_inj : InjOn raw_in {u : Euc2 | d_cur < ‖u‖ ∧ ‖u‖ < R_cur} := fun u hu v hv hEq => by
    have h1 := hRaw_inj
      ⟨by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith [hu.1],
       by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith [hu.2]⟩
      ⟨by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith [hv.1],
       by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith [hv.2]⟩ hEq
    exact smul_right_injective Euc2 hrin_pos.ne' h1
  have hColIn_disj_h1 : ∀ u : Euc2, d_cur < ‖u‖ → ‖u‖ ≤ 1 →
      raw_in u ∉ T6.Φ '' (dec.h₁ i₁).support := fun u hu1 hu2 =>
    hRaw_disj_h1 (r_in • u)
      (by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith)
      (by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith)
  have hAnear_eq : raw_in '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R_out} =
      raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ r_far} := by
    ext y; constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨r_in • w, ⟨?_, ?_⟩, rfl⟩
      · rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith
      · rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; exact (le_div_iff₀' hrin_pos).mp hw2
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨r_in⁻¹ • w, ⟨?_, ?_⟩, by dsimp [raw_in]; rw [smul_smul, mul_inv_cancel₀ hrin_pos.ne', one_smul]⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (le_inv_mul_iff₀ hrin_pos).mpr (by linarith)
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le, ← div_eq_inv_mul]
        exact (div_le_div_iff_of_pos_right hrin_pos).mpr hw2
  -- Step 1: General position with `(dec.h₁ i₁)` inside `Ω_step \ (K_keep_all ∪ A_out_far)`, protecting `A_out`!
  let K_gp : Set M := K_keep_all ∪ A_out_far
  have hKgp_cl : IsClosed K_gp := hKall_cl.union hAfar_cpt.isClosed
  have hC_disj_Kgp : Disjoint (range C.disc.core) K_gp := Disjoint.union_right hC_disj_Kall hC_disj_Afar
  obtain ⟨b_gp, C_gp, d_gp, R_gp, hdgp_gt, hdgp_lt1, hRgp_gt1, hRgp_lt, hCgp_Ω, hCgp_Kgp,
      hCgp_match, _, hCgp_Anear, hGen_gp, hGood_gp⟩ :=
    p1bStep2_cap_genPos_with_tower P.orient P.continuous_r OG.isClosed_obstacleWExt
      T6.openW T6.smooth T6.injective T6.regular (dec.h₁ i₁) hh1_sub_W C
      hdcur_pos hdcur_lt1 hRcur_gt1 hRout_gt1.le hRout_lt hC_match hRawIn_imm hRawIn_inj
      hColIn_disj_h1
      (fun u hu hm => by
        rw [hAnear_eq] at hm; rcases hm with ⟨w, ⟨hw1, hw2⟩, hwEq⟩
        exact hC_disj_Aout u hu ⟨w, ⟨hw1, hw2.trans hrfar_lt1.le⟩, hwEq⟩)
      hKgp_cl hC_disj_Kgp
      (hΩst_o.sdiff hKgp_cl) ((hΩbig_ctrl.mono hΩst_sub_big).mono sdiff_subset)
      (fun y hy => ⟨hKwork_Ωst (Or.inl (Or.inl hy)), fun hk => disjoint_left.mp hC_disj_Kgp hy hk⟩)
      (disjoint_union_right.mpr ⟨(hΩbig_obs.mono_left hΩst_sub_big).mono_left sdiff_subset, disjoint_sdiff_self_left⟩)
  -- Step 2: Thin `C_gp` so `range b_th.map` avoids `T6.Φ '' (dec.h₁ i₁).support ∪ S.closedCarrier`.
  let O_bdy_tgt : Set M := (T6.Φ '' (dec.h₁ i₁).support ∪ S.closedCarrier)ᶜ
  have hObdy_tgt_o : IsOpen O_bdy_tgt := (hh1_cpt.union hS_cpt).isClosed.isOpen_compl
  have hObdy_core : ∀ z : BoundaryS1, C_gp.disc.core (boundaryS1ToD2 z) ∈ O_bdy_tgt := fun z => by
    have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hEqz : C_gp.disc.core (boundaryS1ToD2 z) = raw (r_in • z.1) := by
      rw [← discCoreMap4D_eq_core]; exact hCgp_match z.1 (by rw [hz1]; exact hdgp_lt1) (by rw [hz1]; exact hRgp_gt1)
    rw [hEqz]
    have hnorm : ‖r_in • z.1‖ = r_in := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le, hz1, mul_one]
    rintro (hh1 | hS)
    · exact hRaw_disj_h1 (r_in • z.1) (by rw [hnorm]; exact hd₀_rin) (by rw [hnorm]; exact hrin_lt1) hh1
    · exact disjoint_left.mp hAout_disj_S ⟨r_in • z.1, ⟨by rw [hnorm], by rw [hnorm]; exact hrin_lt1.le⟩, rfl⟩ hS
  obtain ⟨ρ_th, b_th, C_th, hρth_pos, hρth_le1, hCth_eq, hCth_ext0, _, hCth_sub,
      hbth_Obdy, hCth_dpo, hCth_tr, hCth_nt, _⟩ :=
    p1bStep2_thin_smoothCap P.orient C_gp hObdy_tgt_o hObdy_core
      hGen_gp.dp_open hGen_gp.transverse hGen_gp.no_triple
  have hCth_core (u : ClosedD2) : C_th.disc.core u = C_gp.disc.core u := by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hCth_ext0 u.1
  have hGen_th : P1BStep2GenericCap P.orient C_th :=
    ⟨hCth_dpo, hCth_tr, hCth_nt, hGen_gp.dp_fin.subset fun p ⟨hne, hEq⟩ =>
      ⟨hne, by rwa [← hCth_core p.1, ← hCth_core p.2]⟩⟩
  have hGood_th : P1BStep2GoodTowerHits P.orient C_th (dec.h₁ i₁) T6.Φ :=
    p1bStep2_goodTowerHits_of_eqCore P.orient C_gp C_th hCth_ext0 (dec.h₁ i₁) T6.Φ hGood_gp
  -- Verify `C_th`'s open framing avoids ALL of `A_out`!
  have hCth_open_disj_Aout : Disjoint (C_th.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) A_out := by
    rw [disjoint_left]; rintro y ⟨p, hp, rfl⟩ ⟨w, ⟨hw1, hw2⟩, hyw⟩
    by_cases hwf : r_far ≤ ‖w‖
    · exact disjoint_left.mp hCgp_Kgp (hCth_sub ⟨p, rfl⟩) (Or.inr ⟨w, ⟨hwf, hw2⟩, hyw⟩)
    · push Not at hwf
      have hm_near : C_th.disc.framing p ∈ raw_in '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R_out} := by
        rw [hAnear_eq]; exact ⟨w, ⟨hw1, hwf.le⟩, hyw⟩
      have hm_b2 : C_th.disc.framing p ∈ range b_gp.map := hCgp_Anear ⟨hCth_sub ⟨p, rfl⟩, hm_near⟩
      let ps : StandardHandle := (p.1, ⟨ρ_th • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρth_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
      have heq_ps : C_gp.disc.framing ps = C_th.disc.framing p := by
        rw [← C_th.disc.extMap_eq, hCth_eq, ← C_gp.disc.extMap_eq]; congr 1
      exact disjoint_left.mp C_gp.open_disj_bdy ⟨ps, hp, heq_ps⟩ hm_b2
  have hbth_disj_h1 : Disjoint (range b_th.map) (T6.Φ '' (dec.h₁ i₁).support) :=
    disjoint_left.mpr fun _ hx hh1 => hbth_Obdy hx (Or.inl hh1)
  have hbth_disj_S : Disjoint (range b_th.map) S.closedCarrier :=
    disjoint_left.mpr fun _ hx hS => hbth_Obdy hx (Or.inr hS)
  -- Step 3: Compact `K_keep_loc := K_keep_all ∩ closure Ω_step` and open neighborhood `O_bdy` of `range b_th.map`.
  let K_keep_loc : Set M := K_keep_all ∩ closure Ω_step
  have hKkl_cpt : IsCompact K_keep_loc := hΩst_cl_cpt.of_isClosed_subset (hKall_cl.inter isClosed_closure) inter_subset_right
  have hbth_cpt : IsCompact (range b_th.map) := isCompact_range b_th.isEmbedding.continuous
  obtain ⟨O_bdy, hObdy_o, hObdy_b, hObdy_cl_disj⟩ :
      ∃ O_bdy : Set M, IsOpen O_bdy ∧ range b_th.map ⊆ O_bdy ∧ Disjoint (closure O_bdy) (T6.Φ '' (dec.h₁ i₁).support) := by
    have hpt : ∀ x ∈ range b_th.map, ∃ Kx : Set M, IsCompact Kx ∧ x ∈ interior Kx ∧ Kx ⊆ (T6.Φ '' (dec.h₁ i₁).support)ᶜ :=
      fun x hx => exists_compact_subset hh1_cpt.isClosed.isOpen_compl (disjoint_left.mp hbth_disj_h1 hx)
    choose Kx hKx_cpt hKx_int hKx_sub using hpt
    obtain ⟨F, hF_cov⟩ := hbth_cpt.elim_finite_subcover
      (fun x : range b_th.map => interior (Kx x.1 x.2)) (fun _ => isOpen_interior)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hKx_int x hx⟩)
    let K_all : Set M := ⋃ x ∈ F, Kx x.1 x.2
    have hKall_cpt : IsCompact K_all := F.isCompact_biUnion fun x _ => hKx_cpt x.1 x.2
    refine ⟨interior K_all, isOpen_interior, fun y hy => ?_,
      (disjoint_left.mpr fun _ hK hh1 => iUnion₂_subset (fun (x : range b_th.map) _ => hKx_sub x.1 x.2) hK hh1).mono_left
        (closure_minimal interior_subset hKall_cpt.isClosed)⟩
    obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hF_cov hy)
    exact interior_mono (subset_biUnion_of_mem hxF) hyx
  -- Step 4: Push all Stages 3..6 hits of `C_th` down to `(dec.r₂ i₁).surface`, fixing `K_keep_loc ∪ A_out ∪ O_bdy ∪ obs`!
  have hAct_sub_h1 : p1bStep2_towerActiveAboveRoot (dec.h₁ i₁) ⊆ (dec.h₁ i₁).support :=
    ((p1bStep2_towerActiveAboveRoot_sub_aboveRoot hh1_adm).trans
      (p1bStep2_towerAboveRoot_sub_interior hh1_adm)).trans (dec.h₁ i₁).nostrict
  let Z_pd : Set M := O_bdy ∪ OG.obstacleWExt ∪ K_keep_loc ∪ A_out
  have hclZpd_disj_act : Disjoint (closure Z_pd) (T6.Φ '' p1bStep2_towerActiveAboveRoot (dec.h₁ i₁)) := by
    rw [closure_union, closure_union, closure_union, OG.isClosed_obstacleWExt.closure_eq,
      hKkl_cpt.isClosed.closure_eq, hAout_cpt.isClosed.closure_eq]
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
      (hObdy_cl_disj.mono_right (image_mono hAct_sub_h1))
      ((hΩbig_obs.mono_left hT6_h1_Ωbig).symm.mono_right (image_mono hAct_sub_h1)))
      (hKall_disj_act.mono_left inter_subset_left)) hAout_disj_act
  obtain ⟨Φ_pd, C_mid, _, _, _, _, hΦpd_out, hΦpd_Z, _, hCmid_fr, hCmid_fr_sub, hCmid_core, _,
      hGen_mid, _, hGerm_mid, hCmid_above, hGood_mid, _, _, _⟩ :=
    p1bStep2_pushDown_tower_to_root P.orient T6.openW T6.smooth T6.injective T6.regular
      (dec.h₁ i₁) (dec.r₂ i₁) (dec.h₂ i₁) (dec.eq₂ i₁) hh1_adm hh1_sub_W C_th
      hΩst_o ((subset_union_right.trans subset_union_left).trans hKwork_Ωst)
      hObdy_o hObdy_b
      ((subset_union_left.trans subset_union_left).trans subset_union_left)
      ((subset_union_right.trans subset_union_left).trans subset_union_left)
      hclZpd_disj_act finite_empty (empty_disjoint _) hGen_th hGood_th
  -- Verify `C_mid.disc.framing '' OpenD2 ⊆ Ω_step \ A_out` and `C_mid` avoids `K_keep_loc ∪ T6.Φ '' ⋃ i₂, h₂`.
  have hCmid_open_U : C_mid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_step \ A_out := by
    rintro y ⟨p, hp, rfl⟩
    have hfr_in : C_mid.disc.framing p ∈ Ω_step := by
      have hm := hCmid_fr_sub ⟨p, rfl⟩
      rcases hm with hth | hst
      · exact (hCgp_Ω (hCth_sub hth)).1
      · exact hst
    refine ⟨hfr_in, fun hA => ?_⟩
    have hfp : C_mid.disc.framing p ∈ Φ_pd '' range C_th.disc.framing := hCmid_fr ▸ ⟨p, rfl⟩
    rcases hfp with ⟨x, ⟨q, rfl⟩, hEq⟩
    have hq_in : C_th.disc.framing q = C_mid.disc.framing p := by
      have hfix := hΦpd_Z (C_mid.disc.framing p) (Or.inr hA)
      exact Φ_pd.injective (hEq.trans hfix.symm)
    by_cases hqo : (q.1 : Euc2) ∈ OpenD2
    · exact disjoint_left.mp hCth_open_disj_Aout ⟨q, hqo, hq_in⟩ hA
    · have hq1 : ‖q.1.1‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
      have hqb : C_mid.disc.framing p ∈ range b_th.map :=
        ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, (C_th.disc.agrees_boundary _).symm.trans hq_in⟩
      exact disjoint_left.mp C_mid.open_disj_bdy ⟨p, hp, rfl⟩ hqb
  have hCmid_disj_Kkl : Disjoint (range C_mid.disc.core) K_keep_loc := by
    rw [hCmid_core, disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
    have hx_eq : x = Φ_pd x := Φ_pd.injective (hΦpd_Z (Φ_pd x) (Or.inl (Or.inr hK))).symm
    exact disjoint_left.mp hCgp_Kgp (hCth_sub (p1bStep2_core_sub_framing C_th hx)) (Or.inl ((hx_eq.symm ▸ hK).1))
  -- Step 5: Clear all hits of `C_mid` on `(dec.r₂ i₁).surface` via `04A` + `FillTwist_03A` inside `Ω_step \ A_out`!
  let K_h2 : Set M := T6.Φ '' (⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support)
  have hKh2_eq : K_h2 = T6.Φ '' p1bStep2_towerAboveRoot (dec.h₁ i₁) := by
    dsimp only [K_h2]; rw [dec.eq₂ i₁]; simp [p1bStep2_towerAboveRoot]
  have hKh2_cpt : IsCompact K_h2 := by
    have _ : Finite (dec.r₂ i₁).Outlet := inferInstance
    exact (isCompact_iUnion fun i₂ => (dec.h₂ i₁ i₂).compact_support).image_of_continuousOn
      (T6.smooth.continuousOn.mono (iUnion_subset fun i₂ =>
        (((subset_iUnion (fun j => (dec.h₂ i₁ j).support) i₂).trans subset_union_right).trans
          (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset).trans hh1_sub_W))
  let K_keep_r2 : Set M := K_keep_loc ∪ K_h2
  have hKkr2_cpt : IsCompact K_keep_r2 := hKkl_cpt.union hKh2_cpt
  have hCmid_disj_Kkr2 : Disjoint (range C_mid.disc.core) K_keep_r2 :=
    Disjoint.union_right hCmid_disj_Kkl (hKh2_eq ▸ hCmid_above)
  have hKh2_disj_reg : Disjoint K_h2
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)) :=
    p1bStep3_h2_disj_r2_regInt T6 dec i₁
  have hrem34_sub_chart : ∀ (C_s : HandleSites), C_s.remainingPlane (closedDisk (3 / 4)) ⊆ C_s.planeChartSource := by
    intro C_s z hz
    rw [HandleSites.planeChartSource, C_s.remainingPlane_iff]
    intro p hp hmem
    exact C_s.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))
  have hFcore_in_reg : ∀ u : ClosedD2,
      S.F_patch.core u ∈ T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior) := by
    intro u
    rw [(S.z_props u).2]
    have hz := (S.z_props u).1
    have hsrc := hrem34_sub_chart (dec.r₂ i₁).surface.sites hz.2
    exact ⟨_, ⟨_, ⟨((dec.r₂ i₁).surface.sites.planeInclusion_mem_interior_iff hsrc).mpr (mem_ball_zero_iff.mp hz.1),
      (dec.r₂ i₁).surface.sites.planeInclusion_not_mem_axisCircles hsrc⟩, rfl⟩, rfl⟩
  let Z_r2 : Set M := O_bdy ∪ OG.obstacleWExt ∪ K_keep_r2
  have hclZr2_disj_reg : Disjoint (closure Z_r2)
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)) := by
    rw [closure_union, closure_union, OG.isClosed_obstacleWExt.closure_eq, hKkr2_cpt.isClosed.closure_eq]
    have hreg_sub_h1 : T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior) ⊆
        T6.Φ '' (dec.h₁ i₁).support :=
      image_mono ((image_mono (by exact fun _ hx => hx.1.1)).trans
        (subset_union_left.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset))
    refine Disjoint.union_left (Disjoint.union_left (hObdy_cl_disj.mono_right hreg_sub_h1)
      ((hΩbig_obs.mono_left hT6_h1_Ωbig).symm.mono_right hreg_sub_h1))
      (Disjoint.union_left (hKall_disj_reg.mono_left inter_subset_left) hKh2_disj_reg)
  let U_room : Set M := Ω_step \ A_out
  have hUroom_o : IsOpen U_room := hΩst_o.sdiff hAout_cpt.isClosed
  have hr2_sub_Uroom : T6.Φ '' (dec.r₂ i₁).surface.image ⊆ U_room := fun y hy =>
    ⟨hKwork_Ωst (Or.inl (Or.inr (image_mono (subset_union_left.trans
      (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset) hy))),
      fun hA => disjoint_left.mp hAout_disj_r2 hA hy⟩
  have hS_sub_Uroom : S.closedCarrier ⊆ U_room := fun y hy =>
    ⟨hKwork_Ωst (Or.inr hy), fun hA => disjoint_left.mp hAout_disj_S hA hy⟩
  have hKh2_sub_base : K_h2 ⊆ T6.baseCarrier := by
    rintro _ ⟨z, hz, rfl⟩
    exact Or.inl ⟨z, Or.inl (hh1_tow ((p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset (Or.inr hz))), rfl⟩
  have hSp_disj_Kh2 : Disjoint (range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ S.V_seam) K_h2 := by
    rw [disjoint_left]; rintro y ((hyΔ | hyM) | hyV) hyKh2
    · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inl hyΔ) (hKh2_sub_base hyKh2)
    · rcases hyM with ⟨p_m, rfl⟩
      obtain ⟨u, _, huEq⟩ := S.M_base_loc p_m (hKh2_sub_base hyKh2)
      exact disjoint_left.mp hKh2_disj_reg hyKh2 (huEq ▸ hFcore_in_reg u)
    · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inr (subset_closure hyV)) (hKh2_sub_base hyKh2)
  obtain ⟨r_sub, ρ_n, b_Fsub, F_sub, z_sub, x_end_sub, hrsub_pos, hrsub_lt1, _, _, _, hxe_open,
      _, hz_sub_eq, hF_inj, hF_bij, hF_rng, hF_off_disj, _, hF_disj_h2, _, hz_props, hF_transv_plane,
      hM_hit_eq, hM_hit_tr, hM_hit_uniq, hM_core_S_only, _⟩ :=
    p1bStep3_stage2Dual_shrinkPatch T6 dec i₁ S
  let scaleD2 : ClosedD2 → ClosedD2 := fun u => ⟨r_sub • u.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg hrsub_pos.le]; nlinarith [mem_closedBall_zero_iff.mp u.2])⟩
  have hscD2_cont : Continuous scaleD2 :=
    ((continuous_const_smul r_sub).comp continuous_subtype_val).subtype_mk _
  have hscD2_inj : Injective scaleD2 := fun a b hEq =>
    Subtype.ext (smul_right_injective Euc2 hrsub_pos.ne' (congrArg Subtype.val hEq))
  have hzsub_eq' : z_sub = S.z_patch ∘ scaleD2 := funext fun u => hz_sub_eq u (scaleD2 u).2
  have hzsub_cont : Continuous z_sub := hzsub_eq' ▸ S.z_cont.comp hscD2_cont
  have hzsub_inj : Injective z_sub := hzsub_eq' ▸ S.z_inj.comp hscD2_inj
  have hzsub_open : IsOpen (z_sub '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
    have hO_D2 : IsOpen (scaleD2 '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
      have heq : scaleD2 '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} = {v : ClosedD2 | ‖(v : Euc2)‖ < r_sub} := by
        ext v; constructor
        · rintro ⟨u, hu, rfl⟩
          change ‖r_sub • u.1‖ < r_sub
          rw [norm_smul, Real.norm_of_nonneg hrsub_pos.le]; nlinarith [mem_ball_zero_iff.mp hu]
        · intro hv
          have hv' : ‖(v : Euc2)‖ < r_sub := hv
          have hv1 : ‖r_sub⁻¹ • v.1‖ < 1 := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg hrsub_pos.le]
            exact (inv_mul_lt_iff₀ hrsub_pos).mpr (by linarith)
          refine ⟨⟨r_sub⁻¹ • v.1, mem_closedBall_zero_iff.mpr hv1.le⟩, mem_ball_zero_iff.mpr hv1, ?_⟩
          apply Subtype.ext; change r_sub • (r_sub⁻¹ • v.1) = v.1
          rw [smul_smul, mul_inv_cancel₀ hrsub_pos.ne', one_smul]
      rw [heq]; exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
    let OpenSub : Set ClosedD2 := {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
    have hsub_O : scaleD2 '' OpenSub ⊆ OpenSub := by
      rintro _ ⟨u, hu, rfl⟩
      change r_sub • u.1 ∈ OpenD2
      rw [OpenD2, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrsub_pos.le]
      nlinarith [mem_ball_zero_iff.mp hu]
    have hHomeo : IsOpenMap (fun x : OpenSub => (⟨S.z_patch x.1, mem_image_of_mem S.z_patch x.2⟩ :
        S.z_patch '' OpenSub)) := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have hCE := S.z_cont.isClosedEmbedding S.z_inj
      intro U hU
      obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hU
      have h1 : IsOpen (V ∩ OpenSub) := hVo.inter (Metric.isOpen_ball.preimage continuous_subtype_val)
      have h2 : S.z_patch '' (V ∩ OpenSub) = (S.z_patch '' V) ∩ (S.z_patch '' OpenSub) :=
        Set.image_inter S.z_inj
      have hcl : IsClosed (S.z_patch '' (V ∩ OpenSub)ᶜ) := hCE.isClosedMap _ h1.isClosed_compl
      have hcomp_eq : (S.z_patch '' (V ∩ OpenSub)ᶜ)ᶜ ∩ S.z_patch '' OpenSub = S.z_patch '' (V ∩ OpenSub) := by
        ext w; constructor
        · rintro ⟨hwc, ⟨x, hxO, rfl⟩⟩
          by_cases hxV : x ∈ V
          · exact ⟨x, ⟨hxV, hxO⟩, rfl⟩
          · exact (hwc ⟨x, fun h => hxV h.1, rfl⟩).elim
        · rintro ⟨x, ⟨hxV, hxO⟩, rfl⟩
          exact ⟨fun ⟨y, hy, hyEq⟩ => hy ⟨S.z_inj hyEq ▸ hxV, S.z_inj hyEq ▸ hxO⟩, ⟨x, hxO, rfl⟩⟩
      have hOpen_im : IsOpen (S.z_patch '' (V ∩ OpenSub)) := by
        rw [← hcomp_eq]; exact hcl.isOpen_compl.inter S.z_open_img
      have him_eq : (fun x : OpenSub => (⟨S.z_patch x.1, mem_image_of_mem S.z_patch x.2⟩ : S.z_patch '' OpenSub)) ''
          ((Subtype.val : OpenSub → ClosedD2) ⁻¹' V) =
          (Subtype.val : S.z_patch '' OpenSub → ℂ) ⁻¹' (S.z_patch '' (V ∩ OpenSub)) := by
        ext ⟨w, hw⟩; constructor
        · rintro ⟨⟨x, hxO⟩, hxV, hEq⟩
          have hwEq : S.z_patch x = w := congrArg Subtype.val hEq
          exact ⟨x, ⟨hxV, hxO⟩, hwEq⟩
        · rintro ⟨x, ⟨hxV, hxO⟩, hwEq⟩
          exact ⟨⟨x, hxO⟩, hxV, Subtype.ext hwEq⟩
      rw [him_eq]; exact hOpen_im.preimage continuous_subtype_val
    have hV_o : IsOpen ((Subtype.val : OpenSub → ClosedD2) ⁻¹' (scaleD2 '' OpenSub)) :=
      hO_D2.preimage continuous_subtype_val
    have hIm := hHomeo _ hV_o
    have hOpen_in_C : IsOpen ((Subtype.val : S.z_patch '' OpenSub → ℂ) ''
        ((fun x : OpenSub => (⟨S.z_patch x.1, mem_image_of_mem S.z_patch x.2⟩ : S.z_patch '' OpenSub)) ''
          ((Subtype.val : OpenSub → ClosedD2) ⁻¹' (scaleD2 '' OpenSub)))) :=
      S.z_open_img.isOpenMap_subtype_val _ hIm
    have hEq_im : (Subtype.val : S.z_patch '' OpenSub → ℂ) ''
        ((fun x : OpenSub => (⟨S.z_patch x.1, mem_image_of_mem S.z_patch x.2⟩ : S.z_patch '' OpenSub)) ''
          ((Subtype.val : OpenSub → ClosedD2) ⁻¹' (scaleD2 '' OpenSub))) =
        z_sub '' OpenSub := by
      ext w; constructor
      · rintro ⟨_, ⟨⟨x, hxO⟩, ⟨u, huO, rfl⟩, rfl⟩, rfl⟩
        exact ⟨u, huO, hz_sub_eq u _⟩
      · rintro ⟨u, huO, rfl⟩
        exact ⟨⟨S.z_patch (scaleD2 u), mem_image_of_mem _ (hsub_O ⟨u, huO, rfl⟩)⟩,
          ⟨⟨scaleD2 u, hsub_O ⟨u, huO, rfl⟩⟩, ⟨u, huO, rfl⟩, rfl⟩, (hz_sub_eq u _).symm⟩
    exact hEq_im ▸ hOpen_in_C
  have hr2_base : T6.Φ '' (dec.r₂ i₁).surface.image ⊆ T6.baseCarrier :=
    (image_mono ((subset_union_left.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset).trans
      (hh1_tow.trans subset_union_left))).trans subset_union_left
  have hSp_cl : range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ S.V_seam ⊆ S.closedCarrier :=
    union_subset (union_subset (subset_union_left.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      (subset_closure.trans (subset_union_right.trans subset_union_left))
  have hFsub_disj_Kall : Disjoint (range F_sub.framing) K_keep_all := by
    rw [disjoint_left]; rintro y hyF hyK
    by_cases hyB : y ∈ T6.baseCarrier
    · by_cases hyC : y ∈ range F_sub.core
      · rcases hyC with ⟨u, rfl⟩
        have hreg : F_sub.core u ∈ T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior) := by
          rw [(hz_props u).2]
          have hz := (hz_props u).1
          have hsrc := hrem34_sub_chart (dec.r₂ i₁).surface.sites hz.2
          exact ⟨_, ⟨_, ⟨((dec.r₂ i₁).surface.sites.planeInclusion_mem_interior_iff hsrc).mpr (mem_ball_zero_iff.mp hz.1),
            (dec.r₂ i₁).surface.sites.planeInclusion_not_mem_axisCircles hsrc⟩, rfl⟩, rfl⟩
        exact disjoint_left.mp hKall_disj_reg hyK hreg
      · by_cases hyr2 : y ∈ T6.Φ '' (dec.r₂ i₁).surface.image
        · exact disjoint_left.mp hF_off_disj ⟨hyF, hyC⟩ hyr2
        · exact disjoint_left.mp S.F_disj_other_base (hF_rng hyF) ⟨hyB, hyr2⟩
    · exact disjoint_left.mp hS_disj_Kall_offBase (Or.inr (hF_rng hyF)) ⟨hyK, hyB⟩
  have hSp_disj_Kall : Disjoint (range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ S.V_seam) K_keep_all := by
    rw [disjoint_left]; rintro y hySp hyK
    by_cases hyB : y ∈ T6.baseCarrier
    · rcases hySp with (hyΔ | hyM) | hyV
      · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inl hyΔ) hyB
      · rcases hyM with ⟨p_m, rfl⟩
        obtain ⟨u, _, huEq⟩ := S.M_base_loc p_m hyB
        exact disjoint_left.mp hKall_disj_reg hyK (huEq ▸ hFcore_in_reg u)
      · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inr (subset_closure hyV)) hyB
    · exact disjoint_left.mp hS_disj_Kall_offBase (hSp_cl hySp) ⟨hyK, hyB⟩
  let DS : P1BStep3SingleImmersedDualSphere P.orient OG.obstacleWExt
      (dec.r₂ i₁).surface T6.Φ U_room (K_keep_r2 ∪ range b_th.map) := {
    b_F := b_Fsub, F_patch := F_sub, z_patch := z_sub
    b_m := S.b_m, Δ0 := S.Δ0, M0 := S.M0, V_seam := S.V_seam, x_end := x_end_sub
    F_inj := hF_inj, F_bij := hF_bij
    F_range_sub := fun y hy => ⟨hS_sub_Uroom (Or.inr (hF_rng hy)), by
      rintro ((hkl | hkh2) | hbt)
      · exact disjoint_left.mp hFsub_disj_Kall hy hkl.1
      · exact disjoint_left.mp hF_disj_h2 hy hkh2
      · exact disjoint_left.mp hbth_disj_S hbt (Or.inr (hF_rng hy))⟩
    F_off_core_disj_S := hF_off_disj
    z_cont := hzsub_cont, z_inj := hzsub_inj, z_open_img := hzsub_open
    z_props := hz_props
    F_transv_of_plane := hF_transv_plane
    sp_sub := fun y hy => ⟨hS_sub_Uroom (hSp_cl hy), by
      rintro ((hkl | hkh2) | hbt)
      · exact disjoint_left.mp hSp_disj_Kall hy hkl.1
      · exact disjoint_left.mp hSp_disj_Kh2 hy hkh2
      · exact disjoint_left.mp hbth_disj_S hbt (hSp_cl hy)⟩
    V_seam_props := ⟨S.V_seam_open, S.V_seam_bdy, S.V_seam_cl_obs.mono_left subset_closure⟩
    M0_inj := S.M0_inj, Δ_open_disj_M := S.Δ_open_disj_M
    Δ_sign := S.Δ_sign, Δ_fin := S.Δ_fin, Δ_nt := S.Δ_nt, Δ_bal := S.Δ_bal
    Δ_V_disj_S := (S.Δ_clV_disj_base.mono (union_subset_union Subset.rfl subset_closure) hr2_base)
    M_col_disj_S := S.M_col_disj_base.mono_right hr2_base
    M_core_S_only := hM_core_S_only
    x_end_open := hxe_open
    M_hit_eq := hM_hit_eq
    M_hit_transv := hM_hit_tr
    M_hit_uniq := hM_hit_uniq }
  obtain ⟨D_out, hDout_openU, hDout_core_sub, hGerm_out, hDout_disj_r2, hDout_disj_Kkr2⟩ :=
    p1bStep3_clear_surface_hits_immersed_dual P.orient C_mid (dec.r₂ i₁).surface
      T6.openW T6.smooth T6.injective T6.regular hr2_sub_W hGen_mid hGood_mid
      hUroom_o hr2_sub_Uroom hUroom_o hCmid_open_U Subset.rfl Subset.rfl
      hObdy_o hObdy_b (subset_union_left.trans subset_union_left)
      (subset_union_right.trans subset_union_left)
      hclZr2_disj_reg hKkr2_cpt subset_union_right hCmid_disj_Kkr2 Subset.rfl DS
  -- Extract new collar `(d_next, R_next)` from `hGerm_out.trans hGerm_mid`!
  obtain ⟨d_next, R_next, hdnext_gt, hdnext_lt1, hRnext_gt1, hRnext_lt, hDout_match⟩ :=
    p1bStep3_p181s3_s2p1_collar_match_of_germ C_th D_out (hGerm_out.trans hGerm_mid) hdgp_lt1 hRgp_gt1
      (fun u hu1 hu2 => (hCth_ext0 u).trans (hCgp_match u hu1 hu2))
  have hDout_sub_Ωst : range D_out.disc.core ⊆ Ω_step := by
    refine hDout_core_sub.trans (union_subset (union_subset ?_ sdiff_subset) sdiff_subset)
    rw [hCmid_core]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hst : x ∈ Ω_step
    · by_contra hnot; exact hnot ((Φ_pd.injective (hΦpd_out _ hnot)).symm ▸ hst)
    · rw [hΦpd_out x hst]; exact (hCgp_Ω (hCth_sub (p1bStep2_core_sub_framing C_th hx))).1
  refine ⟨b_th, D_out, d_next, R_next, hdgp_gt.trans hdnext_gt, hdnext_lt1, hRnext_gt1, hRnext_lt.trans hRgp_lt,
    hDout_sub_Ωst.trans hΩst_sub_big, hDout_match, ?_, ?_, ?_⟩
  · intro u hu1 hA
    have hm : D_out.disc.framing (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ U_room :=
      hDout_openU ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr hu1, rfl⟩
    apply hm.2
    rw [← D_out.disc.extMap_eq]; exact hA
  · rw [p1bStep3_h1_support_eq_r2_union_h2 dec i₁, image_union]
    exact Disjoint.union_right hDout_disj_r2 (hDout_disj_Kkr2.mono_right subset_union_right)
  · rw [disjoint_left]; intro y hyD hyK
    exact disjoint_left.mp hDout_disj_Kkr2 hyD (Or.inl ⟨hyK, subset_closure (hDout_sub_Ωst hyD)⟩)

end S2P1Stage1BranchClear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s2p1_balance_preserving_collar
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s2p1_glue_inner_to_full
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s2p1_clear_one_stage1_branch
