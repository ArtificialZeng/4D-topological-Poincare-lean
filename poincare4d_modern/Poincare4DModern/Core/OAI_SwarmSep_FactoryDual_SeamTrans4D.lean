import Poincare4DModern.Core.OAI_SwarmSep_FactoryDual_SeamHelpers4D
import Poincare4DModern.Core.OAI_SwarmSep_DirectSeal_SeamBlend4D

/-!
# OAI_SwarmSep_FactoryDual_SeamTrans4D — Intrinsic C^∞ Stage-Seam Transition

Builds the intrinsic smooth transition map `Ψ` across any puncture seam `j` of a
`SmoothModelSurfaceStage4D b` without assuming `S.seamParam j` is smooth, and couples it
directly to hot `exists_exterior_shell_seam_blend_strict_4d` (`OAI_SwarmSep_DirectSeal_SeamBlend4D`).

0 `sorry`, 0 `axiom`, 0 `instance`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped Manifold ContDiff Topology
open Set Filter

namespace Poincare4DModern.Core

section StageSeamTransition
set_option maxHeartbeats 800000 in
/-- **Intrinsic Smooth Puncture-Seam Transition (`fd_stage_seam_transition_4d`)**:
For any `SmoothModelSurfaceStage4D b`, handle `j`, and open injective charts
`(W_base, S.baseMap, inv_base)` and `(W_tor, S.torusMap j, inv_tor)`, produces an open
neighborhood `U_Ψ` of `K_seam = {‖u‖ = 1, ‖v‖ ≤ 1}` and explicit smooth maps `G_seam, Ψ : Euc4 → Euc4`
matching `S.seamParam j` for **all** `v ∈ Euc2` (including `‖v‖ > 1`!), with `Ψ = id` on `K_seam`,
bijective `fderiv`, and strict outward radial positivity on `K_seam`. -/
theorem fd_stage_seam_transition_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    {W_base W_tor : Set Euc4} {inv_base inv_tor : M → Euc4}
    (hWb_open : IsOpen W_base) (hWb_dom : W_base ⊆ S.baseOpenDom)
    (hWb_sub : handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos ⊆ W_base)
    (hFb_open : IsOpen (S.baseMap '' W_base))
    (hinvB_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_base (S.baseMap '' W_base))
    (hinvB_left : ∀ z ∈ W_base, inv_base (S.baseMap z) = z)
    (hinvB_right : ∀ y ∈ S.baseMap '' W_base, S.baseMap (inv_base y) = y)
    (hWt_open : IsOpen W_tor) (hWt_dom : W_tor ⊆ S.torusOpenDom j)
    (hWt_tdom : W_tor ⊆ torusThickOpenDom)
    (hWt_sub : modelPuncturedTorus4D ⊆ W_tor)
    (hFt_open : IsOpen (S.torusMap j '' W_tor))
    (hinvT_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tor (S.torusMap j '' W_tor))
    (hinvT_left : ∀ z ∈ W_tor, inv_tor (S.torusMap j z) = z) :
    let c := punctureCenter S.toThickened.genus j
    let r := punctureRadius S.toThickened.genus
    ∃ (U_Ψ : Set Euc4) (G_seam Ψ : Euc4 → Euc4),
      IsOpen U_Ψ ∧
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_Ψ ∧
      ContDiffOn ℝ ∞ G_seam U_Ψ ∧
      ContDiffOn ℝ ∞ Ψ U_Ψ ∧
      (∀ z ∈ U_Ψ, G_seam z ∈ W_tor ∧
        S.torusMap j (G_seam z) ∈ S.baseMap '' W_base ∧
        affDisc4D c r (Ψ z) ∈ W_base ∧
        S.baseMap (affDisc4D c r (Ψ z)) = S.torusMap j (G_seam z)) ∧
      (∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ Ψ z)) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → Ψ z = z) ∧
      (∀ (s : BoundaryS1) (v : Euc2),
        G_seam (euc2ProdToEuc4 (s.1, v)) =
          torusThickMap (S.seamParam j s).1.1.1 (S.seamParam j s).1.2.1 v) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        0 < inner ℝ (euc4FstCLM (fderiv ℝ Ψ z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0))))
          (euc4ToEuc2Prod z).1) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  let c := punctureCenter g j
  let r := punctureRadius g
  have hr_pos : 0 < r := punctureRadius_pos hg
  have haff_inv : ∀ w : Euc4, affDisc4D c r (affDisc4DInv c r w) = w := fun w => by
    unfold affDisc4D affDisc4DInv
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul,
      add_sub_cancel, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hinv_aff : ∀ w : Euc4, affDisc4DInv c r (affDisc4D c r w) = w := fun w => by
    unfold affDisc4D affDisc4DInv
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr_pos.ne',
      one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have haff_cd : ContDiff ℝ ∞ (affDisc4D c r) := contDiff_affDisc4D c r
  have haffInv_cd : ContDiff ℝ ∞ (affDisc4DInv c r) := by
    have h1 : ContDiff ℝ ∞ (fun z : Euc4 => r⁻¹ • ((euc4ToEuc2Prod z).1 - c)) :=
      (euc4FstCLM.contDiff.sub contDiff_const).const_smul r⁻¹
    exact euc2ProdToEuc4CLM.contDiff.comp (h1.prodMk euc4SndCLM.contDiff)
  have hseam_mem_base : ∀ (s : BoundaryS1) (v : Euc2), ‖v‖ ≤ 1 →
      affDisc4D c r (euc2ProdToEuc4 (s.1, v)) ∈ W_base := by
    intro s v hv
    let p : attachingRegion := ⟨(⟨s.1, sphere_subset_closedBall s.2⟩,
      ⟨v, mem_closedBall_zero_iff.mpr hv⟩), s.2⟩
    have hpm : punctureSeamMap g hg j p ∈ puncturedDiscBase g hg :=
      punctureSeam_subset_puncturedDiscBase hg j (by
        change ‖(c + r • s.1) - c‖ = r
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
          mem_sphere_zero_iff_norm.mp s.2, mul_one])
    exact hWb_sub ⟨punctureSeamMap g hg j p, hpm, rfl⟩
  have hseam_eq : ∀ (s : BoundaryS1) (v : Euc2), ‖v‖ ≤ 1 →
      S.baseMap (affDisc4D c r (euc2ProdToEuc4 (s.1, v))) =
        S.torusMap j (torusThickMap (S.seamParam j s).1.1.1 (S.seamParam j s).1.2.1 v) := by
    intro s v hv
    let p : attachingRegion := ⟨(⟨s.1, sphere_subset_closedBall s.2⟩,
      ⟨v, mem_closedBall_zero_iff.mpr hv⟩), s.2⟩
    exact S.seam_glue j p
  let h_map : Euc4 → Euc4 := fun z => inv_tor (S.baseMap (affDisc4D c r z))
  let h0 : Euc2 → Euc4 := fun u => h_map (euc2ProdToEuc4 (u, 0))
  let T_coord : Euc4 → (Euc2 × Euc2) × Euc2 := fun w =>
    ((torusThickInvTheta w, torusThickInvPhi w), torusThickInvV w)
  have hT_cd : ContDiffOn ℝ ∞ T_coord torusThickOpenDom :=
    ((contDiff_fst.comp contDiffOn_torusThickInv).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiffOn_torusThickInv))).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiffOn_torusThickInv))
  let G_seam : Euc4 → Euc4 := fun z =>
    torusThickMap (torusThickInvTheta (h0 (euc4ToEuc2Prod z).1))
      (torusThickInvPhi (h0 (euc4ToEuc2Prod z).1)) (euc4ToEuc2Prod z).2
  let Ψ : Euc4 → Euc4 := fun z => affDisc4DInv c r (inv_base (S.torusMap j (G_seam z)))
  have hmap_seam : ∀ (s : BoundaryS1) (v : Euc2), ‖v‖ ≤ 1 →
      h_map (euc2ProdToEuc4 (s.1, v)) =
        torusThickMap (S.seamParam j s).1.1.1 (S.seamParam j s).1.2.1 v := by
    intro s v hv
    dsimp only [h_map]; rw [hseam_eq s v hv]
    apply hinvT_left; apply hWt_sub
    exact ⟨((S.seamParam j s).1, ⟨v, mem_closedBall_zero_iff.mpr hv⟩),
      ⟨(S.seamParam j s).2.ge, trivial⟩, rfl⟩
  have hG_seam_eq : ∀ (s : BoundaryS1) (v : Euc2),
      G_seam (euc2ProdToEuc4 (s.1, v)) =
        torusThickMap (S.seamParam j s).1.1.1 (S.seamParam j s).1.2.1 v := by
    intro s v
    dsimp only [G_seam, h0]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hmap_seam s 0 (by simp)]
    have hli := fd_torusThickInv_leftInverse_ext
      (mem_sphere_zero_iff_norm.mp (S.seamParam j s).1.1.2)
      (mem_sphere_zero_iff_norm.mp (S.seamParam j s).1.2.2) (by norm_num : ‖(0 : Euc2)‖ < 3 / 2)
    rw [hli.1, hli.2.1]
  have hΨ_seam_eq : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      Ψ z = z := by
    intro z hu hv
    let s : BoundaryS1 := ⟨(euc4ToEuc2Prod z).1, mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : z = euc2ProdToEuc4 (s.1, (euc4ToEuc2Prod z).2) :=
      (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    conv_lhs => rw [hz]
    dsimp only [Ψ]
    rw [hG_seam_eq s (euc4ToEuc2Prod z).2, ← hseam_eq s (euc4ToEuc2Prod z).2 hv,
      hinvB_left _ (hseam_mem_base s _ hv), hinv_aff, ← hz]
  -- Open domain `U_h` where `h_map` is `C^∞` and lands in `W_tor ⊆ torusThickOpenDom`:
  let U_h : Set Euc4 := (affDisc4D c r) ⁻¹' (W_base ∩ S.baseMap ⁻¹' (S.torusMap j '' W_tor))
  have hUh_open : IsOpen U_h :=
    ((S.contMDiffOn_baseMap.continuousOn.mono hWb_dom).isOpen_inter_preimage
      hWb_open hFt_open).preimage haff_cd.continuous
  have hK_sub_Uh : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_h := by
    rintro z ⟨hu, hv⟩
    let s : BoundaryS1 := ⟨(euc4ToEuc2Prod z).1, mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : z = euc2ProdToEuc4 (s.1, (euc4ToEuc2Prod z).2) :=
      (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    refine ⟨hz ▸ hseam_mem_base s _ hv, ?_⟩
    rw [mem_preimage, hz, hseam_eq s _ hv]
    exact ⟨_, hWt_sub ⟨((S.seamParam j s).1, ⟨_, mem_closedBall_zero_iff.mpr hv⟩),
      ⟨(S.seamParam j s).2.ge, trivial⟩, rfl⟩, rfl⟩
  have hh_cd : ContDiffOn ℝ ∞ h_map U_h := by
    have h1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ h_map U_h :=
      (hinvT_cd.comp (S.contMDiffOn_baseMap.mono hWb_dom) (fun _ hx => hx.2)).comp
        haff_cd.contMDiff.contMDiffOn (fun _ hx => hx.1)
    exact contDiffOn_iff_contMDiffOn.mpr h1
  have hh_maps : ∀ z ∈ U_h, h_map z ∈ W_tor := by
    intro z hz
    rcases hz.2 with ⟨w, hw, hEq⟩
    dsimp only [h_map]; rw [← hEq, hinvT_left w hw]; exact hw
  -- Local inverse `h_inv` of `h_map` gives `h_map`'s bijective `fderiv` on `U_h`:
  let h_inv : Euc4 → Euc4 := fun w => affDisc4DInv c r (inv_base (S.torusMap j w))
  let W_hi : Set Euc4 := W_tor ∩ S.torusMap j ⁻¹' (S.baseMap '' W_base)
  have hWhi_open : IsOpen W_hi :=
    (S.contMDiffOn_torusMap j).continuousOn.mono hWt_dom |>.isOpen_inter_preimage hWt_open hFb_open
  have hhi_cd : ContDiffOn ℝ ∞ h_inv W_hi :=
    contDiffOn_iff_contMDiffOn.mpr <| haffInv_cd.contMDiff.contMDiffOn.comp
      (hinvB_cd.comp ((S.contMDiffOn_torusMap j).mono hWt_dom) (fun _ hx => hx.2))
      (fun _ _ => mem_univ _)
  have hhi_left : ∀ z ∈ U_h, h_map z ∈ W_hi ∧ h_inv (h_map z) = z := by
    intro z hz
    rcases hz.2 with ⟨w, hw, hEq⟩
    have hm : h_map z = w := by dsimp only [h_map]; rw [← hEq, hinvT_left w hw]
    refine ⟨⟨hm ▸ hw, by rw [mem_preimage, hm, hEq]; exact ⟨_, hz.1, rfl⟩⟩, ?_⟩
    dsimp only [h_inv]; rw [hm, hEq, hinvB_left _ hz.1, hinv_aff]
  have hh_bij : ∀ z ∈ U_h, Function.Bijective (fderiv ℝ h_map z) := by
    intro z hz
    have hd1 : DifferentiableAt ℝ h_map z :=
      (hh_cd.contDiffAt (hUh_open.mem_nhds hz)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ h_inv (h_map z) :=
      (hhi_cd.contDiffAt (hWhi_open.mem_nhds (hhi_left z hz).1)).differentiableAt (by simp)
    have hcomp : fderiv ℝ h_inv (h_map z) ∘L fderiv ℝ h_map z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z hd2 hd1]
      have hev : (h_inv ∘ h_map) =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (hUh_open.mem_nhds hz) fun x hx => (hhi_left x hx).2
      rw [hev.fderiv_eq, fderiv_id]
    exact fd_bijective_of_injective_euc4 _ fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
  have hhi_bij : ∀ w ∈ W_hi, Function.Bijective (fderiv ℝ h_inv w) := by
    intro w hw
    rcases hw.2 with ⟨x, hx, hEq⟩
    have hz_uh : affDisc4DInv c r x ∈ U_h := by
      refine ⟨by rwa [haff_inv], by rw [mem_preimage, haff_inv, ← hEq]; exact ⟨w, hw.1, rfl⟩⟩
    have hd1 : DifferentiableAt ℝ h_inv w :=
      (hhi_cd.contDiffAt (hWhi_open.mem_nhds hw)).differentiableAt (by simp)
    have hhiw : h_inv w = affDisc4DInv c r x := by
      dsimp only [h_inv]; rw [← hEq, hinvB_left x hx]
    have hd2 : DifferentiableAt ℝ h_map (h_inv w) :=
      (hh_cd.contDiffAt (hUh_open.mem_nhds (hhiw ▸ hz_uh))).differentiableAt (by simp)
    have hcomp : fderiv ℝ h_map (h_inv w) ∘L fderiv ℝ h_inv w = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp w hd2 hd1]
      have hev : (h_map ∘ h_inv) =ᶠ[𝓝 w] id :=
        Filter.eventually_of_mem (hWhi_open.mem_nhds hw) fun y hy => by
          dsimp only [Function.comp_apply, h_map, h_inv, id_apply]
          rw [haff_inv, hinvB_right _ hy.2, hinvT_left y hy.1]
      rw [hev.fderiv_eq, fderiv_id]
    exact fd_bijective_of_injective_euc4 _ fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
  -- Open domain `U_0` for `G_seam` landing in `W_hi`, and smoothness of `G_seam` and `Ψ`:
  let U_h0 : Set Euc4 := {z : Euc4 | euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) ∈ U_h ∧
    ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  have hUh0_open : IsOpen U_h0 :=
    (hUh_open.preimage (euc2ProdToEuc4CLM.continuous.comp
      (euc4FstCLM.continuous.prodMk continuous_const))).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hG_cd0 : ContDiffOn ℝ ∞ G_seam U_h0 := by
    have hh0_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => h0 (euc4ToEuc2Prod z).1) U_h0 :=
      hh_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk contDiff_const)).contDiffOn
        fun _ hz => hz.1
    have hTc : ContDiffOn ℝ ∞ (fun z : Euc4 => T_coord (h0 (euc4ToEuc2Prod z).1)) U_h0 :=
      hT_cd.comp hh0_cd fun z hz => hWt_tdom (hh_maps _ hz.1)
    exact fd_contDiff_torusThickMap.comp_contDiffOn
      ((contDiff_fst.comp_contDiffOn hTc).prodMk euc4SndCLM.contDiff.contDiffOn)
  let U_1 : Set Euc4 := U_h0 ∩ G_seam ⁻¹' W_hi
  have hU1_open : IsOpen U_1 := hG_cd0.continuousOn.isOpen_inter_preimage hUh0_open hWhi_open
  have hK_sub_U1 : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_1 := by
    rintro z ⟨hu, hv⟩
    let s : BoundaryS1 := ⟨(euc4ToEuc2Prod z).1, mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : z = euc2ProdToEuc4 (s.1, (euc4ToEuc2Prod z).2) :=
      (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    refine ⟨⟨hK_sub_Uh (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hu, by simp⟩),
      by linarith⟩, ?_⟩
    rw [mem_preimage, hz, hG_seam_eq s _]
    exact ⟨hWt_sub ⟨((S.seamParam j s).1, ⟨_, mem_closedBall_zero_iff.mpr hv⟩),
        ⟨(S.seamParam j s).2.ge, trivial⟩, rfl⟩,
      by rw [mem_preimage, ← hseam_eq s _ hv]; exact ⟨_, hseam_mem_base s _ hv, rfl⟩⟩
  have hΨ_cd1 : ContDiffOn ℝ ∞ Ψ U_1 :=
    hhi_cd.comp (hG_cd0.mono inter_subset_left) fun _ hz => hz.2
  -- Prove `fderiv ℝ G_seam z` is bijective on `K_seam`, and `fderiv ℝ Ψ (s, 0) (s, 0)` has fst = `s`!
  have hT_hmap_dv : ∀ (s : BoundaryS1) (dv : Euc2),
      fderiv ℝ (T_coord ∘ h_map) (euc2ProdToEuc4 (s.1, 0)) (euc2ProdToEuc4 (0, dv)) =
        ((0, 0), dv) := by
    intro s dv
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (s.1, t • dv)
    have hγ0 : γ 0 = euc2ProdToEuc4 (s.1, 0) := by simp [γ]
    have hγd : HasDerivAt γ (euc2ProdToEuc4 (0, dv)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • dv) dv 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const dv
      simpa [γ, euc2ProdToEuc4CLM] using
        euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 s.1).prodMk h1)
    have hms : euc2ProdToEuc4 (s.1, 0) ∈ U_h :=
      hK_sub_Uh (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨mem_sphere_zero_iff_norm.mp s.2, by simp⟩)
    have hd : DifferentiableAt ℝ (T_coord ∘ h_map) (euc2ProdToEuc4 (s.1, 0)) :=
      ((hT_cd.comp hh_cd fun z hz => hWt_tdom (hh_maps z hz)).contDiffAt
        (hUh_open.mem_nhds hms)).differentiableAt (by simp)
    have hev : ((T_coord ∘ h_map) ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
        fun t => (((S.seamParam j s).1.1.1, (S.seamParam j s).1.2.1), t • dv) := by
      have ho : IsOpen {t : ℝ | ‖t • dv‖ < 1} :=
        isOpen_lt (continuous_id.smul continuous_const).norm continuous_const
      filter_upwards [ho.mem_nhds (by simp)] with t ht
      dsimp only [Function.comp_apply, γ, T_coord]
      rw [hmap_seam s (t • dv) ht.le]
      have hli := fd_torusThickInv_leftInverse_ext
        (mem_sphere_zero_iff_norm.mp (S.seamParam j s).1.1.2)
        (mem_sphere_zero_iff_norm.mp (S.seamParam j s).1.2.2) (by linarith)
      rw [hli.1, hli.2.1, hli.2.2]
    have hrhs : HasDerivAt (fun t : ℝ => (((S.seamParam j s).1.1.1, (S.seamParam j s).1.2.1), t • dv))
        ((0, 0), dv) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) ((S.seamParam j s).1.1.1, (S.seamParam j s).1.2.1)).prodMk
        ((hasDerivAt_id (0 : ℝ)).smul_const dv)
    exact ((hd.hasFDerivAt.comp_hasDerivAt 0 (hγ0 ▸ hγd)).congr_of_eventuallyEq hev).unique hrhs
  have hTG_eq : ∀ z ∈ U_h0,
      T_coord (G_seam z) = ((torusThickInvTheta (h0 (euc4ToEuc2Prod z).1),
        torusThickInvPhi (h0 (euc4ToEuc2Prod z).1)), (euc4ToEuc2Prod z).2) := by
    intro z hz
    have hdom := hWt_tdom (hh_maps _ hz.1)
    have hθn : ‖torusThickInvTheta (h0 (euc4ToEuc2Prod z).1)‖ = 1 := by
      have hpos : 0 < ‖(euc4ToEuc2Prod (h0 (euc4ToEuc2Prod z).1)).1‖ := by linarith [hdom.1]
      unfold torusThickInvTheta
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hφn : ‖torusThickInvPhi (h0 (euc4ToEuc2Prod z).1)‖ = 1 := by
      have hpos : 0 < ‖(euc4ToEuc2Prod (h0 (euc4ToEuc2Prod z).1)).2‖ := by linarith [hdom.2.2.1]
      unfold torusThickInvPhi
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hli := fd_torusThickInv_leftInverse_ext hθn hφn hz.2
    exact Prod.ext (Prod.ext hli.1 hli.2.1) hli.2.2
  have hTG_deriv : ∀ (s : BoundaryS1) (v : Euc2) (hv : ‖v‖ ≤ 1) (du dv : Euc2),
      fderiv ℝ (T_coord ∘ G_seam) (euc2ProdToEuc4 (s.1, v)) (euc2ProdToEuc4 (du, dv)) =
        ((fderiv ℝ (T_coord ∘ h_map) (euc2ProdToEuc4 (s.1, 0)) (euc2ProdToEuc4 (du, 0))).1, dv) := by
    intro s v hv du dv
    let z : Euc4 := euc2ProdToEuc4 (s.1, v)
    let z0 : Euc4 := euc2ProdToEuc4 (s.1, 0)
    have hz_mem : z ∈ U_h0 := (hK_sub_U1 (show ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 by
      dsimp only [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨mem_sphere_zero_iff_norm.mp s.2, hv⟩)).1
    have hz0_mem : z0 ∈ U_h := hK_sub_Uh (show ‖(euc4ToEuc2Prod z0).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z0).2‖ ≤ 1 by
      dsimp only [z0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨mem_sphere_zero_iff_norm.mp s.2, by simp⟩)
    let p_fn : Euc4 → (Euc2 × Euc2) × Euc2 := fun x =>
      ((T_coord (h_map (euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, 0)))).1, (euc4ToEuc2Prod x).2)
    have hev : (T_coord ∘ G_seam) =ᶠ[𝓝 z] p_fn :=
      Filter.eventually_of_mem (hUh0_open.mem_nhds hz_mem) fun x hx => hTG_eq x hx
    rw [hev.fderiv_eq]
    have hdTh : DifferentiableAt ℝ (T_coord ∘ h_map) z0 :=
      ((hT_cd.comp hh_cd fun x hx => hWt_tdom (hh_maps x hx)).contDiffAt
        (hUh_open.mem_nhds hz0_mem)).differentiableAt (by simp)
    let inj1 : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (0 : Euc4 →L[ℝ] Euc2))
    have h1 : HasFDerivAt (fun x : Euc4 => (T_coord (h_map (inj1 x))).1)
        ((ContinuousLinearMap.fst ℝ (Euc2 × Euc2) Euc2).comp
          ((fderiv ℝ (T_coord ∘ h_map) z0).comp inj1)) z := by
      have hinj1 : inj1 z = z0 := by simp [inj1, z, z0]
      exact (ContinuousLinearMap.fst ℝ (Euc2 × Euc2) Euc2).hasFDerivAt.comp z
        ((hinj1 ▸ hdTh.hasFDerivAt).comp z inj1.hasFDerivAt)
    have hp_fd : HasFDerivAt p_fn
        (((ContinuousLinearMap.fst ℝ (Euc2 × Euc2) Euc2).comp
          ((fderiv ℝ (T_coord ∘ h_map) z0).comp inj1)).prod euc4SndCLM) z :=
      h1.prodMk euc4SndCLM.hasFDerivAt
    rw [hp_fd.fderiv]
    simp [inj1, euc4FstCLM, euc4SndCLM]
  have hT_inj : ∀ w ∈ torusThickOpenDom, Function.Injective (fderiv ℝ T_coord w) := by
    intro w hw
    have hd1 : DifferentiableAt ℝ T_coord w :=
      (hT_cd.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hw)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun p : (Euc2 × Euc2) × Euc2 => torusThickMap p.1.1 p.1.2 p.2)
        (T_coord w) := fd_contDiff_torusThickMap.differentiable (by simp) _
    have hcomp : fderiv ℝ (fun p : (Euc2 × Euc2) × Euc2 => torusThickMap p.1.1 p.1.2 p.2)
        (T_coord w) ∘L fderiv ℝ T_coord w = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp w hd2 hd1]
      have hev : ((fun p : (Euc2 × Euc2) × Euc2 => torusThickMap p.1.1 p.1.2 p.2) ∘ T_coord)
          =ᶠ[𝓝 w] id :=
        Filter.eventually_of_mem (isOpen_torusThickOpenDom.mem_nhds hw) fun x hx =>
          torusThickMap_rightInverse hx
      rw [hev.fderiv_eq, fderiv_id]
    intro a b hab
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  have hΨ_bij_seam : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      Function.Bijective (fderiv ℝ Ψ z) := by
    intro z hu hv
    let s : BoundaryS1 := ⟨(euc4ToEuc2Prod z).1, mem_sphere_zero_iff_norm.mpr hu⟩
    let v : Euc2 := (euc4ToEuc2Prod z).2
    have hz : z = euc2ProdToEuc4 (s.1, v) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    have hzU1 : z ∈ U_1 := hK_sub_U1 ⟨hu, hv⟩
    have hdG : DifferentiableAt ℝ G_seam z :=
      (hG_cd0.contDiffAt (hUh0_open.mem_nhds hzU1.1)).differentiableAt (by simp)
    have hdhi : DifferentiableAt ℝ h_inv (G_seam z) :=
      (hhi_cd.contDiffAt (hWhi_open.mem_nhds hzU1.2)).differentiableAt (by simp)
    have hcomp : fderiv ℝ Ψ z = fderiv ℝ h_inv (G_seam z) ∘L fderiv ℝ G_seam z :=
      fderiv_comp z hdhi hdG
    rw [hcomp]
    apply (hhi_bij (G_seam z) hzU1.2).comp
    apply fd_bijective_of_injective_euc4
    intro a b hab
    have hsub0 : fderiv ℝ G_seam z (a - b) = 0 := by rw [map_sub, hab, sub_self]
    let du := (euc4ToEuc2Prod (a - b)).1
    let dv := (euc4ToEuc2Prod (a - b)).2
    have hab_eq : a - b = euc2ProdToEuc4 (du, dv) := (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
    have hdT : DifferentiableAt ℝ T_coord (G_seam z) :=
      (hT_cd.contDiffAt (isOpen_torusThickOpenDom.mem_nhds (hWt_tdom hzU1.2.1))).differentiableAt (by simp)
    have hTG0 : fderiv ℝ (T_coord ∘ G_seam) z (a - b) = 0 := by
      rw [fderiv_comp z hdT hdG, ContinuousLinearMap.comp_apply, hsub0, map_zero]
    rw [hz, hab_eq, hTG_deriv s v hv du dv] at hTG0
    have hdv0 : dv = 0 := congrArg Prod.snd hTG0
    have hdu1 : (fderiv ℝ (T_coord ∘ h_map) (euc2ProdToEuc4 (s.1, 0))
        (euc2ProdToEuc4 (du, 0))).1 = (0, 0) := congrArg Prod.fst hTG0
    let dv' : Euc2 := -(fderiv ℝ (T_coord ∘ h_map) (euc2ProdToEuc4 (s.1, 0))
      (euc2ProdToEuc4 (du, 0))).2
    have hsum : fderiv ℝ (T_coord ∘ h_map) (euc2ProdToEuc4 (s.1, 0))
        (euc2ProdToEuc4 (du, dv')) = 0 := by
      have hsp : euc2ProdToEuc4 (du, dv') = euc2ProdToEuc4 (du, 0) + euc2ProdToEuc4 (0, dv') := by
        rw [← euc2ProdToEuc4CLM.map_add]; simp [Prod.mk_add_mk]
      rw [hsp, map_add, hT_hmap_dv s dv']
      apply Prod.ext
      · change (fderiv ℝ (T_coord ∘ h_map) _ _).1 + (0, 0) = (0, 0); rw [hdu1]; simp
      · change (fderiv ℝ (T_coord ∘ h_map) _ _).2 + dv' = 0; simp [dv']
    have hz0_uh : euc2ProdToEuc4 (s.1, 0) ∈ U_h :=
      hK_sub_Uh (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨mem_sphere_zero_iff_norm.mp s.2, by simp⟩)
    have hdh : DifferentiableAt ℝ h_map (euc2ProdToEuc4 (s.1, 0)) :=
      (hh_cd.contDiffAt (hUh_open.mem_nhds hz0_uh)).differentiableAt (by simp)
    have hdT0 : DifferentiableAt ℝ T_coord (h_map (euc2ProdToEuc4 (s.1, 0))) :=
      (hT_cd.contDiffAt (isOpen_torusThickOpenDom.mem_nhds (hWt_tdom (hh_maps _ hz0_uh)))).differentiableAt
        (by simp)
    rw [fderiv_comp _ hdT0 hdh, ContinuousLinearMap.comp_apply] at hsum
    have hh0_eq := hT_inj _ (hWt_tdom (hh_maps _ hz0_uh)) (hsum.trans (map_zero _).symm)
    have hvec0 := (hh_bij _ hz0_uh).1 (hh0_eq.trans (map_zero _).symm)
    have hdu0 : du = 0 := by
      have := congrArg (fun x => (euc4ToEuc2Prod x).1) hvec0
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
    exact sub_eq_zero.mp (by rw [hab_eq, hdu0, hdv0]; exact euc2ProdToEuc4CLM.map_zero)
  -- Restrict `U_1` to the open set `U_Ψ` where `LinearMap.det (fderiv ℝ Ψ z) ≠ 0`:
  let U_Ψ : Set Euc4 := U_1 ∩ {z : Euc4 | LinearMap.det (fderiv ℝ Ψ z).toLinearMap ≠ 0}
  have hdet_cont : ContinuousOn (fun z : Euc4 => LinearMap.det (fderiv ℝ Ψ z).toLinearMap) U_1 := by
    have hdf : ContinuousOn (fderiv ℝ Ψ) U_1 := hΨ_cd1.continuousOn_fderiv_of_isOpen hU1_open (by simp)
    exact Continuous.comp_continuousOn
      ((Matrix.det_apply _ |> fun _ => continuous_finset_sum _ fun _ _ =>
        continuous_const.mul (continuous_finset_prod _ fun _ _ =>
          continuous_apply _ |>.comp (continuous_apply _))).comp
        (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).continuous_of_finiteDimensional |>.comp
        (ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional)
      hdf |> fun h => by
        refine h.congr fun z _ => ?_
        exact (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _).symm
  have hUΨ_open : IsOpen U_Ψ := hdet_cont.isOpen_inter_preimage hU1_open isOpen_ne
  have hK_sub_UΨ : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_Ψ := by
    rintro z ⟨hu, hv⟩
    refine ⟨hK_sub_U1 ⟨hu, hv⟩, ?_⟩
    exact LinearMap.det_ne_zero_of_isUnit (Module.End.isUnit_iff.mpr (hΨ_bij_seam z hu hv))
  have hΨ_bij_UΨ : ∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ Ψ z) := fun z hz =>
    Module.End.isUnit_iff.mp ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2))
  -- Strict outward radial positivity via connectedness of `[0, 1]`:
  have hrad_pos : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      0 < inner ℝ (euc4FstCLM (fderiv ℝ Ψ z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0))))
        (euc4ToEuc2Prod z).1 := by
    intro z hu hv
    let s : BoundaryS1 := ⟨(euc4ToEuc2Prod z).1, mem_sphere_zero_iff_norm.mpr hu⟩
    let v : Euc2 := (euc4ToEuc2Prod z).2
    let lam : Euc2 → ℝ := fun w =>
      inner ℝ (euc4FstCLM (fderiv ℝ Ψ (euc2ProdToEuc4 (s.1, w)) (euc2ProdToEuc4 (s.1, 0)))) s.1
    have hlam0 : lam 0 = 1 := by
      let z0 : Euc4 := euc2ProdToEuc4 (s.1, 0)
      have hz0_u1 : z0 ∈ U_1 := hK_sub_U1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hu, by simp⟩)
      have hz0_uh : z0 ∈ U_h := hK_sub_Uh (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hu, by simp⟩)
      have hG0_eq : G_seam z0 = h_map z0 := by
        rw [hG_seam_eq s 0, hmap_seam s 0 (by simp)]
      let dv' : Euc2 := -(fderiv ℝ (T_coord ∘ h_map) z0 (euc2ProdToEuc4 (s.1, 0))).2
      have hTeq : fderiv ℝ (T_coord ∘ G_seam) z0 (euc2ProdToEuc4 (s.1, 0)) =
          fderiv ℝ (T_coord ∘ h_map) z0 (euc2ProdToEuc4 (s.1, dv')) := by
        rw [hTG_deriv s 0 (by simp) s.1 0]
        have hsp : euc2ProdToEuc4 (s.1, dv') =
            euc2ProdToEuc4 (s.1, 0) + euc2ProdToEuc4 (0, dv') := by
          rw [← euc2ProdToEuc4CLM.map_add]; simp [Prod.mk_add_mk]
        rw [hsp, map_add, hT_hmap_dv s dv']
        apply Prod.ext
        · change _ = (fderiv ℝ (T_coord ∘ h_map) z0 _).1 + (0, 0); simp
        · change 0 = (fderiv ℝ (T_coord ∘ h_map) z0 _).2 + dv'; simp [dv']
      have hdG : DifferentiableAt ℝ G_seam z0 :=
        (hG_cd0.contDiffAt (hUh0_open.mem_nhds hz0_u1.1)).differentiableAt (by simp)
      have hdh : DifferentiableAt ℝ h_map z0 :=
        (hh_cd.contDiffAt (hUh_open.mem_nhds hz0_uh)).differentiableAt (by simp)
      have hdT : DifferentiableAt ℝ T_coord (G_seam z0) :=
        (hT_cd.contDiffAt (isOpen_torusThickOpenDom.mem_nhds (hWt_tdom hz0_u1.2.1))).differentiableAt (by simp)
      rw [fderiv_comp z0 hdT hdG, fderiv_comp z0 (hG0_eq ▸ hdT) hdh, hG0_eq] at hTeq
      have hGeq : fderiv ℝ G_seam z0 (euc2ProdToEuc4 (s.1, 0)) =
          fderiv ℝ h_map z0 (euc2ProdToEuc4 (s.1, dv')) :=
        hT_inj _ (hWt_tdom (hh_maps z0 hz0_uh)) hTeq
      have hdhi : DifferentiableAt ℝ h_inv (G_seam z0) :=
        (hhi_cd.contDiffAt (hWhi_open.mem_nhds hz0_u1.2)).differentiableAt (by simp)
      have hΨ0 : fderiv ℝ Ψ z0 (euc2ProdToEuc4 (s.1, 0)) = euc2ProdToEuc4 (s.1, dv') := by
        rw [show Ψ = h_inv ∘ G_seam from rfl, fderiv_comp z0 hdhi hdG,
          ContinuousLinearMap.comp_apply, hGeq, hG0_eq,
          ← ContinuousLinearMap.comp_apply, ← fderiv_comp z0 (hG0_eq ▸ hdhi) hdh]
        have hev : (h_inv ∘ h_map) =ᶠ[𝓝 z0] id :=
          Filter.eventually_of_mem (hUh_open.mem_nhds hz0_uh) fun x hx => (hhi_left x hx).2
        rw [hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
      dsimp only [lam]; rw [hΨ0]
      change inner ℝ (euc4ToEuc2Prod (euc2ProdToEuc4 (s.1, dv'))).1 s.1 = 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, real_inner_self_eq_norm_sq, hu]; norm_num
    have hlam_ne : ∀ w : Euc2, ‖w‖ ≤ 1 → lam w ≠ 0 := by
      intro w hw h0
      let zw := euc2ProdToEuc4 (s.1, w)
      have hids := fd_fderiv_id_on_seam hUΨ_open hK_sub_UΨ (hΨ_cd1.mono inter_subset_left)
        hΨ_seam_eq hu hw
      let res := fderiv ℝ Ψ zw (euc2ProdToEuc4 (s.1, 0))
      let w1 := (euc4ToEuc2Prod res).1
      let w2 := (euc4ToEuc2Prod res).2
      let a := inner ℝ w1 (fdPerp2D s.1)
      have hw1 : w1 = a • fdPerp2D s.1 := by
        have hd := fd_euc2_decomp_unit hu w1
        have hws : inner ℝ w1 s.1 = 0 := h0
        simpa [hws, a] using hd
      have hkill : fderiv ℝ Ψ zw (euc2ProdToEuc4 (s.1 - a • fdPerp2D s.1, -w2)) = 0 := by
        have hsp : euc2ProdToEuc4 (s.1 - a • fdPerp2D s.1, -w2) =
            euc2ProdToEuc4 (s.1, 0) - a • euc2ProdToEuc4 (fdPerp2D s.1, 0) -
              euc2ProdToEuc4 (0, w2) := by
          rw [← euc2ProdToEuc4CLM.map_smul, ← euc2ProdToEuc4CLM.map_sub,
            ← euc2ProdToEuc4CLM.map_sub]
          congr 1; ext <;> simp
        rw [hsp, map_sub, map_sub, map_smul, hids.1, hids.2 w2]
        have hres : res = euc2ProdToEuc4 (a • fdPerp2D s.1, w2) := by
          rw [← hw1]; exact (euc2ProdToEuc4_euc4ToEuc2Prod res).symm
        change res - a • euc2ProdToEuc4 (fdPerp2D s.1, 0) - euc2ProdToEuc4 (0, w2) = 0
        rw [hres, ← euc2ProdToEuc4CLM.map_smul, ← euc2ProdToEuc4CLM.map_sub,
          ← euc2ProdToEuc4CLM.map_sub]
        convert euc2ProdToEuc4CLM.map_zero using 2; ext <;> simp
      have hvec0 := (hΨ_bij_seam zw (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw)).1 (hkill.trans (map_zero _).symm)
      have hs_eq : s.1 - a • fdPerp2D s.1 = 0 := by
        have := congrArg (fun x => (euc4ToEuc2Prod x).1) hvec0
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hi := congrArg (fun x => inner ℝ x s.1) hs_eq
      rw [inner_sub_left, inner_smul_left, fdPerp2D_inner_self, real_inner_self_eq_norm_sq,
        hu, inner_zero_left] at hi
      norm_num at hi
    by_contra hle; push Not at hle
    have hneg : lam v < 0 := lt_of_le_of_ne (by
      simpa [lam, s, v, euc2ProdToEuc4_euc4ToEuc2Prod] using hle) (hlam_ne v hv)
    let φ : ℝ → ℝ := fun t => lam (t • v)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
      have hdf : ContinuousOn (fderiv ℝ Ψ) U_Ψ :=
        (hΨ_cd1.mono inter_subset_left).continuousOn_fderiv_of_isOpen hUΨ_open (by simp)
      have hpath : ContinuousOn (fun t : ℝ => euc2ProdToEuc4 (s.1, t • v)) (Set.Icc 0 1) :=
        (euc2ProdToEuc4CLM.continuous.comp
          (continuous_const.prodMk (continuous_id.smul continuous_const))).continuousOn
      have hmaps : MapsTo (fun t : ℝ => euc2ProdToEuc4 (s.1, t • v)) (Set.Icc 0 1) U_Ψ := by
        intro t ht
        apply hK_sub_UΨ; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨hu, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv
      exact ((innerSL ℝ s.1).continuous.comp
        (euc4FstCLM.continuous.comp
          (ContinuousLinearMap.apply ℝ Euc4 (euc2ProdToEuc4 (s.1, 0))).continuous)).comp_continuousOn
        (hdf.comp hpath hmaps)
    have h0mem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := by
      simp only [φ, one_smul, zero_smul, hlam0]; exact ⟨hneg.le, zero_le_one⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hφ_cont h0mem
    exact hlam_ne (t • v) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv) ht0
  refine ⟨U_Ψ, G_seam, Ψ, hUΨ_open, hK_sub_UΨ,
    hG_cd0.mono (inter_subset_left.trans inter_subset_left),
    hΨ_cd1.mono inter_subset_left, ?_, hΨ_bij_UΨ, hΨ_seam_eq, hG_seam_eq, hrad_pos⟩
  intro z hz
  rcases hz.1.2.2 with ⟨x, hx, hEq⟩
  refine ⟨hz.1.2.1, ⟨x, hx, hEq⟩, ?_, ?_⟩
  · dsimp only [Ψ]; rw [haff_inv, ← hEq, hinvB_left x hx]; exact hx
  · dsimp only [Ψ]; rw [haff_inv, hinvB_right _ ⟨x, hx, hEq⟩]

end StageSeamTransition

/-- Direct coupling of `fd_stage_seam_transition_4d` with hot
`exists_exterior_shell_seam_blend_strict_4d` (strict outward radial clearance on `K_sh`). -/
theorem fd_stage_seam_blend_strict_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    {W_base W_tor : Set Euc4} {inv_base inv_tor : M → Euc4}
    (hWb_open : IsOpen W_base) (hWb_dom : W_base ⊆ S.baseOpenDom)
    (hWb_sub : handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos ⊆ W_base)
    (hFb_open : IsOpen (S.baseMap '' W_base))
    (hinvB_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_base (S.baseMap '' W_base))
    (hinvB_left : ∀ z ∈ W_base, inv_base (S.baseMap z) = z)
    (hinvB_right : ∀ y ∈ S.baseMap '' W_base, S.baseMap (inv_base y) = y)
    (hWt_open : IsOpen W_tor) (hWt_dom : W_tor ⊆ S.torusOpenDom j)
    (hWt_tdom : W_tor ⊆ torusThickOpenDom)
    (hWt_sub : modelPuncturedTorus4D ⊆ W_tor)
    (hFt_open : IsOpen (S.torusMap j '' W_tor))
    (hinvT_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tor (S.torusMap j '' W_tor))
    (hinvT_left : ∀ z ∈ W_tor, inv_tor (S.torusMap j z) = z) :
    let c := punctureCenter S.toThickened.genus j
    let r := punctureRadius S.toThickened.genus
    ∃ (U_Ψ : Set Euc4) (G_seam Ψ : Euc4 → Euc4) (Λ κ_δ ε_max c_u : ℝ),
      IsOpen U_Ψ ∧
      ContDiffOn ℝ ∞ G_seam U_Ψ ∧
      ContDiffOn ℝ ∞ Ψ U_Ψ ∧
      (∀ z ∈ U_Ψ, G_seam z ∈ W_tor ∧
        S.torusMap j (G_seam z) ∈ S.baseMap '' W_base ∧
        affDisc4D c r (Ψ z) ∈ W_base ∧
        S.baseMap (affDisc4D c r (Ψ z)) = S.torusMap j (G_seam z)) ∧
      (∀ (s : BoundaryS1) (v : Euc2),
        G_seam (euc2ProdToEuc4 (s.1, v)) =
          torusThickMap (S.seamParam j s).1.1.1 (S.seamParam j s).1.2.1 v) ∧
      0 < Λ ∧ Λ ≤ 1 / 2 ∧ 0 < κ_δ ∧ κ_δ ≤ 1 / 16 ∧ 0 < ε_max ∧ ε_max ≤ 1 / 8 ∧ 0 < c_u ∧
      {z : Euc4 | 1 - ε_max ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε_max ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * ε_max} ⊆ U_Ψ ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_max →
        let δ : ℝ := κ_δ * ε
        let M_seam : Euc4 → Euc4 := fun z =>
          let u := (euc4ToEuc2Prod z).1
          let v := (euc4ToEuc2Prod z).2
          let t := Real.smoothTransition ((‖u‖ - (1 + δ / 2)) / δ)
          (1 - t) • Ψ (euc2ProdToEuc4 (shellRadScale Λ u, v)) + t • z
        let U_sh : Set Euc4 :=
          {z : Euc4 | 1 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + 2 * δ ∧
            1 + ε / 2 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + 3 * ε / 2}
        let K_sh : Set Euc4 :=
          {z : Euc4 | 1 + δ / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 7 * δ / 4 ∧
            1 + 3 * ε / 4 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 5 * ε / 4}
        ContDiffOn ℝ ∞ M_seam U_sh ∧
        (∀ z ∈ U_sh, Function.Bijective (fderiv ℝ M_seam z)) ∧
        Set.InjOn M_seam K_sh ∧
        (∀ z ∈ U_sh, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ / 2 →
          M_seam z = Ψ (euc2ProdToEuc4 (shellRadScale Λ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) ∧
        (∀ z ∈ U_sh, 1 + 3 * δ / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → M_seam z = z) ∧
        (∀ z ∈ K_sh,
          ‖(euc4ToEuc2Prod (M_seam z)).2 - (euc4ToEuc2Prod z).2‖ ≤ ε / 8 ∧
          1 + c_u * ε ≤ ‖(euc4ToEuc2Prod (M_seam z)).1‖) := by
  obtain ⟨U_Ψ, G_seam, Ψ, hU_open, hSeam_sub, hG_cd, hΨ_cd, hmaps, _, hΨ_id, hG_seam, hrad⟩ :=
    fd_stage_seam_transition_4d S j hWb_open hWb_dom hWb_sub hFb_open hinvB_cd hinvB_left
      hinvB_right hWt_open hWt_dom hWt_tdom hWt_sub hFt_open hinvT_cd hinvT_left
  obtain ⟨Λ, κ_δ, ε_max, c_u, hΛ0, hΛh, hκ0, hκ16, hε0, hε8, hcu0, hbox, hblend⟩ :=
    exists_exterior_shell_seam_blend_strict_4d hU_open hSeam_sub hΨ_cd hΨ_id
      (fun z hu hv => by rw [real_inner_comm]; exact hrad z hu hv)
  exact ⟨U_Ψ, G_seam, Ψ, Λ, κ_δ, ε_max, c_u, hU_open, hG_cd, hΨ_cd, hmaps, hG_seam,
    hΛ0, hΛh, hκ0, hκ16, hε0, hε8, hcu0, hbox, hblend⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fd_stage_seam_transition_4d
#print axioms Poincare4DModern.Core.fd_stage_seam_blend_strict_4d
