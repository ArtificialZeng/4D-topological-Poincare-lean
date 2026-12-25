/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreFlatB_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Slice C: Euclidean 3-Step `Σ_p`-Preserving Germ (`SwFinal_99B_Step1PreFlatC_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreFlatC_4D`)

Pure-Euclidean 3-step core+framing straightening `s1pf_euc4_sigmaPreserving_flat_diffeo`:
given `f₀ : Euc4 → Euc4` with `f₀ 0 = 0`, `Bijective (fderiv ℝ f₀ 0)`, and
`Bijective (fderiv ℝ (fun u => euc4FstCLM (f₀ (u, 0))) 0)`:
1. builds `τ_u, σ_n : Bool` and `ψ12 : SmoothEucDiffeo 4` supported in `ball 0 R_fl` preserving
   `{z 0 = 0 ∧ z 1 = 0}` and flattening `f₀ (u, 0)` onto `{z 2 = 0 ∧ z 3 = 0}` near `0`;
2. for ANY `0 < R_3 ≤ R_fl`, builds `Ψ₃ : SmoothEucDiffeo 4` supported in `ball 0 R_3` fixing
   `{z 2 = 0 ∧ z 3 = 0}` pointwise so `Ψ₃.symm (ψ12 (f₀ x)) = flip0 τ_u (flip3 σ_n x)` near `0`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private flipCoord4 flipCoord4_det from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PartnerOrientation5D

section Euc4SigmaPreservingGerm

private lemma s1pf_euc4_diffeo_bij (Ψ : SmoothEucDiffeo 4) (z : Euc4) :
    Function.Bijective (fderiv ℝ Ψ.toEquiv z) := by
  have hL : Ψ.toEquiv.symm ∘ Ψ.toEquiv = id := by funext x; exact Ψ.toEquiv.symm_apply_apply x
  have hc := fderiv_comp z (Ψ.contDiff_invFun.differentiable (by simp) (Ψ.toEquiv z))
    (Ψ.contDiff_toFun.differentiable (by simp) z)
  rw [hL, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ Ψ.toEquiv z) := Function.LeftInverse.injective fun v => by
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hc; simpa using this.symm
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

theorem s1pf_euc4_sigmaPreserving_flat_diffeo
    {f₀ : Euc4 → Euc4} {U : Set Euc4} (hU : U ∈ 𝓝 (0 : Euc4))
    (hf : ContDiffOn ℝ ∞ f₀ U) (hf0 : f₀ 0 = 0)
    (hf₀_bij : Function.Bijective (fderiv ℝ f₀ 0))
    (hTu_bij : Function.Bijective (fderiv ℝ (fun u : Euc 2 => euc4FstCLM (f₀ (euc2ProdToEuc4 (u, 0)))) 0))
    {R_fl : ℝ} (hRfl0 : 0 < R_fl) :
    ∃ (τ_u σ_n : Bool) (ψ12 : SmoothEucDiffeo 4),
      (∀ z : Euc4, R_fl ≤ ‖z‖ → ψ12.toEquiv z = z) ∧
      ψ12.toEquiv 0 = 0 ∧
      (∀ w : Euc4, w 0 = 0 → w 1 = 0 → (ψ12.toEquiv.symm w) 0 = 0 ∧ (ψ12.toEquiv.symm w) 1 = 0) ∧
      (∀ᶠ u : Euc 2 in 𝓝 (0 : Euc 2),
        (ψ12.toEquiv (f₀ (euc2ProdToEuc4 (u, 0)))) 2 = 0 ∧
        (ψ12.toEquiv (f₀ (euc2ProdToEuc4 (u, 0)))) 3 = 0) ∧
      (∀ (R_3 : ℝ), 0 < R_3 →
        ∃ Ψ₃ : SmoothEucDiffeo 4,
          (∀ z : Euc4, R_3 ≤ ‖z‖ → Ψ₃.toEquiv z = z) ∧
          (∀ z : Euc4, z 2 = 0 → z 3 = 0 → Ψ₃.toEquiv z = z) ∧
          (∀ᶠ x in 𝓝 (0 : Euc4),
            Ψ₃.toEquiv.symm (ψ12.toEquiv (f₀ x)) =
              cdxAstraV3B_coordinateFlip 0 τ_u (cdxAstraV3B_normalFlip σ_n x))) := by
  classical
  have hf₀_cd : ContDiffAt ℝ ∞ f₀ 0 := hf.contDiffAt hU
  obtain ⟨Ψ₁, hΨ₁_out, hΨ₁_01, hΨ₁_flat⟩ := s1pf_coreShear_flat hU hf hf0 hTu_bij hRfl0
  have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext k; fin_cases k <;> rfl
  have hΨ1_0 : Ψ₁.toEquiv 0 = 0 := by
    have h01 := hΨ₁_01 0
    have hs0 : euc4SndCLM (Ψ₁.toEquiv 0) = 0 := by
      have h := hΨ₁_flat.self_of_nhds; rwa [h00, hf0] at h
    ext k; fin_cases k
    · exact h01.1
    · exact h01.2
    · exact congrArg (fun v : Euc 2 => v 0) hs0
    · exact congrArg (fun v : Euc 2 => v 1) hs0
  let T_u : Euc 2 → Euc 2 := fun u => euc4FstCLM (f₀ (euc2ProdToEuc4 (u, 0)))
  let fl2X_M : Euc 2 →ₗ[ℝ] Euc 2 := Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis !![(-1 : ℝ), 0; 0, 1]
  have hfl2X_M_ev (v : Euc 2) : fl2X_M v = WithLp.toLp 2 ![-v 0, v 1] := by
    have hs (j k : Fin 2) : ((LinearIsometryEquiv.refl ℝ (Euc 2)).symm (EuclideanSpace.single j (1 : ℝ))).ofLp k =
        if k = j then 1 else 0 := by
      change (Pi.single (M := fun _ : Fin 2 => ℝ) j (1 : ℝ)) k = _; simp [Pi.single_apply]
    ext i; fin_cases i <;> simp [fl2X_M, Matrix.toLin_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.basisFun, Fin.sum_univ_two, hs]
  let fl2X : Bool → Euc 2 ≃L[ℝ] Euc 2 := fun b =>
    if b then (LinearEquiv.ofLinearMap fl2X_M fl2X_M
      (by ext v i; change (fl2X_M (fl2X_M v)) i = v i; rw [hfl2X_M_ev, hfl2X_M_ev]; fin_cases i <;> simp)
      (by ext v i; change (fl2X_M (fl2X_M v)) i = v i; rw [hfl2X_M_ev, hfl2X_M_ev]; fin_cases i <;> simp)).toContinuousLinearEquiv
    else ContinuousLinearEquiv.refl ℝ (Euc 2)
  have hfl2X_ev (b : Bool) (u : Euc 2) : fl2X b u = WithLp.toLp 2 ![(if b then -1 else 1) * u 0, u 1] := by
    cases b
    · ext k; fin_cases k <;> simp [fl2X]
    · change fl2X_M u = _; rw [hfl2X_M_ev]; ext k; fin_cases k <;> simp
  have hfl2X_det (b : Bool) : (fl2X b : Euc 2 →L[ℝ] Euc 2).det = if b then -1 else 1 := by
    cases b
    · change LinearMap.det (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2) = 1; exact LinearMap.det_id
    · change LinearMap.det fl2X_M = -1
      dsimp only [fl2X_M]; rw [LinearMap.det_toLin, Matrix.det_fin_two]; norm_num
  have hTu_det_ne : (fderiv ℝ T_u 0).det ≠ 0 := (det_ne_zero_iff_bijective _).mpr hTu_bij
  let τ_u : Bool := decide (¬ 0 < (fderiv ℝ T_u 0).det)
  let inl2 : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (u, 0)
  have hinl_cd : ContDiff ℝ ∞ inl2 := euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hinl0 : inl2 0 = 0 := h00
  let T_u' : Euc 2 → Euc 2 := fun u => T_u (fl2X τ_u u)
  have hfl0 : fl2X τ_u 0 = 0 := map_zero _
  have hTu_cd : ContDiffAt ℝ ∞ T_u 0 :=
    euc4FstCLM.contDiff.contDiffAt.comp 0 ((hinl0.symm ▸ hf₀_cd).comp 0 hinl_cd.contDiffAt)
  have hTu'_cd : ContDiffAt ℝ ∞ T_u' 0 := (hfl0.symm ▸ hTu_cd).comp 0 (fl2X τ_u).contDiff.contDiffAt
  have hTu'_det : 0 < (fderiv ℝ T_u' 0).det := by
    have hfd : fderiv ℝ T_u' 0 = (fderiv ℝ T_u 0).comp (fl2X τ_u).toContinuousLinearMap := by
      have h1 : HasFDerivAt (T_u ∘ fl2X τ_u) ((fderiv ℝ T_u 0).comp (fl2X τ_u).toContinuousLinearMap) 0 := by
        have := ((hfl0.symm ▸ hTu_cd).differentiableAt (by simp)).hasFDerivAt.comp (0 : Euc 2) (fl2X τ_u).hasFDerivAt
        rwa [hfl0] at this
      exact h1.fderiv
    rw [hfd]
    change 0 < LinearMap.det ((fderiv ℝ T_u 0).toLinearMap.comp (fl2X τ_u : Euc 2 →L[ℝ] Euc 2).toLinearMap)
    rw [LinearMap.det_comp]; change 0 < (fderiv ℝ T_u 0).det * (fl2X τ_u : Euc 2 →L[ℝ] Euc 2).det
    rw [hfl2X_det]; dsimp only [τ_u]
    by_cases hp : 0 < (fderiv ℝ T_u 0).det
    · simp [hp]
    · simp only [hp, not_false_eq_true, decide_true, ↓reduceIte]
      have hneg := lt_of_le_of_ne (not_lt.mp hp) hTu_det_ne; linarith
  obtain ⟨T2, hT2_cont, hT2_det, hT2_0, hT2_W, hT2_1⟩ := s1pf_blockDiag_clm_path (fderiv ℝ T_u' 0) hTu'_det
  let f2_map : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (T_u' (euc4FstCLM z), euc4SndCLM z)
  let inl_f2 : Euc4 → Euc4 := fun z => inl2 (fl2X τ_u (euc4FstCLM z))
  have hinlf2_cd : ContDiff ℝ ∞ inl_f2 := hinl_cd.comp ((fl2X τ_u).contDiff.comp euc4FstCLM.contDiff)
  have hinlf2_0 : inl_f2 0 = 0 := by simp [inl_f2, hinl0]
  let U₂ : Set Euc4 := inl_f2 ⁻¹' U
  have hU₂ : U₂ ∈ 𝓝 (0 : Euc4) := hinlf2_cd.continuous.continuousAt.preimage_mem_nhds (hinlf2_0.symm ▸ hU)
  have hf2_on : ContDiffOn ℝ ∞ f2_map U₂ :=
    euc2ProdToEuc4CLM.contDiff.contDiffOn.comp
      ((euc4FstCLM.contDiff.contDiffOn.comp (hf.comp hinlf2_cd.contDiffOn (fun _ hz => hz)) (fun _ _ => Set.mem_univ _)).prodMk
        euc4SndCLM.contDiff.contDiffOn) (fun _ _ => Set.mem_univ _)
  have hTu'0 : T_u' 0 = 0 := by dsimp only [T_u', T_u]; rw [hfl0, h00, hf0, map_zero]
  have hf2_0 : f2_map 0 = 0 := by
    dsimp only [f2_map]; rw [map_zero, map_zero, hTu'0]; exact h00
  have hf2_fd : fderiv ℝ f2_map 0 = T2 1 := by
    have hfst0 : euc4FstCLM (0 : Euc4) = 0 := map_zero _
    have h1 : HasFDerivAt (fun z : Euc4 => T_u' (euc4FstCLM z)) ((fderiv ℝ T_u' 0).comp euc4FstCLM) 0 := by
      have := ((hfst0.symm ▸ hTu'_cd).differentiableAt (by simp)).hasFDerivAt.comp (0 : Euc4) euc4FstCLM.hasFDerivAt
      rwa [hfst0] at this
    have h2 : HasFDerivAt f2_map (euc2ProdToEuc4CLM.comp (((fderiv ℝ T_u' 0).comp euc4FstCLM).prod euc4SndCLM)) 0 :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp (0 : Euc4) (h1.prodMk euc4SndCLM.hasFDerivAt)
    rw [h2.fderiv]; ext z; rw [hT2_1 z]; rfl
  obtain ⟨Ψ₂, hΨ₂_out, hΨ₂_W, hΨ₂_ev⟩ := s1pf_subspace_fixing_local_germ
    (LinearMap.ker euc4FstCLM.toLinearMap) hT2_cont hT2_det hT2_0 hT2_W
    hU₂ hf2_on
    hf2_0 hf2_fd (Filter.Eventually.of_forall fun z hz => by
      have h0 : euc4FstCLM z = 0 := hz
      dsimp only [f2_map]; rw [h0, hTu'0]
      ext k; fin_cases k
      · exact (congrArg (fun v : Euc 2 => v 0) h0).symm
      · exact (congrArg (fun v : Euc 2 => v 1) h0).symm
      · rfl
      · rfl) hRfl0
  let ψ12 : SmoothEucDiffeo 4 := Ψ₁.trans Ψ₂.symm
  have hflipCoord (i : Fin 4) (x : Euc4) (k : Fin 4) : (flipCoord4 i x) k = if k = i then -x k else x k := rfl
  have hflip0_ev (x : Euc4) : cdxAstraV3B_coordinateFlip 0 τ_u x = euc2ProdToEuc4 (fl2X τ_u (euc4FstCLM x), euc4SndCLM x) := by
    cases hτ : τ_u
    · ext k; fin_cases k <;> rfl
    · ext k; fin_cases k
      · change (flipCoord4 0 x) 0 = (fl2X true (euc4FstCLM x)) 0
        rw [hflipCoord, hfl2X_ev]; simp [euc4FstCLM, euc4ToEuc2Prod]
      · change (flipCoord4 0 x) 1 = (fl2X true (euc4FstCLM x)) 1
        rw [hflipCoord, hfl2X_ev]; simp [euc4FstCLM, euc4ToEuc2Prod]
      · change (flipCoord4 0 x) 2 = x 2; rw [hflipCoord]; simp
      · change (flipCoord4 0 x) 3 = x 3; rw [hflipCoord]; simp
  let g₂ : Euc4 → Euc4 := fun x => ψ12.toEquiv (f₀ (cdxAstraV3B_coordinateFlip 0 τ_u x))
  have hcf0 : cdxAstraV3B_coordinateFlip 0 τ_u 0 = 0 := map_zero _
  have hg₂_cd : ContDiffAt ℝ ∞ g₂ 0 :=
    ψ12.contDiff_toFun.contDiffAt.comp 0 ((hcf0.symm ▸ hf₀_cd).comp 0 (cdxAstraV3B_coordinateFlip 0 τ_u).contDiff.contDiffAt)
  have hψ12_0 : ψ12.toEquiv 0 = 0 := by
    change Ψ₂.toEquiv.symm (Ψ₁.toEquiv 0) = 0; rw [hΨ1_0]
    exact Ψ₂.toEquiv.symm_apply_eq.mpr (hΨ₂_W 0 (by simp)).symm
  have hg₂_0 : g₂ 0 = 0 := by simp [g₂, hf0, hψ12_0]
  have hg₂_fix_core : ∀ᶠ x in 𝓝 (0 : Euc4), x ∈ LinearMap.ker euc4SndCLM.toLinearMap → g₂ x = x := by
    have hEv1 : ∀ᶠ u in 𝓝 (0 : Euc 2), Ψ₂.toEquiv (euc2ProdToEuc4 (u, 0)) = f2_map (euc2ProdToEuc4 (u, 0)) := by
      have ht : Tendsto inl2 (𝓝 0) (𝓝 0) := by simpa [hinl0] using hinl_cd.continuous.tendsto 0
      exact ht.eventually hΨ₂_ev
    have hEv2 : ∀ᶠ u in 𝓝 (0 : Euc 2), euc4SndCLM (Ψ₁.toEquiv (f₀ (euc2ProdToEuc4 (fl2X τ_u u, 0)))) = 0 := by
      have ht : Tendsto (fl2X τ_u) (𝓝 0) (𝓝 0) := by simpa using (fl2X τ_u).continuous.tendsto 0
      exact ht.eventually hΨ₁_flat
    have ht_fst : Tendsto euc4FstCLM (𝓝 (0 : Euc4)) (𝓝 (0 : Euc 2)) := by simpa using euc4FstCLM.continuous.tendsto 0
    filter_upwards [ht_fst.eventually (Filter.eventually_and.mpr ⟨hEv1, hEv2⟩)] with x ⟨hx1, hx2⟩ hxsnd
    have hxs : euc4SndCLM x = 0 := hxsnd
    have hx_eq : x = euc2ProdToEuc4 (euc4FstCLM x, 0) := by
      ext k; fin_cases k
      · rfl
      · rfl
      · exact congrArg (fun v : Euc 2 => v 0) hxs
      · exact congrArg (fun v : Euc 2 => v 1) hxs
    change Ψ₂.toEquiv.symm (Ψ₁.toEquiv (f₀ (cdxAstraV3B_coordinateFlip 0 τ_u x))) = x
    rw [Ψ₂.toEquiv.symm_apply_eq, hx_eq, hx1, hflip0_ev]
    have hf_eq : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM x, 0)) = euc4FstCLM x := by ext k; fin_cases k <;> rfl
    have hs_eq : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM x, 0)) = 0 := by ext k; fin_cases k <;> rfl
    rw [hf_eq, hs_eq]
    have h1 := hΨ₁_01 (f₀ (euc2ProdToEuc4 (fl2X τ_u (euc4FstCLM x), 0)))
    ext k; fin_cases k
    · exact h1.1
    · exact h1.2
    · exact congrArg (fun v : Euc 2 => v 0) hx2
    · exact congrArg (fun v : Euc 2 => v 1) hx2
  have hg₂_bij : Function.Bijective (fderiv ℝ g₂ 0) := by
    have hfd1 : fderiv ℝ (f₀ ∘ cdxAstraV3B_coordinateFlip 0 τ_u) 0 =
        (fderiv ℝ f₀ 0).comp (cdxAstraV3B_coordinateFlip 0 τ_u).toContinuousLinearMap := by
      have h1 := ((hcf0.symm ▸ hf₀_cd).differentiableAt (by simp)).hasFDerivAt.comp (0 : Euc4)
        (cdxAstraV3B_coordinateFlip 0 τ_u).hasFDerivAt
      rw [hcf0] at h1; exact h1.fderiv
    have hd1 : Function.Bijective (fderiv ℝ (f₀ ∘ cdxAstraV3B_coordinateFlip 0 τ_u) 0) := by
      rw [hfd1]; exact hf₀_bij.comp (cdxAstraV3B_coordinateFlip 0 τ_u).bijective
    have hcomp_diff : DifferentiableAt ℝ (f₀ ∘ cdxAstraV3B_coordinateFlip 0 τ_u) 0 :=
      ((hcf0.symm ▸ hf₀_cd).differentiableAt (by simp)).comp 0 (cdxAstraV3B_coordinateFlip 0 τ_u).differentiableAt
    have hval0 : (f₀ ∘ cdxAstraV3B_coordinateFlip 0 τ_u) 0 = 0 := by change f₀ (cdxAstraV3B_coordinateFlip 0 τ_u 0) = 0; rw [hcf0, hf0]
    change Function.Bijective (fderiv ℝ (ψ12.toEquiv ∘ (f₀ ∘ cdxAstraV3B_coordinateFlip 0 τ_u)) 0)
    rw [fderiv_comp 0 (ψ12.contDiff_toFun.differentiable (by simp) _) hcomp_diff, hval0]
    exact (s1pf_euc4_diffeo_bij ψ12 0).comp hd1
  have hg₂_fd_inl (u : Euc 2) : fderiv ℝ g₂ 0 (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    let inlL : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
    have hinlL0 : inlL 0 = 0 := map_zero _
    have hEv : (g₂ ∘ inlL) =ᶠ[𝓝 (0 : Euc 2)] inlL := by
      have ht : Tendsto inlL (𝓝 0) (𝓝 0) := by simpa [hinlL0] using inlL.continuous.tendsto 0
      filter_upwards [ht.eventually hg₂_fix_core] with v hv
      exact hv (by ext k; fin_cases k <;> rfl)
    have h1 := fderiv_comp (0 : Euc 2) (hinlL0.symm ▸ hg₂_cd.differentiableAt (by simp)) inlL.differentiableAt
    rw [hEv.fderiv_eq, inlL.fderiv, hinlL0] at h1
    exact congrArg (fun L : Euc 2 →L[ℝ] Euc4 => L u) h1.symm
  let inr2 : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))
  let D_raw : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ g₂ 0).comp inr2)
  have hD_bij : Function.Bijective D_raw := by
    have hinj : Function.Injective D_raw := fun v₁ v₂ hv => by
      have hsub : euc4SndCLM (fderiv ℝ g₂ 0 (euc2ProdToEuc4 (0, v₁ - v₂))) = 0 := by
        have := congrArg (fun w => w - D_raw v₂) hv
        simp only [sub_self] at this; rwa [← map_sub] at this
      set u := euc4FstCLM (fderiv ℝ g₂ 0 (euc2ProdToEuc4 (0, v₁ - v₂)))
      have heq : fderiv ℝ g₂ 0 (euc2ProdToEuc4 (0, v₁ - v₂)) = fderiv ℝ g₂ 0 (euc2ProdToEuc4 (u, 0)) := by
        rw [hg₂_fd_inl u]; ext k; fin_cases k
        · rfl
        · rfl
        · exact congrArg (fun w : Euc 2 => w 0) hsub
        · exact congrArg (fun w : Euc 2 => w 1) hsub
      have h0 := hg₂_bij.1 heq
      exact sub_eq_zero.mp (by have := congrArg euc4SndCLM h0; simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hD_det_ne : D_raw.det ≠ 0 := (det_ne_zero_iff_bijective _).mpr hD_bij
  let σ_n : Bool := decide (¬ 0 < D_raw.det)
  let g₃ : Euc4 → Euc4 := fun x => g₂ (cdxAstraV3B_normalFlip σ_n x)
  have hnf0 : cdxAstraV3B_normalFlip σ_n 0 = 0 := map_zero _
  have hg₃_cd : ContDiffAt ℝ ∞ g₃ 0 := (hnf0.symm ▸ hg₂_cd).comp 0 (cdxAstraV3B_normalFlip σ_n).contDiff.contDiffAt
  have hg₃_0 : g₃ 0 = 0 := by dsimp only [g₃]; rw [hnf0, hg₂_0]
  have hnf_ev (x : Euc4) (k : Fin 4) : (cdxAstraV3B_normalFlip σ_n x) k = if σ_n ∧ k = 3 then -x k else x k := by
    cases hσ : σ_n
    · simp [cdxAstraV3B_normalFlip, cdxAstraV3B_coordinateFlip]
    · change (flipCoord4 3 x) k = _; rw [hflipCoord]; simp
  have hg₃_fix_core : ∀ᶠ x in 𝓝 (0 : Euc4), x ∈ LinearMap.ker euc4SndCLM.toLinearMap → g₃ x = x := by
    have ht : Tendsto (cdxAstraV3B_normalFlip σ_n) (𝓝 0) (𝓝 0) := by simpa [hnf0] using (cdxAstraV3B_normalFlip σ_n).continuous.tendsto 0
    filter_upwards [ht.eventually hg₂_fix_core] with x hx hxsnd
    have hfx : cdxAstraV3B_normalFlip σ_n x = x := by
      have h3 : x 3 = 0 := congrArg (fun v : Euc 2 => v 1) (show euc4SndCLM x = 0 from hxsnd)
      ext k; rw [hnf_ev]; fin_cases k <;> simp [h3]
    dsimp only [g₃]; have h1 : cdxAstraV3B_normalFlip σ_n x ∈ LinearMap.ker euc4SndCLM.toLinearMap := by rwa [hfx]
    exact (hx h1).trans hfx
  let B₃ : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ g₃ 0).comp inr2)
  let D₃ : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ g₃ 0).comp inr2)
  have hfd3 : fderiv ℝ g₃ 0 = (fderiv ℝ g₂ 0).comp (cdxAstraV3B_normalFlip σ_n).toContinuousLinearMap := by
    have h1 : HasFDerivAt (g₂ ∘ cdxAstraV3B_normalFlip σ_n)
        ((fderiv ℝ g₂ 0).comp (cdxAstraV3B_normalFlip σ_n).toContinuousLinearMap) 0 := by
      have := ((hnf0.symm ▸ hg₂_cd).differentiableAt (by simp)).hasFDerivAt.comp (0 : Euc4)
        (cdxAstraV3B_normalFlip σ_n).hasFDerivAt
      rwa [hnf0] at this
    exact h1.fderiv
  have hD₃_det : 0 < D₃.det := by
    let flY_M : Euc 2 →ₗ[ℝ] Euc 2 := Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis !![(1 : ℝ), 0; 0, -1]
    have hflY_M_ev (v : Euc 2) : flY_M v = WithLp.toLp 2 ![v 0, -v 1] := by
      have hs (j k : Fin 2) : ((LinearIsometryEquiv.refl ℝ (Euc 2)).symm (EuclideanSpace.single j (1 : ℝ))).ofLp k =
          if k = j then 1 else 0 := by
        change (Pi.single (M := fun _ : Fin 2 => ℝ) j (1 : ℝ)) k = _; simp [Pi.single_apply]
      ext i; fin_cases i <;> simp [flY_M, Matrix.toLin_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.basisFun, Fin.sum_univ_two, hs]
    let flY : Bool → Euc 2 ≃L[ℝ] Euc 2 := fun b =>
      if b then (LinearEquiv.ofLinearMap flY_M flY_M
        (by ext v i; change (flY_M (flY_M v)) i = v i; rw [hflY_M_ev, hflY_M_ev]; fin_cases i <;> simp)
        (by ext v i; change (flY_M (flY_M v)) i = v i; rw [hflY_M_ev, hflY_M_ev]; fin_cases i <;> simp)).toContinuousLinearEquiv
      else ContinuousLinearEquiv.refl ℝ (Euc 2)
    have hflY_det : (flY σ_n : Euc 2 →L[ℝ] Euc 2).det = if σ_n then -1 else 1 := by
      cases σ_n
      · change LinearMap.det (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2) = 1; exact LinearMap.det_id
      · change LinearMap.det flY_M = -1
        dsimp only [flY_M]; rw [LinearMap.det_toLin, Matrix.det_fin_two]; norm_num
    have hD3_eq : D₃ = D_raw.comp (flY σ_n).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext; intro v
      simp only [D₃, D_raw, ContinuousLinearMap.comp_apply, hfd3]
      congr 2; ext k; change (cdxAstraV3B_normalFlip σ_n (inr2 v)) k = _; rw [hnf_ev]
      cases hσ : σ_n
      · fin_cases k <;> simp [flY, inr2]
      · fin_cases k
        · rfl
        · rfl
        · change v 0 = (flY_M v) 0; rw [hflY_M_ev]; rfl
        · change -v 1 = (flY_M v) 1; rw [hflY_M_ev]; rfl
    rw [hD3_eq]; change 0 < LinearMap.det (D_raw.toLinearMap.comp (flY σ_n : Euc 2 →L[ℝ] Euc 2).toLinearMap)
    rw [LinearMap.det_comp]; change 0 < D_raw.det * (flY σ_n : Euc 2 →L[ℝ] Euc 2).det
    rw [hflY_det]; dsimp only [σ_n]
    by_cases hp : 0 < D_raw.det
    · simp [hp]
    · simp only [hp, not_false_eq_true, decide_true, ↓reduceIte]
      have hneg := lt_of_le_of_ne (not_lt.mp hp) hD_det_ne; linarith
  obtain ⟨T3, hT3_cont, hT3_det, hT3_0, hT3_W, hT3_1⟩ := s1pf_blockUpper_clm_path B₃ D₃ hD₃_det
  have hg₃_fd : fderiv ℝ g₃ 0 = T3 1 := by
    have hfd3_inl (u : Euc 2) : fderiv ℝ g₃ 0 (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      rw [hfd3, ContinuousLinearMap.comp_apply]
      have hfix : (cdxAstraV3B_normalFlip σ_n).toContinuousLinearMap (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
        ext k; change (cdxAstraV3B_normalFlip σ_n (euc2ProdToEuc4 (u, 0))) k = _; rw [hnf_ev]
        fin_cases k <;> simp [euc2ProdToEuc4]
      rw [hfix, hg₂_fd_inl u]
    apply ContinuousLinearMap.ext; intro z; rw [hT3_1 z]
    have hdec : z = euc2ProdToEuc4 (euc4FstCLM z, 0) + euc2ProdToEuc4 (0, euc4SndCLM z) := by
      ext k; fin_cases k <;> simp [euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc4]
    have h2eq : euc2ProdToEuc4 (0, euc4SndCLM z) = inr2 (euc4SndCLM z) := rfl
    conv_lhs => rw [hdec]
    rw [map_add, hfd3_inl, h2eq]
    ext k; fin_cases k <;> simp [euc2ProdToEuc4, B₃, D₃, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
  refine ⟨τ_u, σ_n, ψ12, ?_, hψ12_0, ?_, ?_, ?_⟩
  · intro z hz; change Ψ₂.toEquiv.symm (Ψ₁.toEquiv z) = z
    rw [hΨ₁_out z hz]; exact Ψ₂.toEquiv.symm_apply_eq.mpr (hΨ₂_out z hz).symm
  · intro w hw0 hw1
    have hΨ2w : Ψ₂.toEquiv w = w := hΨ₂_W w (by ext k; fin_cases k; exact hw0; exact hw1)
    have h1 := hΨ₁_01 (ψ12.toEquiv.symm w)
    have hΨ1_eq : Ψ₁.toEquiv (ψ12.toEquiv.symm w) = w := by
      have : Ψ₂.toEquiv.symm (Ψ₁.toEquiv (ψ12.toEquiv.symm w)) = w := ψ12.toEquiv.apply_symm_apply w
      exact (Ψ₂.toEquiv.symm_apply_eq.mp this).trans hΨ2w
    rw [hΨ1_eq] at h1; exact ⟨h1.1.symm.trans hw0, h1.2.symm.trans hw1⟩
  · have ht_x : Tendsto (inl2 ∘ fl2X τ_u) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def, hfl0, hinl0] using (hinl_cd.continuous.comp (fl2X τ_u).continuous).tendsto 0
    filter_upwards [ht_x.eventually hg₂_fix_core] with u hu
    have hfl2 : cdxAstraV3B_coordinateFlip 0 τ_u (euc2ProdToEuc4 (fl2X τ_u u, 0)) = euc2ProdToEuc4 (u, 0) := by
      rw [hflip0_ev]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (fl2X τ_u u, 0)) = fl2X τ_u u := by ext k; fin_cases k <;> rfl
      have h2 : euc4SndCLM (euc2ProdToEuc4 (fl2X τ_u u, 0)) = 0 := by ext k; fin_cases k <;> rfl
      rw [h1, h2]; congr 1; apply Prod.ext
      · rw [hfl2X_ev, hfl2X_ev]; ext k; fin_cases k <;> (cases τ_u <;> simp)
      · rfl
    have hres := hu (show euc4SndCLM (euc2ProdToEuc4 (fl2X τ_u u, 0)) = 0 by ext k; fin_cases k <;> rfl)
    dsimp only [g₂, Function.comp_apply, inl2] at hres; rw [hfl2] at hres; rw [hres]; exact ⟨rfl, rfl⟩
  · intro R_3 hR30
    let fl3 : Euc4 → Euc4 := fun x => cdxAstraV3B_coordinateFlip 0 τ_u (cdxAstraV3B_normalFlip σ_n x)
    have hfl3_cd : ContDiff ℝ ∞ fl3 := (cdxAstraV3B_coordinateFlip 0 τ_u).contDiff.comp (cdxAstraV3B_normalFlip σ_n).contDiff
    have hfl3_0 : fl3 0 = 0 := by simp [fl3]
    let U₃ : Set Euc4 := fl3 ⁻¹' U
    have hU₃ : U₃ ∈ 𝓝 (0 : Euc4) := hfl3_cd.continuous.continuousAt.preimage_mem_nhds (hfl3_0.symm ▸ hU)
    have hg₃_on : ContDiffOn ℝ ∞ g₃ U₃ :=
      ψ12.contDiff_toFun.contDiffOn.comp (hf.comp hfl3_cd.contDiffOn (fun _ hx => hx)) (fun _ _ => Set.mem_univ _)
    obtain ⟨Ψ₃, hΨ₃_out, hΨ₃_W, hΨ₃_ev⟩ := s1pf_subspace_fixing_local_germ
      (LinearMap.ker euc4SndCLM.toLinearMap) hT3_cont hT3_det hT3_0 hT3_W
      hU₃ hg₃_on
      hg₃_0 hg₃_fd hg₃_fix_core hR30
    refine ⟨Ψ₃, hΨ₃_out, fun z hz2 hz3 => hΨ₃_W z (by ext k; fin_cases k; exact hz2; exact hz3), ?_⟩
    have ht_fl : Tendsto fl3 (𝓝 0) (𝓝 0) := by simpa [hfl3_0] using hfl3_cd.continuous.tendsto 0
    filter_upwards [ht_fl.eventually hΨ₃_ev] with x hx
    rw [Ψ₃.toEquiv.symm_apply_eq, hx]
    dsimp only [g₃, g₂, fl3]
    have hinv : cdxAstraV3B_coordinateFlip 0 τ_u (cdxAstraV3B_normalFlip σ_n
        (cdxAstraV3B_coordinateFlip 0 τ_u (cdxAstraV3B_normalFlip σ_n x))) = x := by
      have hcf_ev (y : Euc4) (k : Fin 4) : (cdxAstraV3B_coordinateFlip 0 τ_u y) k = if τ_u ∧ k = 0 then -y k else y k := by
        cases hτ : τ_u
        · simp [cdxAstraV3B_coordinateFlip]
        · change (flipCoord4 0 y) k = _; rw [hflipCoord]; simp
      ext k; rw [hcf_ev, hnf_ev, hcf_ev, hnf_ev]; fin_cases k <;> (cases τ_u <;> cases σ_n <;> simp)
    rw [hinv]

end Euc4SigmaPreservingGerm

#print axioms Poincare4DModern.Core.s1pf_euc4_sigmaPreserving_flat_diffeo

end Poincare4DModern.Core
