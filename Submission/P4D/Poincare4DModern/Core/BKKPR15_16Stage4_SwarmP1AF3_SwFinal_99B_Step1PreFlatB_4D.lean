/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreFlatA_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Slice B: `GL⁺(2, ℝ)` Block Lifts & `(z 0, z 1)`-Preserving Core Shear
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreFlatB_4D`)

Exports:
1. `s1pf_blockDiag_clm_path`: smooth `GL⁺` path fixing `ker euc4FstCLM` (`{z 0 = 0 ∧ z 1 = 0}`).
2. `s1pf_blockUpper_clm_path`: smooth `GL⁺` path fixing `ker euc4SndCLM` (`{z 2 = 0 ∧ z 3 = 0}`).
3. `s1pf_coreShear_flat`: `(z 0, z 1)`-preserving shear flattening `f₀ (u, 0)` onto `{z 2 = 0 ∧ z 3 = 0}`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Classical

section BlockPathsAndCoreShear

private def s1pfEuc2ToMatrix (L : Euc 2 →L[ℝ] Euc 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap

private def s1pfMatrixToEuc2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis M).toContinuousLinearMap

private lemma s1pfMatrixToEuc2_one : s1pfMatrixToEuc2 1 = ContinuousLinearMap.id ℝ (Euc 2) := by
  ext v : 1
  change Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 v = v
  rw [Matrix.toLin_one]; rfl

private lemma s1pfMatrixToEuc2_toMatrix (L : Euc 2 →L[ℝ] Euc 2) :
    s1pfMatrixToEuc2 (s1pfEuc2ToMatrix L) = L := by
  ext v : 1
  change Matrix.toLin _ _ (LinearMap.toMatrix _ _ L.toLinearMap) v = L v
  rw [Matrix.toLin_toMatrix]; rfl

theorem s1pf_blockDiag_clm_path (A : Euc 2 →L[ℝ] Euc 2) (hdet : 0 < A.det) :
    ∃ T : ℝ → Euc4 →L[ℝ] Euc4, Continuous T ∧ (∀ t, (T t).det ≠ 0) ∧
      T 0 = ContinuousLinearMap.id ℝ Euc4 ∧
      (∀ t, ∀ w ∈ LinearMap.ker euc4FstCLM.toLinearMap, T t w = w) ∧
      ∀ z : Euc4, T 1 z = euc2ProdToEuc4 (A (euc4FstCLM z), euc4SndCLM z) := by
  have hAdet : 0 < (s1pfEuc2ToMatrix A).det := by
    simpa [s1pfEuc2ToMatrix, LinearMap.det_toMatrix] using hdet
  obtain ⟨p, hp_cd, hp0, hp1, hp_det⟩ := exists_smooth_path_in_GL_pos (s1pfEuc2ToMatrix A) hAdet
  let inl : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
  let inr : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))
  let T (t : ℝ) : Euc4 →L[ℝ] Euc4 :=
    inl.comp ((s1pfMatrixToEuc2 (p t)).comp euc4FstCLM) + inr.comp euc4SndCLM
  have hT_ev (t : ℝ) (z : Euc4) : T t z = euc2ProdToEuc4 (s1pfMatrixToEuc2 (p t) (euc4FstCLM z), euc4SndCLM z) := by
    ext k; fin_cases k <;> simp [T, inl, inr, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM]
  have hT_cont : Continuous T := by
    let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let matL : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (Euc 2 →L[ℝ] Euc 2) :=
      { toFun := s1pfMatrixToEuc2
        map_add' := fun M N => by ext v : 1; change Matrix.toLin b2 b2 (M + N) v = _; rw [map_add]; rfl
        map_smul' := fun c M => by ext v : 1; change Matrix.toLin b2 b2 (c • M) v = _; rw [map_smul]; rfl }
    have hcontM : Continuous (fun t => s1pfMatrixToEuc2 (p t)) :=
      (LinearMap.continuous_of_finiteDimensional matL).comp
        (continuous_pi fun i => continuous_pi fun j => (hp_cd i j).continuous)
    exact ((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4 inl).continuous.comp
      (((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) (Euc 2)).flip euc4FstCLM).continuous.comp hcontM)).add continuous_const
  have hT_det (t : ℝ) : (T t).det ≠ 0 := by
    rw [det_ne_zero_iff_bijective]
    have hpt_bij : Function.Bijective (s1pfMatrixToEuc2 (p t)) := by
      rw [← det_ne_zero_iff_bijective]
      change LinearMap.det (Matrix.toLin _ _ (p t)) ≠ 0
      rw [LinearMap.det_toLin]; exact (hp_det t).ne'
    have hinj : Function.Injective (T t) := fun x y hxy => by
      rw [hT_ev, hT_ev] at hxy
      have h1 : s1pfMatrixToEuc2 (p t) (euc4FstCLM x) = s1pfMatrixToEuc2 (p t) (euc4FstCLM y) := by
        have := congrArg euc4FstCLM hxy; simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have h2 : euc4SndCLM x = euc4SndCLM y := by
        have := congrArg euc4SndCLM hxy; simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hf := hpt_bij.1 h1
      ext k; fin_cases k
      · exact congrArg (fun v : Euc 2 => v 0) hf
      · exact congrArg (fun v : Euc 2 => v 1) hf
      · exact congrArg (fun v : Euc 2 => v 0) h2
      · exact congrArg (fun v : Euc 2 => v 1) h2
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨T, hT_cont, hT_det, ?_, ?_, ?_⟩
  · ext z; rw [hT_ev 0 z, hp0 0 le_rfl, s1pfMatrixToEuc2_one]; simp [euc4FstCLM, euc4SndCLM]
  · intro t w hw; rw [hT_ev t w, show euc4FstCLM w = 0 from hw, map_zero]
    ext k; fin_cases k
    · exact congrArg (fun v : Euc 2 => v 0) (show euc4FstCLM w = 0 from hw).symm
    · exact congrArg (fun v : Euc 2 => v 1) (show euc4FstCLM w = 0 from hw).symm
    · rfl
    · rfl
  · intro z; rw [hT_ev 1 z, hp1 1 le_rfl, s1pfMatrixToEuc2_toMatrix]

theorem s1pf_blockUpper_clm_path (B D : Euc 2 →L[ℝ] Euc 2) (hdet : 0 < D.det) :
    ∃ T : ℝ → Euc4 →L[ℝ] Euc4, Continuous T ∧ (∀ t, (T t).det ≠ 0) ∧
      T 0 = ContinuousLinearMap.id ℝ Euc4 ∧
      (∀ t, ∀ w ∈ LinearMap.ker euc4SndCLM.toLinearMap, T t w = w) ∧
      ∀ z : Euc4, T 1 z = euc2ProdToEuc4 (euc4FstCLM z + B (euc4SndCLM z), D (euc4SndCLM z)) := by
  have hDdet : 0 < (s1pfEuc2ToMatrix D).det := by
    simpa [s1pfEuc2ToMatrix, LinearMap.det_toMatrix] using hdet
  obtain ⟨p, hp_cd, hp0, hp1, hp_det⟩ := exists_smooth_path_in_GL_pos (s1pfEuc2ToMatrix D) hDdet
  let inl : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
  let inr : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))
  let T (t : ℝ) : Euc4 →L[ℝ] Euc4 :=
    inl.comp euc4FstCLM + t • (inl.comp (B.comp euc4SndCLM)) + inr.comp ((s1pfMatrixToEuc2 (p t)).comp euc4SndCLM)
  have hT_ev (t : ℝ) (z : Euc4) :
      T t z = euc2ProdToEuc4 (euc4FstCLM z + t • B (euc4SndCLM z), s1pfMatrixToEuc2 (p t) (euc4SndCLM z)) := by
    ext k; fin_cases k <;> simp [T, inl, inr, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM]
  have hT_cont : Continuous T := by
    let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let matL : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (Euc 2 →L[ℝ] Euc 2) :=
      { toFun := s1pfMatrixToEuc2
        map_add' := fun M N => by ext v : 1; change Matrix.toLin b2 b2 (M + N) v = _; rw [map_add]; rfl
        map_smul' := fun c M => by ext v : 1; change Matrix.toLin b2 b2 (c • M) v = _; rw [map_smul]; rfl }
    have hcontM : Continuous (fun t => s1pfMatrixToEuc2 (p t)) :=
      (LinearMap.continuous_of_finiteDimensional matL).comp
        (continuous_pi fun i => continuous_pi fun j => (hp_cd i j).continuous)
    exact (continuous_const.add (continuous_id.smul continuous_const)).add
      ((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4 inr).continuous.comp
        (((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) (Euc 2)).flip euc4SndCLM).continuous.comp hcontM))
  have hT_det (t : ℝ) : (T t).det ≠ 0 := by
    rw [det_ne_zero_iff_bijective]
    have hpt_bij : Function.Bijective (s1pfMatrixToEuc2 (p t)) := by
      rw [← det_ne_zero_iff_bijective]
      change LinearMap.det (Matrix.toLin _ _ (p t)) ≠ 0
      rw [LinearMap.det_toLin]; exact (hp_det t).ne'
    have hinj : Function.Injective (T t) := fun x y hxy => by
      rw [hT_ev, hT_ev] at hxy
      have h2' : s1pfMatrixToEuc2 (p t) (euc4SndCLM x) = s1pfMatrixToEuc2 (p t) (euc4SndCLM y) := by
        have := congrArg euc4SndCLM hxy; simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hs := hpt_bij.1 h2'
      have h1' : euc4FstCLM x + t • B (euc4SndCLM x) = euc4FstCLM y + t • B (euc4SndCLM y) := by
        have := congrArg euc4FstCLM hxy; simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [hs] at h1'; have hf := add_right_cancel h1'
      ext k; fin_cases k
      · exact congrArg (fun v : Euc 2 => v 0) hf
      · exact congrArg (fun v : Euc 2 => v 1) hf
      · exact congrArg (fun v : Euc 2 => v 0) hs
      · exact congrArg (fun v : Euc 2 => v 1) hs
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨T, hT_cont, hT_det, ?_, ?_, ?_⟩
  · ext z; rw [hT_ev 0 z, zero_smul, add_zero, hp0 0 le_rfl, s1pfMatrixToEuc2_one]; simp [euc4FstCLM, euc4SndCLM]
  · intro t w hw; rw [hT_ev t w, show euc4SndCLM w = 0 from hw, map_zero, smul_zero, add_zero, map_zero]
    ext k; fin_cases k
    · rfl
    · rfl
    · exact congrArg (fun v : Euc 2 => v 0) (show euc4SndCLM w = 0 from hw).symm
    · exact congrArg (fun v : Euc 2 => v 1) (show euc4SndCLM w = 0 from hw).symm
  · intro z; rw [hT_ev 1 z, one_smul, hp1 1 le_rfl, s1pfMatrixToEuc2_toMatrix]

theorem s1pf_coreShear_flat
    {f₀ : Euc4 → Euc4} {U : Set Euc4} (hU : U ∈ 𝓝 (0 : Euc4))
    (hf : ContDiffOn ℝ ∞ f₀ U) (hf0 : f₀ 0 = 0)
    (hTu_bij : Function.Bijective (fderiv ℝ (fun u : Euc 2 => euc4FstCLM (f₀ (euc2ProdToEuc4 (u, 0)))) 0))
    {R : ℝ} (hR : 0 < R) :
    ∃ Ψ₁ : SmoothEucDiffeo 4,
      (∀ z : Euc4, R ≤ ‖z‖ → Ψ₁.toEquiv z = z) ∧
      (∀ z : Euc4, Ψ₁.toEquiv z 0 = z 0 ∧ Ψ₁.toEquiv z 1 = z 1) ∧
      (∀ᶠ u in 𝓝 (0 : Euc 2), euc4SndCLM (Ψ₁.toEquiv (f₀ (euc2ProdToEuc4 (u, 0)))) = 0) := by
  let inl2 : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (u, 0)
  have hinl_cd : ContDiff ℝ ∞ inl2 := euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hinl0 : inl2 0 = 0 := by ext k; fin_cases k <;> rfl
  let T_u : Euc 2 → Euc 2 := fun u => euc4FstCLM (f₀ (inl2 u))
  have hTu_cd : ContDiffAt ℝ ∞ T_u 0 :=
    euc4FstCLM.contDiff.contDiffAt.comp 0
      ((hinl0.symm ▸ hf.contDiffAt hU).comp (0 : Euc 2) hinl_cd.contDiffAt)
  have hTu0 : T_u 0 = 0 := by simp [T_u, hinl0, hf0]
  let L_u : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ T_u 0).toLinearMap hTu_bij).toContinuousLinearEquiv
  have hfd_Tu : HasFDerivAt T_u (L_u : Euc 2 →L[ℝ] Euc 2) 0 := by
    have : (L_u : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ T_u 0 := ContinuousLinearMap.ext fun _ => rfl
    rw [this]; exact (hTu_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hTu_cd.toOpenPartialHomeomorph T_u hfd_Tu (by simp)
  have h0_ph : (0 : Euc 2) ∈ ph.source := hTu_cd.mem_toOpenPartialHomeomorph_source hfd_Tu (by simp)
  have hph_inv_cd : ContDiffAt ℝ ∞ ph.symm 0 := by
    have h1 := hTu_cd.to_localInverse hfd_Tu (by simp)
    change ContDiffAt ℝ ∞ ph.symm (T_u 0) at h1; rwa [hTu0] at h1
  have hph_inv0 : ph.symm 0 = 0 := by
    have h1 := ph.left_inv h0_ph; simpa [show ph 0 = 0 from hTu0] using h1
  let h_gr : Euc 2 → Euc 2 := fun y => euc4SndCLM (f₀ (inl2 (ph.symm y)))
  have hcomp0 : inl2 (ph.symm 0) = 0 := by rw [hph_inv0, hinl0]
  have hhgr_cd : ContDiffAt ℝ ∞ h_gr 0 :=
    euc4SndCLM.contDiff.contDiffAt.comp (0 : Euc 2)
      ((hcomp0.symm ▸ hf.contDiffAt hU).comp (0 : Euc 2)
        ((hinl_cd.contDiffAt (x := ph.symm 0)).comp (0 : Euc 2) hph_inv_cd))
  have hhgr0 : h_gr 0 = 0 := by dsimp only [h_gr]; rw [hcomp0, hf0, map_zero]
  let r_s : ℝ := R / 4
  have hrs0 : 0 < r_s := by positivity
  let W_u : Set (Euc 2) := inl2 ⁻¹' interior U
  have hWu_open : IsOpen W_u := isOpen_interior.preimage hinl_cd.continuous
  have h0_Wu : (0 : Euc 2) ∈ W_u := by
    change inl2 0 ∈ interior U; rw [hinl0]; exact mem_interior_iff_mem_nhds.mpr hU
  have hTu_on : ContDiffOn ℝ ∞ T_u W_u :=
    euc4FstCLM.contDiff.contDiffOn.comp
      (hf.comp hinl_cd.contDiffOn (fun u hu => interior_subset hu)) (fun _ _ => Set.mem_univ _)
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let detT (u : Euc 2) : ℝ :=
    (fderiv ℝ T_u u e0) 0 * (fderiv ℝ T_u u e1) 1 - (fderiv ℝ T_u u e0) 1 * (fderiv ℝ T_u u e1) 0
  have hdet_cont : ContinuousOn detT W_u := by
    have hfd_c := (hTu_on.fderiv_of_isOpen hWu_open (m := 0) (by simp)).continuousOn
    have hE (v : Euc 2) (i : Fin 2) : ContinuousOn (fun u : Euc 2 => (fderiv ℝ T_u u v) i) W_u :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((ContinuousLinearMap.apply ℝ (Euc 2) v).continuous)).comp_continuousOn hfd_c
    exact ((hE e0 0).mul (hE e1 1)).sub ((hE e0 1).mul (hE e1 0))
  have hdet0_ne : detT 0 ≠ 0 := by
    intro h0; set v0 := fderiv ℝ T_u 0 e0; set v1 := fderiv ℝ T_u 0 e1
    by_cases hv : v0 = 0
    · have h1 := hTu_bij.1 (hv.trans (map_zero _).symm)
      have h2 := congrArg (fun x : Euc 2 => x 0) h1; simp [e0, EuclideanSpace.single] at h2
    · have hdep : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • v0 + b • v1 = 0 := by
        by_cases h00 : v0 0 = 0
        · refine ⟨-(v1 1), v0 1, Or.inr (fun h01 => hv (by ext k; fin_cases k <;> assumption)), ?_⟩
          ext k; fin_cases k
          · change -(v1 1) * v0 0 + v0 1 * v1 0 = 0; dsimp only [detT] at h0; rw [h00] at h0 ⊢; linarith
          · change -(v1 1) * v0 1 + v0 1 * v1 1 = 0; ring
        · refine ⟨-(v1 0), v0 0, Or.inr h00, ?_⟩
          ext k; fin_cases k
          · change -(v1 0) * v0 0 + v0 0 * v1 0 = 0; ring
          · change -(v1 0) * v0 1 + v0 0 * v1 1 = 0; dsimp only [detT] at h0; linarith
      rcases hdep with ⟨a, b, hab, hlin⟩
      have hzero := hTu_bij.1 (show fderiv ℝ T_u 0 (a • e0 + b • e1) = fderiv ℝ T_u 0 0 by
        rw [map_add, map_smul, map_smul, map_zero]; exact hlin)
      rcases hab with ha | hb
      · exact ha (by simpa [e0, e1, EuclideanSpace.single] using congrArg (fun x : Euc 2 => x 0) hzero)
      · exact hb (by simpa [e0, e1, EuclideanSpace.single] using congrArg (fun x : Euc 2 => x 1) hzero)
  let W₁ : Set (Euc 2) := (ph.source ∩ W_u) ∩ {u ∈ W_u | detT u ≠ 0}
  have hW1_open : IsOpen W₁ :=
    (ph.open_source.inter hWu_open).inter (hdet_cont.isOpen_inter_preimage hWu_open isOpen_ne)
  have hT_open : IsOpen (ph.target ∩ ph.symm ⁻¹' W₁) :=
    ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hW1_open
  obtain ⟨r_cd, hrcd0, hrcd_sub⟩ := Metric.isOpen_iff.mp hT_open 0
    ⟨hTu0 ▸ ph.map_source h0_ph, by change ph.symm 0 ∈ W₁; rw [hph_inv0]; exact ⟨⟨h0_ph, h0_Wu⟩, h0_Wu, hdet0_ne⟩⟩
  have hhgr_on : ∀ ⦃y : Euc 2⦄, dist y 0 < r_cd → ContDiffAt ℝ ∞ h_gr y := by
    intro y hy; obtain ⟨hy_t, ⟨_, hu_Wu⟩, _, hdet_u⟩ := hrcd_sub (Metric.mem_ball.mpr hy)
    set u := ph.symm y
    have hTu_u_bij : Function.Bijective (fderiv ℝ T_u u) := by
      have hinj : Function.Injective (fderiv ℝ T_u u) := (injective_iff_map_eq_zero _).mpr fun v hv => by
        have hd : v = v 0 • e0 + v 1 • e1 := by ext k; fin_cases k <;> simp [e0, e1, EuclideanSpace.single]
        rw [hd, map_add, map_smul, map_smul] at hv
        have h0c := congrArg (fun x : Euc 2 => x 0) hv; have h1c := congrArg (fun x : Euc 2 => x 1) hv
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0c h1c
        have hv0 : v 0 = 0 := (mul_eq_zero.mp (show detT u * v 0 = 0 by
          dsimp only [detT]; linear_combination (fderiv ℝ T_u u e1) 1 * h0c - (fderiv ℝ T_u u e1) 0 * h1c)).resolve_left hdet_u
        have hv1 : v 1 = 0 := (mul_eq_zero.mp (show detT u * v 1 = 0 by
          dsimp only [detT]; linear_combination (fderiv ℝ T_u u e0) 0 * h1c - (fderiv ℝ T_u u e0) 1 * h0c)).resolve_left hdet_u
        ext k; fin_cases k <;> assumption
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hTu_u_cd : ContDiffAt ℝ ∞ T_u u := hTu_on.contDiffAt (hWu_open.mem_nhds hu_Wu)
    let L_x : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ T_u u).toLinearMap hTu_u_bij).toContinuousLinearEquiv
    have hsf : HasStrictFDerivAt T_u (L_x : Euc 2 →L[ℝ] Euc 2) u := by
      have hLe : (L_x : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ T_u u := by ext v; rfl
      rw [hLe]; exact (hTu_u_cd.hasStrictFDerivAt_fderiv (by simp))
    let loc := hsf.toOpenPartialHomeomorph T_u
    have hloc_cd : ContDiffAt ℝ ∞ loc.symm (T_u u) := hTu_u_cd.to_localInverse hsf.hasFDerivAt (by simp)
    have hTu_u_eq : T_u u = y := ph.right_inv hy_t
    have hloc_ev : ph.symm =ᶠ[𝓝 y] loc.symm := by
      have hsrc_loc : u ∈ loc.source := hsf.mem_toOpenPartialHomeomorph_source
      have hU_ev : (loc.target ∩ loc.symm ⁻¹' ph.source) ∈ 𝓝 y := by
        rw [← hTu_u_eq]
        exact (loc.continuousOn_symm.isOpen_inter_preimage loc.open_target ph.open_source).mem_nhds
          ⟨loc.map_source hsrc_loc, by change loc.symm (loc u) ∈ ph.source; rwa [loc.left_inv hsrc_loc]⟩
      filter_upwards [hU_ev] with w ⟨hw_t, hw_ps⟩
      have hpl : ph (loc.symm w) = w := (congrFun (hTu_cd.toOpenPartialHomeomorph_coe hfd_Tu (by simp)) _).trans
        ((congrFun hsf.toOpenPartialHomeomorph_coe _).symm.trans (loc.right_inv hw_t))
      calc ph.symm w = ph.symm (ph (loc.symm w)) := congrArg ph.symm hpl.symm
        _ = loc.symm w := ph.left_inv hw_ps
    have hph_y_cd : ContDiffAt ℝ ∞ ph.symm y := (hTu_u_eq ▸ hloc_cd).congr_of_eventuallyEq hloc_ev
    have hf_u_cd : ContDiffAt ℝ ∞ f₀ (inl2 u) := hf.contDiffAt (mem_interior_iff_mem_nhds.mp hu_Wu)
    exact euc4SndCLM.contDiff.contDiffAt.comp y (hf_u_cd.comp y (hinl_cd.contDiffAt.comp y hph_y_cd))
  obtain ⟨r_sm, hrsm0, hsm_bd⟩ := Metric.continuousAt_iff.mp hhgr_cd.continuousAt (r_s / 8) (by positivity)
  let r_y : ℝ := min (r_s / 4) (min (r_cd / 4) (r_sm / 4))
  have hry0 : 0 < r_y := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hry_s : r_y ≤ r_s / 4 := min_le_left _ _
  have hry_cd : 2 * r_y < r_cd := by have : r_y ≤ r_cd / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hry_sm : 2 * r_y < r_sm := by have : r_y ≤ r_sm / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith
  let p₁ : Euc4 → ℝ := fun z => swBBPushPlateau1D ((r_y / 2) ^ 2) (r_y ^ 2) ((z 0) ^ 2 + (z 1) ^ 2)
  have hp₁_cd : ContDiff ℝ ∞ p₁ :=
    (swBBPushPlateau1D_contDiff _ _).comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2))
  have hp₁_zero (z : Euc4) (hz : r_y ≤ ‖euc4FstCLM z‖) : p₁ z = 0 := by
    have hsq : (z 0) ^ 2 + (z 1) ^ 2 = ‖euc4FstCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    dsimp only [p₁]; rw [hsq]
    exact swBBPushPlateau1D_zero_of_ge (by positivity) (by nlinarith)
      (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (euc4FstCLM z)])
  have hp₁_one (z : Euc4) (hz : ‖euc4FstCLM z‖ ≤ r_y / 2) : p₁ z = 1 := by
    have hsq : (z 0) ^ 2 + (z 1) ^ 2 = ‖euc4FstCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    dsimp only [p₁]; rw [hsq]
    exact swBBPushPlateau1D_one_of_le (by positivity) (by nlinarith)
      (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (euc4FstCLM z)])
  let mkChi (j : Fin 2) : Euc4 → ℝ := fun z =>
    (4 / r_s) * p₁ z * (-(h_gr (euc4FstCLM z) j)) *
      swBBPushPlateau1D (r_s / 2) r_s (if j = 0 then z 3 else z 2)
  have hmkChi_cd (j : Fin 2) : ContDiff ℝ ∞ (mkChi j) := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : ‖euc4FstCLM z‖ < 2 * r_y
    · have hh : ContDiffAt ℝ ∞ (fun w : Euc4 => h_gr (euc4FstCLM w) j) z :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp _
          (hhgr_on (by rw [dist_zero_right]; linarith))).comp z euc4FstCLM.contDiff.contDiffAt
      have hpl : ContDiffAt ℝ ∞ (fun w : Euc4 => swBBPushPlateau1D (r_s / 2) r_s (if j = 0 then w 3 else w 2)) z := by
        fin_cases j
        · exact ((swBBPushPlateau1D_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).contDiffAt
        · exact ((swBBPushPlateau1D_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff).contDiffAt
      exact ((contDiffAt_const.mul hp₁_cd.contDiffAt).mul hh.neg).mul hpl
    · have hev : mkChi j =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
          (show r_y < ‖euc4FstCLM z‖ by linarith [not_lt.mp hz])] with w hw
        simp [mkChi, hp₁_zero w hw.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hmkChi_bd (j : Fin 2) (z : Euc4) : |mkChi j z| ≤ 1 := by
    by_cases hz : ‖euc4FstCLM z‖ < r_y
    · have hbd : ‖h_gr (euc4FstCLM z)‖ < r_s / 8 := by
        have := hsm_bd (by rw [dist_zero_right]; linarith [hry_sm, hry0]); rwa [hhgr0, dist_zero_right] at this
      have hjb : |h_gr (euc4FstCLM z) j| ≤ r_s / 8 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (h_gr (euc4FstCLM z)) j).trans hbd.le
      have hp1b := swBBPushPlateau1D_bounds ((r_y / 2) ^ 2) (r_y ^ 2) ((z 0) ^ 2 + (z 1) ^ 2)
      have hplb := swBBPushPlateau1D_bounds (r_s / 2) r_s (if j = 0 then z 3 else z 2)
      dsimp only [mkChi]
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 / r_s),
        abs_of_nonneg hp1b.1, abs_of_nonneg hplb.1]
      have h4 : (4 / r_s) * (r_s / 8) = 1 / 2 := by field_simp [hrs0.ne']; ring
      have h1 : (4 / r_s) * p₁ z * |h_gr (euc4FstCLM z) j| ≤ 1 / 2 := by
        have h2 : (4 / r_s) * p₁ z ≤ 4 / r_s := by nlinarith [hp1b.2, hrs0]
        calc (4 / r_s) * p₁ z * |h_gr (euc4FstCLM z) j|
            ≤ (4 / r_s) * (r_s / 8) := mul_le_mul h2 hjb (abs_nonneg _) (by positivity)
          _ = 1 / 2 := h4
      nlinarith [hplb.1, hplb.2, mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 / r_s) hp1b.1) (abs_nonneg (h_gr (euc4FstCLM z) j))]
    · simp [mkChi, hp₁_zero z (not_lt.mp hz)]
  have hmkChi_ind2 (z : Euc4) (t : ℝ) : mkChi 0 (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = mkChi 0 z := by
    have hf1 : euc4FstCLM (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = euc4FstCLM z := by
      ext k; fin_cases k <;> simp [euc4FstCLM, euc4ToEuc2Prod, EuclideanSpace.single]
    simp [mkChi, p₁, hf1, EuclideanSpace.single]
  have hmkChi_ind3 (z : Euc4) (t : ℝ) : mkChi 1 (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = mkChi 1 z := by
    have hf1 : euc4FstCLM (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = euc4FstCLM z := by
      ext k; fin_cases k <;> simp [euc4FstCLM, euc4ToEuc2Prod, EuclideanSpace.single]
    simp [mkChi, p₁, hf1, EuclideanSpace.single]
  obtain ⟨Φ₂, hΦ₂_cd, hΦ₂_symm, hΦ₂_keep, hΦ₂_fix, hΦ₂_lin⟩ :=
    swBBPush_kStep_coordShift4D (2 : Fin 4) (hmkChi_cd 0) hmkChi_ind2 (hmkChi_bd 0)
      (a := r_s / 2) (b := r_s) (by positivity) (by linarith) (r_s / 4)
  obtain ⟨Φ₃, hΦ₃_cd, hΦ₃_symm, hΦ₃_keep, hΦ₃_fix, hΦ₃_lin⟩ :=
    swBBPush_kStep_coordShift4D (3 : Fin 4) (hmkChi_cd 1) hmkChi_ind3 (hmkChi_bd 1)
      (a := r_s / 2) (b := r_s) (by positivity) (by linarith) (r_s / 4)
  let Ψ₁ : SmoothEucDiffeo 4 := ⟨(Φ₂.trans Φ₃).toEquiv, hΦ₃_cd.comp hΦ₂_cd, hΦ₂_symm.comp hΦ₃_symm⟩
  have hkeep01 (z : Euc4) : Ψ₁.toEquiv z 0 = z 0 ∧ Ψ₁.toEquiv z 1 = z 1 :=
    ⟨by change Φ₃ (Φ₂ z) 0 = z 0; rw [hΦ₃_keep _ 0 (by decide), hΦ₂_keep _ 0 (by decide)],
     by change Φ₃ (Φ₂ z) 1 = z 1; rw [hΦ₃_keep _ 1 (by decide), hΦ₂_keep _ 1 (by decide)]⟩
  have hout (z : Euc4) (hz : R ≤ ‖z‖) : Ψ₁.toEquiv z = z := by
    have hcase : r_y ≤ ‖euc4FstCLM z‖ ∨ r_s ≤ |z 2| ∨ r_s ≤ |z 3| := by
      by_contra h; push Not at h
      have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      have h2s : (z 2) ^ 2 ≤ r_s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), h.2.1]
      have h3s : (z 3) ^ 2 ≤ r_s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), h.2.2]
      have hfs : ‖euc4FstCLM z‖ ^ 2 ≤ r_s ^ 2 := by nlinarith [norm_nonneg (euc4FstCLM z), h.1, hry_s]
      dsimp only [r_s] at h2s h3s hfs; nlinarith [norm_nonneg z]
    have h2f : Φ₂ z = z := by
      apply (hΦ₂_fix z _).1
      rcases hcase with hf1 | h2 | h3
      · left; simp [mkChi, hp₁_zero z hf1]
      · right; exact h2
      · left; simp [mkChi, swBBPushPlateau1D_zero_of_ge (by positivity) (by linarith : r_s / 2 < r_s) h3]
    have h3f : Φ₃ z = z := by
      apply (hΦ₃_fix z _).1
      rcases hcase with hf1 | h2 | h3
      · left; simp [mkChi, hp₁_zero z hf1]
      · left; simp [mkChi, swBBPushPlateau1D_zero_of_ge (by positivity) (by linarith : r_s / 2 < r_s) h2]
      · right; exact h3
    change Φ₃ (Φ₂ z) = z; rw [h2f, h3f]
  refine ⟨Ψ₁, hout, hkeep01, ?_⟩
  have hcont_f : ContinuousAt (fun u : Euc 2 => f₀ (inl2 u)) 0 :=
    (hinl0.symm ▸ hf.continuousOn.continuousAt hU).comp hinl_cd.continuous.continuousAt
  have hf_zero : f₀ (inl2 0) = 0 := by rw [hinl0, hf0]
  have hEv_u : ∀ᶠ u in 𝓝 (0 : Euc 2), u ∈ ph.source ∧ ‖f₀ (inl2 u)‖ < r_y / 2 :=
    Filter.eventually_and.mpr ⟨ph.open_source.mem_nhds h0_ph,
      hcont_f.norm.preimage_mem_nhds ((isOpen_lt continuous_id continuous_const).mem_nhds
        (by simp [hf_zero, half_pos hry0]))⟩
  filter_upwards [hEv_u] with u ⟨hu_ph, hfn⟩
  set z := f₀ (inl2 u)
  have hzf : ‖euc4FstCLM z‖ ≤ r_y / 2 := by
    have hle : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
      have hsq : ‖euc4FstCLM z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
        simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
      nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg z]
    exact hle.trans hfn.le
  have hz2 : |z 2| ≤ r_y / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z 2).trans hfn.le
  have hz3 : |z 3| ≤ r_y / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z 3).trans hfn.le
  have hhgr_eq : h_gr (euc4FstCLM z) = euc4SndCLM z := by
    dsimp only [h_gr]
    have hphl : ph.symm (euc4FstCLM z) = u := ph.left_inv hu_ph
    rw [hphl]
  have hchi0 : mkChi 0 z = -(4 / r_s) * z 2 := by
    dsimp only [mkChi]; simp only [↓reduceIte, hp₁_one z hzf, mul_one, hhgr_eq]
    rw [swBBPushPlateau1D_one_of_le (by positivity) (by linarith) (hz3.trans (by linarith [hry_s]))]
    change (4 / r_s) * -(z 2) * 1 = _; ring
  have hΦ2_z : Φ₂ z = z + (-(z 2)) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
    have hzero2 : z 2 + r_s / 4 * (-(4 / r_s) * z 2) = 0 := by field_simp [hrs0.ne']; ring
    have hl := hΦ₂_lin z (hz2.trans (by linarith [hry_s])) (by rw [hchi0, hzero2, abs_zero]; positivity)
    rw [hl, hchi0]; congr 1; field_simp [hrs0.ne']
  have hz2_0 : Φ₂ z 2 = 0 := by rw [hΦ2_z]; simp [EuclideanSpace.single]
  have hz3_eq : Φ₂ z 3 = z 3 := hΦ₂_keep z 3 (by decide)
  have hf_eq : euc4FstCLM (Φ₂ z) = euc4FstCLM z := by
    ext k; fin_cases k
    · exact hΦ₂_keep z 0 (by decide)
    · exact hΦ₂_keep z 1 (by decide)
  have hp1_Φ2 : p₁ (Φ₂ z) = 1 := hp₁_one (Φ₂ z) (by rw [hf_eq]; exact hzf)
  have hchi1 : mkChi 1 (Φ₂ z) = -(4 / r_s) * z 3 := by
    dsimp only [mkChi]
    rw [show (if (1 : Fin 2) = 0 then (Φ₂ z) 3 else (Φ₂ z) 2) = (Φ₂ z) 2 from rfl, hp1_Φ2, mul_one, hf_eq, hhgr_eq, hz2_0,
      swBBPushPlateau1D_one_of_le (by positivity) (by linarith) (by rw [abs_zero]; positivity)]
    change (4 / r_s) * -(z 3) * 1 = _; ring
  have hΦ3_z : Φ₃ (Φ₂ z) = Φ₂ z + (-(z 3)) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
    have hzero3 : z 3 + r_s / 4 * (-(4 / r_s) * z 3) = 0 := by field_simp [hrs0.ne']; ring
    have hl := hΦ₃_lin (Φ₂ z) (by rw [hz3_eq]; exact hz3.trans (by linarith [hry_s]))
      (by rw [hz3_eq, hchi1, hzero3, abs_zero]; positivity)
    rw [hl, hchi1]; congr 1; field_simp [hrs0.ne']
  ext k; fin_cases k
  · change Φ₃ (Φ₂ z) 2 = 0; rw [hΦ3_z]; simp [hz2_0, EuclideanSpace.single]
  · change Φ₃ (Φ₂ z) 3 = 0; rw [hΦ3_z]; simp [hz3_eq, EuclideanSpace.single]

end BlockPathsAndCoreShear

#print axioms Poincare4DModern.Core.s1pf_blockDiag_clm_path
#print axioms Poincare4DModern.Core.s1pf_blockUpper_clm_path
#print axioms Poincare4DModern.Core.s1pf_coreShear_flat

end Poincare4DModern.Core
