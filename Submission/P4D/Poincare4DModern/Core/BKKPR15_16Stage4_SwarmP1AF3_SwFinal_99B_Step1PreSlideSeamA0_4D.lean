/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreRouteA_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Seam Slice A0: Inner Cap Thickening & Entry Box
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA0_4D`)

Compact zero-`SwFinal_99B`-dependency helpers for `Step1PreSlideSeamA1/A2/A_4D`:
1. Coordinate / continuity / radial-squeeze helpers (`s1pss_fst_prod`, `s1pss_snd_prod`,
   `s1pss_rotAngle_add`, `s1pss_continuous_rotAngle2D`, `s1pss_continuous_tgReflX2D`,
   `s1pss_squeeze_diffeo`).
2. **`s1pss_innerThick_closed_openCover`**: closed 4D inner thickening `T_inner` disjoint from all
   Stage-1 tori, containing open neighborhoods `U_inner i` of `(G.C i).disc.core '' {‖u‖ ≤ r_turn i}`.
3. **`s1pss_entryBox_of_coreLift`**: derives `hEntry_w2` from `s1sg_cap_extMap_coreLift_and_neg_rDeriv`
   and the second radial squeeze `Ψ_sq2`.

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

section PreSlideSeamA0Helpers

lemma s1pss_fst_prod (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  ext k; fin_cases k <;> rfl

lemma s1pss_snd_prod (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  ext k; fin_cases k <;> rfl

lemma s1pss_rotAngle_add (a b : ℝ) (v : Euc 2) :
    rotAngle2D a (rotAngle2D b v) = rotAngle2D (a + b) v := by
  ext i; fin_cases i
  · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring
  · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring

lemma s1pss_continuous_rotAngle2D {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) (v : Euc 2) :
    Continuous (fun x => rotAngle2D (f x) v) := by
  let g : X → Fin 2 → ℝ := fun x => ![Real.cos (f x) * v 0 - Real.sin (f x) * v 1,
    Real.sin (f x) * v 0 + Real.cos (f x) * v 1]
  have hg : Continuous g := continuous_pi fun i => by
    fin_cases i
    · change Continuous fun x => Real.cos (f x) * v 0 - Real.sin (f x) * v 1
      exact ((Real.continuous_cos.comp hf).mul continuous_const).sub
        ((Real.continuous_sin.comp hf).mul continuous_const)
    · change Continuous fun x => Real.sin (f x) * v 0 + Real.cos (f x) * v 1
      exact ((Real.continuous_sin.comp hf).mul continuous_const).add
        ((Real.continuous_cos.comp hf).mul continuous_const)
  have hEq : (fun x => rotAngle2D (f x) v) = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ g := by
    funext x; ext i; fin_cases i <;> simp [rotAngle2D, g]
  rw [hEq]; exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hg

lemma s1pss_continuous_tgReflX2D : Continuous (tgReflX2D false) := by
  let g : Euc 2 → Fin 2 → ℝ := fun u => ![-u 0, u 1]
  have hg : Continuous g := continuous_pi fun i => by
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hEq : tgReflX2D false = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ g := by
    funext u; ext i; fin_cases i <;> simp [tgReflX2D, g]
  rw [hEq]; exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hg

lemma s1pss_squeeze_diffeo (ρ_sh : SmoothEucDiffeo 2) :
    ∃ Ψ : SmoothEucDiffeo 4,
      (∀ z : Euc4, Ψ.toEquiv z = euc2ProdToEuc4 (euc4FstCLM z, ρ_sh.toEquiv (euc4SndCLM z))) ∧
      (∀ z : Euc4, Ψ.toEquiv.symm z = euc2ProdToEuc4 (euc4FstCLM z, ρ_sh.toEquiv.symm (euc4SndCLM z))) := by
  let toF : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sh.toEquiv (euc4SndCLM z))
  let invF : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sh.toEquiv.symm (euc4SndCLM z))
  have hL : LeftInverse invF toF := fun z => by
    dsimp only [invF, toF]; rw [s1pss_fst_prod, s1pss_snd_prod, ρ_sh.toEquiv.symm_apply_apply]
    ext i; fin_cases i <;> rfl
  have hR : RightInverse invF toF := fun z => by
    dsimp only [invF, toF]; rw [s1pss_fst_prod, s1pss_snd_prod, ρ_sh.toEquiv.apply_symm_apply]
    ext i; fin_cases i <;> rfl
  refine ⟨{ toEquiv := { toFun := toF, invFun := invF, left_inv := hL, right_inv := hR }
            contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (ρ_sh.contDiff_toFun.comp euc4SndCLM.contDiff))
            contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (ρ_sh.contDiff_invFun.comp euc4SndCLM.contDiff)) },
    fun _ => rfl, fun _ => rfl⟩

end PreSlideSeamA0Helpers

section PreSlideSeamA0Main

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- **Helper 1 (`s1pss_innerThick_closed_openCover`)**:
Builds the closed 4D inner thickening `T_inner` of `{‖u‖ ≤ r_mid i}` disjoint from all
`(S1.T l).stage.toThickened.thickening`, containing an open neighborhood `U_inner i` of
`(G.C i).disc.core '' {u | ‖u‖ ≤ r_turn i}`. -/
theorem s1pss_innerThick_closed_openCover :
    let r_mid := fun i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (G.r_col i + 1) / 2
    let r_turn := fun i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (G.r_col i + r_mid i) / 2
    ∃ (δ_thick : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
      (T_inner : Set M) (U_inner : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set M),
      (∀ i, 0 < δ_thick i ∧ δ_thick i ≤ 1) ∧
      IsClosed T_inner ∧
      (∀ l : Qv.Q.S.κ, Disjoint ((S1.T l).stage.toThickened.thickening) T_inner) ∧
      (∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
        Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) T_inner) ∧
      (∀ i, IsOpen (U_inner i) ∧ U_inner i ⊆ T_inner ∧
        (G.C i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_turn i} ⊆ U_inner i) := by
  classical
  intro r_mid r_turn
  let Z_st1 : Set M := ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening
  have hZst1_cl : IsClosed Z_st1 :=
    (s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed
  have hδ_ex (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        ∀ p_h : StandardHandle, ‖(p_h.1 : Euc 2)‖ ≤ r_mid i → ‖(p_h.2 : Euc 2)‖ ≤ δ →
          (G.C i).disc.framing p_h ∉ Z_st1 := by
    let K_u : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ ≤ r_mid i ∧ euc4SndCLM z = 0}
    have hKu_cpt : IsCompact K_u := by
      have hcl : IsClosed K_u :=
        (isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_eq euc4SndCLM.continuous continuous_const)
      refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        change ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 + ‖z 3‖ ^ 2 =
          (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) + (‖z 2‖ ^ 2 + ‖z 3‖ ^ 2); ring
      have hr : r_mid i < 1 := by dsimp only [r_mid]; linarith [(G.hr_col i).2]
      rw [hz.2, norm_zero] at hsq
      nlinarith [hz.1, norm_nonneg z, norm_nonneg (euc4FstCLM z)]
    have hU_open : IsOpen ((G.C i).disc.extMap ⁻¹' Z_st1ᶜ) :=
      hZst1_cl.isOpen_compl.preimage (G.C i).disc.contMDiff_extMap.continuous
    have hKu_sub : K_u ⊆ (G.C i).disc.extMap ⁻¹' Z_st1ᶜ := by
      intro z hz
      have hr : r_mid i < 1 := by dsimp only [r_mid]; linarith [(G.hr_col i).2]
      let u : ClosedD2 := ⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr (hz.1.trans hr.le)⟩
      have hz_eq : z = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        have h0 : z 2 = 0 := congrArg (fun v : Euc 2 => v 0) hz.2
        have h1 : z 3 = 0 := congrArg (fun v : Euc 2 => v 1) hz.2
        ext k; fin_cases k
        · rfl
        · rfl
        · exact h0
        · exact h1
      change (G.C i).disc.extMap z ∉ Z_st1
      rw [hz_eq, (G.C i).disc.extMap_eq]
      intro hmem
      exact G.open_disj i u (by rw [OpenD2, Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hz.1 hr)
        (Or.inl (Or.inl hmem))
    obtain ⟨ε, hε0, hthick⟩ := hKu_cpt.exists_thickening_subset_open hU_open hKu_sub
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε0) zero_lt_one, min_le_right _ _, fun p_h hu hv => ?_⟩
    have hdist : dist (handleToEuc4 p_h) (handleToEuc4 (p_h.1, ⟨0, mem_closedBall_self zero_le_one⟩)) < ε := by
      rw [dist_eq_norm]
      have hdiff : handleToEuc4 p_h - handleToEuc4 (p_h.1, ⟨0, mem_closedBall_self zero_le_one⟩) =
          euc2ProdToEuc4 (0, (p_h.2 : Euc 2)) := by
        ext k; fin_cases k <;> simp [handleToEuc4, euc2ProdToEuc4]
      have hsq : ‖handleToEuc4 p_h - handleToEuc4 (p_h.1, ⟨0, mem_closedBall_self zero_le_one⟩)‖ ^ 2 =
          ‖(p_h.2 : Euc 2)‖ ^ 2 := by
        rw [hdiff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hle : ‖handleToEuc4 p_h - handleToEuc4 (p_h.1, ⟨0, mem_closedBall_self zero_le_one⟩)‖ ≤
          ‖(p_h.2 : Euc 2)‖ := by
        nlinarith [norm_nonneg (handleToEuc4 p_h - handleToEuc4 (p_h.1, ⟨0, mem_closedBall_self zero_le_one⟩)),
          norm_nonneg (p_h.2 : Euc 2)]
      exact lt_of_le_of_lt (hle.trans (hv.trans (min_le_left _ _))) (by linarith)
    have hmem_th : handleToEuc4 p_h ∈ Metric.thickening ε K_u :=
      Metric.mem_thickening_iff.mpr ⟨handleToEuc4 (p_h.1, ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨by unfold handleToEuc4; rw [s1pss_fst_prod]; exact hu,
         by unfold handleToEuc4; rw [s1pss_snd_prod]⟩, hdist⟩
    rw [← (G.C i).disc.extMap_eq]
    exact hthick hmem_th
  choose δ_thick hδ0 hδ1 hδ_disj using hδ_ex
  let K_i := fun i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
    (G.C i).disc.framing '' {p_h : StandardHandle | ‖(p_h.1 : Euc 2)‖ ≤ r_mid i ∧ ‖(p_h.2 : Euc 2)‖ ≤ δ_thick i}
  let T_inner : Set M := ⋃ i, K_i i
  let U_dom := fun i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
    {z : Euc4 | ‖euc4FstCLM z‖ < r_mid i ∧ ‖euc4SndCLM z‖ < δ_thick i}
  let U_inner := fun i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (G.C i).disc.extMap '' U_dom i
  have hKi_cl (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : IsClosed (K_i i) := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hS_cl : IsClosed {p_h : StandardHandle | ‖(p_h.1 : Euc 2)‖ ≤ r_mid i ∧ ‖(p_h.2 : Euc 2)‖ ≤ δ_thick i} :=
      (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)
    exact (hS_cl.isCompact.image (G.C i).disc.framing.continuous).isClosed
  have hT_cl : IsClosed T_inner :=
    (G.lf.subset fun i => image_subset_range _ _).isClosed_iUnion hKi_cl
  have hT_disj_st1 (l : Qv.Q.S.κ) : Disjoint ((S1.T l).stage.toThickened.thickening) T_inner := by
    rw [Set.disjoint_left]; intro x hxT hxIn
    rcases Set.mem_iUnion.mp hxIn with ⟨i, p_h, hp, rfl⟩
    exact hδ_disj i p_h hp.1 hp.2 (Set.mem_iUnion.mpr ⟨l, hxT⟩)
  refine ⟨δ_thick, T_inner, U_inner, fun i => ⟨hδ0 i, hδ1 i⟩, hT_cl, hT_disj_st1, ?_, ?_⟩
  · intro k j
    refine (hT_disj_st1 k).mono_left ?_
    rw [S1.stage1_thickening_eq]
    exact (Set.subset_iUnion (fun i => (S1.t k).torusMap i '' modelPuncturedTorus4D) j).trans subset_union_right
  · intro i
    have hrm_lt : r_mid i < 1 := by dsimp only [r_mid]; linarith [(G.hr_col i).2]
    have hrt_lt : r_turn i < r_mid i := by dsimp only [r_turn, r_mid]; linarith [(G.hr_col i).2]
    have hUd_open : IsOpen (U_dom i) :=
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
    have hbij : ∀ z ∈ U_dom i,
        Function.Bijective (fderiv ℝ (chartAt Euc4 ((G.C i).disc.extMap z) ∘ (G.C i).disc.extMap) z) := by
      intro z hz
      let p_h : StandardHandle :=
        (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr (hz.1.le.trans hrm_lt.le)⟩,
         ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr (hz.2.le.trans (hδ1 i))⟩)
      have hz_eq : z = handleToEuc4 p_h := by ext k; fin_cases k <;> rfl
      rw [hz_eq]; exact (G.C i).bij_fderiv p_h
    refine ⟨r2b_open_image_of_local_diffeo hUd_open hUd_open subset_rfl
        (G.C i).disc.contMDiff_extMap.contMDiffOn hbij, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      let p_h : StandardHandle :=
        (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr (hz.1.le.trans hrm_lt.le)⟩,
         ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr (hz.2.le.trans (hδ1 i))⟩)
      have hz_eq : z = handleToEuc4 p_h := by ext k; fin_cases k <;> rfl
      exact Set.mem_iUnion.mpr ⟨i, p_h, ⟨hz.1.le, hz.2.le⟩, by rw [hz_eq, (G.C i).disc.extMap_eq]⟩
    · rintro _ ⟨u, hu, rfl⟩
      let z : Euc4 := handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      refine ⟨z, ⟨?_, ?_⟩, (G.C i).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)⟩
      · show ‖euc4FstCLM z‖ < r_mid i
        dsimp only [z, handleToEuc4]; rw [s1pss_fst_prod]; exact lt_of_le_of_lt hu hrt_lt
      · show ‖euc4SndCLM z‖ < δ_thick i
        dsimp only [z, handleToEuc4]; rw [s1pss_snd_prod, norm_zero]; exact hδ0 i

/-- **Helper 2 (`s1pss_entryBox_of_coreLift`)**:
Derives the entry-box ray lift `hEntry_w2` for `Φ₀ p ∘ Ψ_sq2 p` from `s1sg_cap_extMap_coreLift_and_neg_rDeriv`
and the radial-squeeze diffeomorphism `Ψ_sq2 p`. -/
theorem s1pss_entryBox_of_coreLift
    {Sel : Extra05EPunctureSelection G}
    (t_p lam : S2BPuncIdx Sel → ℝ)
    (Φ₀ : S2BPuncIdx Sel → Euc4 → M) (p : S2BPuncIdx Sel)
    {δ_r s_sq : ℝ} (hδr0 : 0 < δ_r) (hsq0 : 0 < s_sq) (hsq_128 : s_sq ≤ 1 / 128)
    (h_core : Euc 2 → Euc4)
    (hh_cd : ContDiffOn ℝ ∞ h_core {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r})
    (hh_eq : ∀ s₁ r : ℝ, |s₁| ≤ 23 / 128 → |r - 1| < δ_r →
      h_core (WithLp.toLp 2 ![s₁, r]) ∈ swFinalGroupA4Usub ∧
      Φ₀ p (h_core (WithLp.toLp 2 ![s₁, r])) =
        (G.C (Sel.partner p.1 p.2).1).disc.extMap
          (euc2ProdToEuc4 (r • rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0), 0)))
    (hh_bdy : ∀ s₁ : ℝ, |s₁| < 3 / 16 →
      h_core (WithLp.toLp 2 ![s₁, 1]) = WithLp.toLp 2 ![s₁, swFinalGroupA4CenterZ1 Sel p, 1, 0])
    (hh_cr : ∀ s₁ : ℝ, |s₁| ≤ 23 / 128 → 0 < -(deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1))
    (ρ_sh : SmoothEucDiffeo 2) (Ψ_sq : SmoothEucDiffeo 4)
    (hρ_lin : ∀ (r : ℝ) (u : Euc 2), 3 / 4 ≤ r → ‖u‖ = 1 → ρ_sh.toEquiv (r • u) = (1 + s_sq * (r - 1)) • u)
    (hρ_le1 : ∀ v : Euc 2, ‖ρ_sh.toEquiv v‖ ≤ 1 ↔ ‖v‖ ≤ 1)
    (hΨ_eq : ∀ z : Euc4, Ψ_sq.toEquiv z = euc2ProdToEuc4 (euc4FstCLM z, ρ_sh.toEquiv (euc4SndCLM z))) :
    let y := (Sel.partner p.1 p.2).1
    let r_turn := (G.r_col y + (G.r_col y + 1) / 2) / 2
    ∃ (δ_ent : ℝ), 0 < δ_ent ∧ ∃ (hδ14 : δ_ent ≤ 1 / 4), r_turn < 1 - δ_ent ∧
      ∀ (r' : ℝ) (hr' : r' ∈ Set.Ico (1 - δ_ent) 1),
        ∃ w ∈ swFinalGroupA4Usub,
          |w 0| < 1 / 4096 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| < 1 / 4096 ∧
          1 < w 2 ∧ w 2 < 1 + 1 / 32 ∧ |w 3| < 1 / 4096 ∧
          (Φ₀ p ∘ Ψ_sq.toEquiv) w = (G.C y).disc.core
            ⟨r' • rotAngle2D (t_p p) torusBaseE0, by
              rw [mem_closedBall_zero_iff, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
                Real.norm_of_nonneg (by linarith [hδ14, hr'.1])]; exact hr'.2.le⟩ := by
  classical
  intro y r_turn
  let c₁ := swFinalGroupA4CenterZ1 Sel p
  have hc1_bd : |c₁| ≤ 57 / 200 := by dsimp only [c₁]; unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  let γ (r' : ℝ) : Euc4 := h_core (WithLp.toLp 2 ![0, r'])
  let w_of (r' : ℝ) : Euc4 := Ψ_sq.toEquiv.symm (γ r')
  have hγ_cd : ContDiffAt ℝ ∞ γ 1 := by
    let Ω : Set (Euc 2) := {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r}
    have hΩ_open : IsOpen Ω :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const)
    have hmk : ContDiff ℝ ∞ (fun r' : ℝ => (WithLp.toLp 2 ![0, r'] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_const; exact contDiff_id)
    exact (hh_cd.contDiffAt (hΩ_open.mem_nhds ⟨by norm_num, by simpa using hδr0⟩)).comp 1 hmk.contDiffAt
  have hγ1 : γ 1 = WithLp.toLp 2 ![0, c₁, 1, 0] := hh_bdy 0 (by norm_num)
  have hw1 : w_of 1 = WithLp.toLp 2 ![0, c₁, 1, 0] := by
    dsimp only [w_of]; rw [hγ1]; apply Ψ_sq.toEquiv.symm_apply_eq.mpr
    rw [hΨ_eq]
    have h1 : euc4SndCLM (WithLp.toLp 2 ![0, c₁, 1, 0] : Euc4) = (1 : ℝ) • torusBaseE0 := by
      rw [one_smul]; ext k; fin_cases k <;> rfl
    rw [h1, hρ_lin 1 torusBaseE0 (by norm_num) norm_torusBaseE0]
    simp only [sub_self, mul_zero, add_zero, one_smul]; ext k; fin_cases k <;> rfl
  have hderiv_neg : deriv (fun r' : ℝ => γ r' 2) 1 < 0 := by
    have := hh_cr 0 (by norm_num); linarith
  have hdiff_2 : DifferentiableAt ℝ (fun r' : ℝ => γ r' 2) 1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffAt.comp 1 hγ_cd).differentiableAt (by simp)
  have htend := hdiff_2.hasDerivAt.tendsto_slope_zero_left
  have hev_neg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
      t⁻¹ • ((γ (1 + t) 2) - (γ 1 2)) < 0 := htend.eventually (Iio_mem_nhds hderiv_neg)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_neg
  obtain ⟨δ_d, hδd0, hδd_spec⟩ := hev_neg
  have hw_cont : ContinuousAt w_of 1 := (Ψ_sq.contDiff_invFun.continuous.continuousAt).comp hγ_cd.continuousAt
  let B_ent : Set Euc4 := {w : Euc4 | w ∈ swFinalGroupA4Usub ∧
    |w 0| < 1 / 4096 ∧ |w 1 - c₁| < 1 / 4096 ∧ w 2 < 1 + 1 / 32 ∧ |w 3| < 1 / 4096}
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hBent_open : IsOpen B_ent :=
    hU_open.inter ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const).abs continuous_const).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const))))
  have hw1_mem : w_of 1 ∈ B_ent := by
    rw [hw1]
    refine ⟨⟨by change |(0 : ℝ)| < 3 / 16; norm_num, by change |c₁| < 11 / 16; linarith, ?_⟩,
      by change |(0 : ℝ)| < 1 / 4096; norm_num, by change |c₁ - c₁| < 1 / 4096; simp,
      by change (1 : ℝ) < 1 + 1 / 32; norm_num, by change |(0 : ℝ)| < 1 / 4096; norm_num⟩
    have hsq := s1sg_snd_norm_sq (WithLp.toLp 2 ![0, c₁, 1, 0] : Euc4)
    change ‖euc4SndCLM (WithLp.toLp 2 ![0, c₁, 1, 0] : Euc4)‖ ^ 2 = (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 at hsq
    nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![0, c₁, 1, 0] : Euc4))]
  obtain ⟨δ_c, hδc0, hδc_spec⟩ := Metric.mem_nhds_iff.mp (hw_cont.preimage_mem_nhds (hBent_open.mem_nhds hw1_mem))
  have hrt_lt1 : r_turn < 1 := by dsimp only [r_turn]; linarith [(G.hr_col y).2]
  let δ_ent : ℝ := min (min (min (δ_r / 2) (δ_d / 2)) (δ_c / 2)) (min (1 / 4) ((1 - r_turn) / 2))
  have hδent0 : 0 < δ_ent :=
    lt_min (lt_min (lt_min (half_pos hδr0) (half_pos hδd0)) (half_pos hδc0))
      (lt_min (by norm_num) (by linarith))
  have hδ_14 : δ_ent ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_rt : δ_ent ≤ (1 - r_turn) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ_ent, hδent0, hδ_14, by linarith, ?_⟩
  intro r' hr'
  have hr_dist : dist r' 1 < δ_c := by
    rw [Real.dist_eq, abs_of_neg (by linarith [hr'.2])]
    have : δ_ent ≤ δ_c / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hr'.1, hδc0]
  have hwB : w_of r' ∈ B_ent := hδc_spec (Metric.mem_ball.mpr hr_dist)
  have hγ2_gt1 : 1 < γ r' 2 := by
    have ht_lt : r' - 1 < 0 := by linarith [hr'.2]
    have ht_ball : r' - 1 ∈ Metric.ball (0 : ℝ) δ_d := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg ht_lt]
      have : δ_ent ≤ δ_d / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      linarith [hr'.1, hδd0]
    have hneg : (r' - 1)⁻¹ • ((γ (1 + (r' - 1)) 2) - (γ 1 2)) < 0 := hδd_spec ⟨ht_ball, ht_lt⟩
    simp only [add_sub_cancel, smul_eq_mul, hγ1] at hneg
    change (r' - 1)⁻¹ * (γ r' 2 - 1) < 0 at hneg
    have hinv_neg : (r' - 1)⁻¹ < 0 := inv_lt_zero.mpr ht_lt
    nlinarith
  have hw2_gt1 : 1 < w_of r' 2 := by
    set w := w_of r'
    have hq_eq : Ψ_sq.toEquiv w = γ r' := Ψ_sq.toEquiv.apply_symm_apply _
    have hq_gt1 : 1 < ‖euc4SndCLM (γ r')‖ := by
      have hsq := s1sg_snd_norm_sq (γ r'); nlinarith [sq_nonneg (γ r' 3), norm_nonneg (euc4SndCLM (γ r'))]
    have hw_gt1 : 1 < ‖euc4SndCLM w‖ := by
      by_contra hle; push Not at hle
      have h1 : ‖ρ_sh.toEquiv (euc4SndCLM w)‖ ≤ 1 := (hρ_le1 _).mpr hle
      have h2 : euc4SndCLM (γ r') = ρ_sh.toEquiv (euc4SndCLM w) := by
        rw [← hq_eq, hΨ_eq, s1pss_snd_prod]
      rw [h2] at hq_gt1; linarith
    set rw_n := ‖euc4SndCLM w‖
    set uw := rw_n⁻¹ • euc4SndCLM w
    have hun : ‖uw‖ = 1 := by
      dsimp only [uw]; rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), inv_mul_cancel₀ (by linarith)]
    have hvec : euc4SndCLM w = rw_n • uw := by
      dsimp only [uw]; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
    have hlin : euc4SndCLM (γ r') = (1 + s_sq * (rw_n - 1)) • uw := by
      have h2 : euc4SndCLM (γ r') = ρ_sh.toEquiv (euc4SndCLM w) := by
        rw [← hq_eq, hΨ_eq, s1pss_snd_prod]
      rw [h2, hvec]; exact hρ_lin rw_n uw (by linarith) hun
    have h2eq : γ r' 2 = ((1 + s_sq * (rw_n - 1)) / rw_n) * w 2 := by
      have := congrArg (fun v : Euc 2 => v 0) hlin
      change γ r' 2 = (1 + s_sq * (rw_n - 1)) * (rw_n⁻¹ * w 2) at this; rw [this]; ring
    have hα_pos : 0 < (1 + s_sq * (rw_n - 1)) / rw_n := div_pos (by nlinarith) (by linarith)
    have hα_lt1 : (1 + s_sq * (rw_n - 1)) / rw_n < 1 := by
      rw [div_lt_one (by linarith)]; nlinarith
    nlinarith
  have hΦ_eq : (Φ₀ p ∘ Ψ_sq.toEquiv) (w_of r') = (G.C y).disc.core
      ⟨r' • rotAngle2D (t_p p) torusBaseE0, by
        rw [mem_closedBall_zero_iff, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
          Real.norm_of_nonneg (by linarith [hδ_14, hr'.1])]; exact hr'.2.le⟩ := by
    change Φ₀ p (Ψ_sq.toEquiv (Ψ_sq.toEquiv.symm (γ r'))) = _
    rw [Ψ_sq.toEquiv.apply_symm_apply]
    have hr_abs : |r' - 1| < δ_r := by
      rw [abs_of_neg (by linarith [hr'.2])]
      have : δ_ent ≤ δ_r / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      linarith [hr'.1, hδr0]
    have hhe := (hh_eq 0 r' (by norm_num) hr_abs).2
    simp only [mul_zero, rotAngle2D_zero] at hhe
    rw [hhe]
    exact (G.C y).disc.extMap_eq (⟨r' • rotAngle2D (t_p p) torusBaseE0, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  exact ⟨w_of r', hwB.1, hwB.2.1, hwB.2.2.1, hw2_gt1, hwB.2.2.2.1, hwB.2.2.2.2, hΦ_eq⟩

end PreSlideSeamA0Main

#print axioms Poincare4DModern.Core.s1pss_innerThick_closed_openCover
#print axioms Poincare4DModern.Core.s1pss_entryBox_of_coreLift

end Poincare4DModern.Core
