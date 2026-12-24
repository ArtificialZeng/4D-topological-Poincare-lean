import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_01B_OutwardScalarLemmas

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Geom2B — Module 01: Genuine 4D Outward A-Cap Model Solving Obstruction 5A & 5B
(`BKKPR15_16Stage4_SwarmTorusGeom2B_01_OutwardCapA4D`)

Constructs the genuine `C^∞`, globally embedded, everywhere regular (`bij_fderiv`) outward-bending
A-meridian smooth cap `swarmOutwardMeridianA : SmoothCap4D (swarmModelStage.toThickened.basisA swarmModelIdx0)`
and proves:
- **Obstruction 5A solved** (`swarm_geom2B_outwardMeridianA_open_disj_thickening`): open interior
  disjoint from `swarmModelStage.toThickened.thickening`;
- **Obstruction 5B solved** (`swarm_geom2B_outwardMeridianA_parSubCap_open_disj_parTorus`): every
  open parallel subcap is disjoint from every parallel torus `swarmParTorusMap sgn' α ρ '' swarmFullThickTorus4D`;
- **Full geometric clearances** (`swarm_geom2B_outwardMeridianA_clearances`): inside `Metric.ball 0 2`,
  avoiding `ModelWhitneyQuarter`, `swarmModelPuncture`, and `swarmModelMeridianB`;
- **Manifold-level outer-half clearance** (`swarm_geom2B_capA_outwardCollar_disj_ownBody_and_parTorus`):
  exact A-cap counterpart of Module `02`'s `swarm_oblig2B_capB_outerHalf_disj_ownBody`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section OutwardMeridianACap

/-- Everywhere bijective derivative of `swarmOutwardMeridianAExt` on `StandardHandle`! -/
theorem swarmOutwardMeridianAExt_bijective_fderiv (p : StandardHandle) :
    Function.Bijective (fderiv ℝ swarmOutwardMeridianAExt (handleToEuc4 p)) := by
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  set z₀ := handleToEuc4 p
  by_cases hu : ‖(p.1 : Euc 2)‖ < 1 / 2
  · let F_in : Euc4 → Euc4 := fun q =>
      euc2ProdToEuc4
        ((1 + (1 / 8 : ℝ) * Real.cos (3 * Real.pi / 4 - euc4SndCLM q 1 / 8)) • (-(euc4FstCLM q)),
         (1 + (1 / 8 : ℝ) * Real.sin (3 * Real.pi / 4 - euc4SndCLM q 1 / 8)) •
           rotAngle2D (swarmShiftAngle (euc4SndCLM q 0 / 8)) torusBaseE0)
    have hev : swarmOutwardMeridianAExt =ᶠ[𝓝 z₀] F_in := by
      have hz_lt : ‖euc4FstCLM z₀‖ < 1 / 2 := by
        simpa [z₀, handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hu
      filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hz_lt] with q hq
      have hq' : ‖euc4FstCLM q‖ < 1 / 2 := hq
      unfold swarmOutwardMeridianAExt outA_R2 F_in; dsimp only
      rw [outA_sHat_eq_one hq'.le, one_mul, outA_rho_eq_eighth (by linarith),
        outA_theta_eq_3pi4 (by linarith), swarmDiskShift2D_eq_self (by rw [norm_neg]; exact hq'.le)]
    rw [hev.fderiv_eq]
    let g₂ : Euc 2 → Euc 2 := fun w =>
      (1 + (1 / 8 : ℝ) * Real.sin (3 * Real.pi / 4 - w 1 / 8)) • rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0
    let G₂ : Euc 2 → Euc 2 := fun w =>
      WithLp.toLp 2 ![1 + (1 / 8 : ℝ) * Real.sin (3 * Real.pi / 4 - w 1 / 8), swarmShiftAngle (w 0 / 8)]
    have hG₂_cd : ContDiff ℝ ∞ G₂ := by
      have hv0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0 / 8) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div_const 8
      have hv1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1 / 8) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div_const 8
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.sub hv1)))
      · exact contDiff_swarmShiftAngle.comp hv0
    have hG₂_bij : Function.Bijective (fderiv ℝ G₂ p.2.1) := by
      have hdiff := hG₂_cd.differentiable (by simp) p.2.1
      have he0 : fderiv ℝ G₂ p.2.1 (EuclideanSpace.single 0 1) =
          WithLp.toLp 2 ![(0 : ℝ), (1 - (7 / 8 : ℝ) * Real.cos ((p.2 : Euc 2) 0 / 8)) / 8] := by
        refine outA_fderiv_single_eq hdiff 0 _ (outA_hasDerivAt_euc2 ?_ ?_)
        · exact outA_hasDerivAt_const_zero fun t => by simp [G₂, EuclideanSpace.single]
        · have h : (fun t : ℝ => (G₂ (p.2.1 + t • EuclideanSpace.single 0 1)) 1) =
              swarmShiftAngle ∘ fun t => ((p.2 : Euc 2) 0 + t) / 8 := by funext t; simp [G₂, EuclideanSpace.single]
          rw [h]
          have hlin : HasDerivAt (fun t : ℝ => ((p.2 : Euc 2) 0 + t) / 8) (1 / 8) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_add ((p.2 : Euc 2) 0)).div_const 8
          simpa [add_zero, div_eq_mul_inv] using (hasDerivAt_swarmShiftAngle (((p.2 : Euc 2) 0 + 0) / 8)).comp (0 : ℝ) hlin
      have he1 : fderiv ℝ G₂ p.2.1 (EuclideanSpace.single 1 1) =
          WithLp.toLp 2 ![-(Real.cos (3 * Real.pi / 4 - (p.2 : Euc 2) 1 / 8)) / 64, (0 : ℝ)] := by
        refine outA_fderiv_single_eq hdiff 1 _ (outA_hasDerivAt_euc2 ?_ ?_)
        · have h : (fun t : ℝ => (G₂ (p.2.1 + t • EuclideanSpace.single 1 1)) 0) =
              fun t => 1 + (1 / 8 : ℝ) * Real.sin (3 * Real.pi / 4 - ((p.2 : Euc 2) 1 + t) / 8) := by
            funext t; simp [G₂, EuclideanSpace.single]
          rw [h]
          have hlin : HasDerivAt (fun t : ℝ => 3 * Real.pi / 4 - ((p.2 : Euc 2) 1 + t) / 8) (-(1 / 8)) 0 := by
            simpa using (((hasDerivAt_id (0 : ℝ)).const_add ((p.2 : Euc 2) 1)).div_const 8).const_sub (3 * Real.pi / 4)
          have hsin := (((Real.hasDerivAt_sin _).comp (0 : ℝ) hlin).const_mul (1 / 8 : ℝ)).const_add (1 : ℝ)
          convert hsin using 1
          · funext t; rfl
          · simp only [add_zero]; ring
        · exact outA_hasDerivAt_const_zero fun t => by simp [G₂, EuclideanSpace.single]
      have ha_ne : (1 - (7 / 8 : ℝ) * Real.cos ((p.2 : Euc 2) 0 / 8)) / 8 ≠ 0 := by
        have := (abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 0 / 8))).2; linarith
      have hb_ne : -(Real.cos (3 * Real.pi / 4 - (p.2 : Euc 2) 1 / 8)) / 64 ≠ 0 := by
        have := outA_cos_3pi4_sub_neg hw1; linarith
      have hinj : Function.Injective (fderiv ℝ G₂ p.2.1) := by
        rw [injective_iff_map_eq_zero]; intro v hv
        have hv_dec : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
          ext i; fin_cases i <;> simp [EuclideanSpace.single]
        rw [hv_dec, map_add, map_smul, map_smul, he0, he1] at hv
        have hv1 : v 1 = 0 := (mul_eq_zero.mp (by simpa using congrArg (fun x : Euc 2 => x 0) hv)).resolve_right hb_ne
        have hv0 : v 0 = 0 := (mul_eq_zero.mp (by simpa using congrArg (fun x : Euc 2 => x 1) hv)).resolve_right ha_ne
        ext i; fin_cases i <;> assumption
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hg₂_cd : ContDiff ℝ ∞ g₂ := contDiff_outA_polar2D.comp hG₂_cd
    have hg₂_bij : Function.Bijective (fderiv ℝ g₂ p.2.1) := by
      have hrad : 0 < 1 + (1 / 8 : ℝ) * Real.sin (3 * Real.pi / 4 - (p.2 : Euc 2) 1 / 8) := by
        have := (abs_le.mp (Real.abs_sin_le_one (3 * Real.pi / 4 - (p.2 : Euc 2) 1 / 8))).1; linarith
      have hcomp : g₂ = (fun q : Euc 2 => q 0 • rotAngle2D (q 1) torusBaseE0) ∘ G₂ := by funext w; rfl
      rw [hcomp, fderiv_comp p.2.1 (contDiff_outA_polar2D.differentiable (by simp) _) (hG₂_cd.differentiable (by simp) _)]
      exact (outA_polar2D_bij hrad).comp hG₂_bij
    have hFin_diff : DifferentiableAt ℝ F_in z₀ :=
      ((contDiff_swarmOutwardMeridianAExt.contDiffAt.congr_of_eventuallyEq hev.symm).differentiableAt (by simp))
    have hinj : Function.Injective (fderiv ℝ F_in z₀) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hsnd_eq : euc4SndCLM ∘ F_in = g₂ ∘ euc4SndCLM := by
        funext q; simp [F_in, g₂, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hfd_s : euc4SndCLM.comp (fderiv ℝ F_in z₀) = (fderiv ℝ g₂ p.2.1).comp euc4SndCLM := by
        have h1 : fderiv ℝ (euc4SndCLM ∘ F_in) z₀ = euc4SndCLM.comp (fderiv ℝ F_in z₀) :=
          (euc4SndCLM.hasFDerivAt.comp z₀ hFin_diff.hasFDerivAt).fderiv
        have hz2 : euc4SndCLM z₀ = p.2.1 := by simp [z₀, handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : fderiv ℝ (g₂ ∘ euc4SndCLM) z₀ = (fderiv ℝ g₂ p.2.1).comp euc4SndCLM := by
          have hg := (hg₂_cd.differentiable (by simp) p.2.1).hasFDerivAt
          have hg' : HasFDerivAt g₂ (fderiv ℝ g₂ p.2.1) (euc4SndCLM z₀) := by rwa [hz2]
          exact (hg'.comp z₀ euc4SndCLM.hasFDerivAt).fderiv
        rw [← h1, hsnd_eq, h2]
      have hv2 : euc4SndCLM v = 0 := hg₂_bij.1 (by
        have h := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) hfd_s
        simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h
        exact h.symm.trans (map_zero _).symm)
      let emb1 : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod 0)
      have hv_eq : v = emb1 (euc4FstCLM v) := by
        have h1 : (euc4ToEuc2Prod v).2 = 0 := hv2
        calc v = euc2ProdToEuc4 (euc4ToEuc2Prod v) := (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
          _ = euc2ProdToEuc4 ((euc4ToEuc2Prod v).1, 0) := by congr 1; exact Prod.ext rfl h1
          _ = emb1 (euc4FstCLM v) := rfl
      let c := 1 + (1 / 8 : ℝ) * Real.cos (3 * Real.pi / 4 - (p.2 : Euc 2) 1 / 8)
      have hc_pos : 0 < c := by have := (abs_le.mp (Real.abs_cos_le_one (3 * Real.pi / 4 - (p.2 : Euc 2) 1 / 8))).1; dsimp [c]; linarith
      have hslice : (fun u : Euc 2 => euc4FstCLM (F_in (euc2ProdToEuc4 (u, p.2.1)))) =
          fun u => (-c) • u := by
        funext u
        have h1 : euc4FstCLM (euc2ProdToEuc4 (u, p.2.1)) = u := by simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : euc4SndCLM (euc2ProdToEuc4 (u, p.2.1)) = p.2.1 := by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        change (euc4ToEuc2Prod (F_in (euc2ProdToEuc4 (u, p.2.1)))).1 = (-c) • u
        dsimp only [F_in]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h1, h2, smul_neg, neg_smul]
      have hfd1 : euc4FstCLM.comp ((fderiv ℝ F_in z₀).comp emb1) = (-c) • ContinuousLinearMap.id ℝ (Euc 2) := by
        have hcomp_eq : (fun u : Euc 2 => euc4FstCLM (F_in (euc2ProdToEuc4 (u, p.2.1)))) =
            (euc4FstCLM ∘ F_in) ∘ fun u => z₀ + emb1 (u - p.1.1) := by
          funext u; congr 2; ext i; fin_cases i <;>
            simp [z₀, emb1, handleToEuc4, euc2ProdToEuc4, euc2ProdToEuc4CLM]
        have hlin : HasFDerivAt (fun u : Euc 2 => z₀ + emb1 (u - p.1.1)) emb1 p.1.1 := by
          simpa using (emb1.hasFDerivAt.comp p.1.1 ((hasFDerivAt_id p.1.1).sub_const p.1.1)).const_add z₀
        have hfd_c : HasFDerivAt (euc4FstCLM ∘ F_in) (euc4FstCLM.comp (fderiv ℝ F_in z₀))
            (z₀ + emb1 (p.1.1 - p.1.1)) := by
          simpa using euc4FstCLM.hasFDerivAt.comp z₀ hFin_diff.hasFDerivAt
        have hd_lhs : HasFDerivAt (fun u : Euc 2 => euc4FstCLM (F_in (euc2ProdToEuc4 (u, p.2.1))))
            (euc4FstCLM.comp ((fderiv ℝ F_in z₀).comp emb1)) p.1.1 := by
          rw [hcomp_eq]; simpa [ContinuousLinearMap.comp_assoc] using hfd_c.comp p.1.1 hlin
        have hd_rhs : HasFDerivAt (fun u : Euc 2 => (-c) • u) ((-c) • ContinuousLinearMap.id ℝ (Euc 2)) p.1.1 :=
          (hasFDerivAt_id p.1.1).const_smul (-c)
        rw [hslice] at hd_lhs
        exact hd_lhs.unique hd_rhs
      have hv1 : euc4FstCLM v = 0 := by
        have h := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L (euc4FstCLM v)) hfd1
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.id_apply, ← hv_eq, hv, map_zero] at h
        exact (smul_eq_zero.mp h.symm).resolve_left (by linarith)
      rw [hv_eq, hv1, map_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  · push Not at hu
    have hr0 : 0 < ‖(p.1 : Euc 2)‖ := by linarith
    have hr1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hne : -(p.1 : Euc 2) ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp hr0)
    obtain ⟨φ, hφ⟩ := euc2_polar_repr hne
    have hnorm_neg : ‖-(p.1 : Euc 2)‖ = ‖(p.1 : Euc 2)‖ := norm_neg _
    let q₀ : Euc4 := WithLp.toLp 2 ![‖(p.1 : Euc 2)‖, φ, (p.2 : Euc 2) 0, (p.2 : Euc 2) 1]
    let P2 : Euc 2 → Euc 2 := fun v => v 0 • rotAngle2D (v 1) torusBaseE0
    let P_in : Euc4 → Euc4 := fun q => euc2ProdToEuc4 (-(P2 (euc4FstCLM q)), euc4SndCLM q)
    let P_out : Euc4 → Euc4 := fun q => euc2ProdToEuc4 (P2 (euc4FstCLM q), P2 (euc4SndCLM q))
    let M4 : Euc4 → Euc4 := fun q =>
      WithLp.toLp 2 ![outA_R1 (q 0) (q 3 / 8),
        q 1 + swarmDiskCutoff (q 0 ^ 2) * (1 / 16 - (7 / 8 : ℝ) * Real.sin (q 1)),
        outA_R2 (q 0) (q 3 / 8), swarmShiftAngle (q 2 / 8)]
    have hPin_q0 : P_in q₀ = z₀ := by
      have hf : P2 (euc4FstCLM q₀) = -(p.1 : Euc 2) := by
        change ‖(p.1 : Euc 2)‖ • rotAngle2D φ torusBaseE0 = -(p.1 : Euc 2)
        rw [← hnorm_neg]; exact hφ.symm
      have hs : euc4SndCLM q₀ = p.2.1 := by ext i; fin_cases i <;> rfl
      dsimp only [P_in, z₀, handleToEuc4]; rw [hf, hs, neg_neg]
    have hPin_cd : ContDiff ℝ ∞ P_in :=
      euc2ProdToEuc4CLM.contDiff.comp (((contDiff_outA_polar2D.comp euc4FstCLM.contDiff).neg).prodMk euc4SndCLM.contDiff)
    have hPout_cd : ContDiff ℝ ∞ P_out :=
      euc2ProdToEuc4CLM.contDiff.comp ((contDiff_outA_polar2D.comp euc4FstCLM.contDiff).prodMk
        (contDiff_outA_polar2D.comp euc4SndCLM.contDiff))
    have hM4_cd : ContDiff ℝ ∞ M4 := by
      have h0 : ContDiff ℝ ∞ (fun q : Euc4 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      have h1 : ContDiff ℝ ∞ (fun q : Euc4 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
      have h2 : ContDiff ℝ ∞ (fun q : Euc4 => q 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      have h3 : ContDiff ℝ ∞ (fun q : Euc4 => q 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      have hcut : ContDiff ℝ ∞ (fun q : Euc4 => swarmDiskCutoff (q 0 ^ 2)) :=
        Real.smoothTransition.contDiff.comp (contDiff_const.mul ((h0.pow 2).sub contDiff_const))
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (contDiff_outA_s.comp h0).mul (contDiff_const.add ((contDiff_outA_rho.comp h0).mul
          (Real.contDiff_cos.comp ((contDiff_outA_theta.comp h0).sub (h3.div_const 8)))))
      · exact h1.add (hcut.mul (contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp h1))))
      · exact contDiff_const.add ((contDiff_outA_rho.comp h0).mul
          (Real.contDiff_sin.comp ((contDiff_outA_theta.comp h0).sub (h3.div_const 8))))
      · exact contDiff_swarmShiftAngle.comp (h2.div_const 8)
    have hComp_ev : (swarmOutwardMeridianAExt ∘ P_in) =ᶠ[𝓝 q₀] (P_out ∘ M4) := by
      have hq0_pos : (0 : ℝ) < q₀ 0 := hr0
      filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).mem_nhds hq0_pos] with q hq
      have hq' : 0 < q 0 := hq
      have hq_norm : ‖-(P2 (euc4FstCLM q))‖ = q 0 := by
        change ‖-(q 0 • rotAngle2D (q 1) torusBaseE0)‖ = q 0
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hq'.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
      have hds : swarmDiskShift2D (P2 (euc4FstCLM q)) =
          q 0 • rotAngle2D (q 1 + swarmDiskCutoff (q 0 ^ 2) * (1 / 16 - (7 / 8 : ℝ) * Real.sin (q 1))) torusBaseE0 :=
        swarmDiskShift2D_smul_rotBase hq' (q 1)
      change swarmOutwardMeridianAExt (P_in q) = P_out (M4 q)
      have hfst : euc4FstCLM (P_in q) = -(P2 (euc4FstCLM q)) := by
        simp [P_in, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsnd : euc4SndCLM (P_in q) = euc4SndCLM q := by
        simp [P_in, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      unfold swarmOutwardMeridianAExt; dsimp only
      rw [hfst, hsnd, hq_norm, neg_neg, hds, smul_smul]
      have hs_eq : outA_sHat (q 0) * (1 + outA_rho (q 0) * Real.cos (outA_theta (q 0) - euc4SndCLM q 1 / 8)) * q 0 =
          outA_R1 (q 0) (q 3 / 8) := by
        have hq3 : euc4SndCLM q 1 = q 3 := rfl
        rw [hq3, mul_assoc, mul_comm (1 + _) _, ← mul_assoc, outA_sHat_mul]; rfl
      rw [hs_eq]; rfl
    have hPout_bij : Function.Bijective (fderiv ℝ P_out (M4 q₀)) := by
      have hR1_pos : 0 < (M4 q₀) 0 := by
        change 0 < outA_R1 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8); unfold outA_R1
        obtain ⟨hρ_lo, hρ_hi⟩ := outA_rho_bounds hr1
        have hρ0 : 0 ≤ outA_rho ‖(p.1 : Euc 2)‖ := le_trans (by positivity) hρ_lo
        have hc := (abs_le.mp (Real.abs_cos_le_one (outA_theta ‖(p.1 : Euc 2)‖ - (p.2 : Euc 2) 1 / 8))).1
        exact mul_pos (outA_s_pos hr0 hr1) (by nlinarith)
      have hR2_pos : 0 < (M4 q₀) 2 := by
        change 0 < outA_R2 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8); unfold outA_R2
        have hρ_pos : 0 < outA_rho ‖(p.1 : Euc 2)‖ := lt_of_lt_of_le (by positivity) (outA_rho_bounds hr1).1
        linarith [mul_pos hρ_pos (outA_sin_theta_sub_pos (r := ‖(p.1 : Euc 2)‖) hw1)]
      have hfd : fderiv ℝ P_out (M4 q₀) =
          euc2ProdToEuc4CLM.comp (((fderiv ℝ P2 (euc4FstCLM (M4 q₀))).comp euc4FstCLM).prod
            ((fderiv ℝ P2 (euc4SndCLM (M4 q₀))).comp euc4SndCLM)) :=
        (euc2ProdToEuc4CLM.hasFDerivAt.comp (M4 q₀)
          (((contDiff_outA_polar2D.differentiable (by simp) _).hasFDerivAt.comp (M4 q₀) euc4FstCLM.hasFDerivAt).prodMk
           ((contDiff_outA_polar2D.differentiable (by simp) _).hasFDerivAt.comp (M4 q₀) euc4SndCLM.hasFDerivAt))).fderiv
      have hb1 : Function.Bijective (fderiv ℝ P2 (euc4FstCLM (M4 q₀))) := by
        have hEq : euc4FstCLM (M4 q₀) = WithLp.toLp 2 ![(M4 q₀) 0, (M4 q₀) 1] := by ext i; fin_cases i <;> rfl
        rw [hEq]; exact outA_polar2D_bij hR1_pos
      have hb2 : Function.Bijective (fderiv ℝ P2 (euc4SndCLM (M4 q₀))) := by
        have hEq : euc4SndCLM (M4 q₀) = WithLp.toLp 2 ![(M4 q₀) 2, (M4 q₀) 3] := by ext i; fin_cases i <;> rfl
        rw [hEq]; exact outA_polar2D_bij hR2_pos
      have hinj : Function.Injective (fderiv ℝ P_out (M4 q₀)) := by
        rw [hfd, injective_iff_map_eq_zero]; intro v hv
        have h0 : (fderiv ℝ P2 (euc4FstCLM (M4 q₀)) (euc4FstCLM v),
            fderiv ℝ P2 (euc4SndCLM (M4 q₀)) (euc4SndCLM v)) = (0, 0) := by
          have h := congrArg euc4ToEuc2Prod hv
          change euc4ToEuc2Prod (euc2ProdToEuc4 _) = euc4ToEuc2Prod 0 at h
          rw [euc4ToEuc2Prod_euc2ProdToEuc4] at h
          refine h.trans (Prod.ext ?_ ?_) <;> (ext i; fin_cases i <;> rfl)
        have hv1 : euc4FstCLM v = 0 := hb1.1 ((Prod.mk.inj h0).1.trans (map_zero _).symm)
        have hv2 : euc4SndCLM v = 0 := hb2.1 ((Prod.mk.inj h0).2.trans (map_zero _).symm)
        calc v = euc2ProdToEuc4 (euc4FstCLM v, euc4SndCLM v) := (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
          _ = 0 := by rw [hv1, hv2]; exact geom2B_euc2Prod_zero_zero
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hM4_bij : Function.Bijective (fderiv ℝ M4 q₀) := by
      have hdiff := hM4_cd.differentiable (by simp) q₀
      set r := ‖(p.1 : Euc 2)‖
      set β := (p.2 : Euc 2) 1 / 8
      let d10 : ℝ := deriv (fun s => outA_R1 s β) r
      let d20 : ℝ := deriv (fun s => outA_R2 s β) r
      let d13 : ℝ := (outA_s r * outA_rho r * Real.sin (outA_theta r - β)) / 8
      let d23 : ℝ := -(outA_rho r * Real.cos (outA_theta r - β)) / 8
      let d_φ : ℝ := 1 + swarmDiskCutoff (r ^ 2) * (-(7 / 8 : ℝ) * Real.cos φ)
      let d_w0 : ℝ := (1 - (7 / 8 : ℝ) * Real.cos ((p.2 : Euc 2) 0 / 8)) / 8
      have he1 : fderiv ℝ M4 q₀ (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![0, d_φ, 0, 0] := by
        refine outA_fderiv_single_eq hdiff 1 _ (outA_hasDerivAt_euc4
          (outA_hasDerivAt_const_zero fun t => by simp [M4, q₀, EuclideanSpace.single]) ?_
          (outA_hasDerivAt_const_zero fun t => by simp [M4, q₀, EuclideanSpace.single])
          (outA_hasDerivAt_const_zero fun t => by simp [M4, q₀, EuclideanSpace.single]))
        have h : (fun t : ℝ => (M4 (q₀ + t • EuclideanSpace.single 1 1)) 1) =
            fun t => (φ + t) + swarmDiskCutoff (r ^ 2) * (1 / 16 - (7 / 8 : ℝ) * Real.sin (φ + t)) := by
          funext t; simp [M4, q₀, r, EuclideanSpace.single]
        rw [h]
        have h1 : HasDerivAt (fun t : ℝ => φ + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add φ
        have h2 := ((((Real.hasDerivAt_sin (φ + 0)).comp (0 : ℝ) h1).const_mul (7 / 8 : ℝ)).const_sub (1 / 16 : ℝ)).const_mul (swarmDiskCutoff (r ^ 2))
        convert h1.fun_add h2 using 1
        · funext t; rfl
        · simp [d_φ]
      have he2 : fderiv ℝ M4 q₀ (EuclideanSpace.single 2 1) = WithLp.toLp 2 ![0, 0, 0, d_w0] := by
        refine outA_fderiv_single_eq hdiff 2 _ (outA_hasDerivAt_euc4
          (outA_hasDerivAt_const_zero fun t => by simp [M4, q₀, EuclideanSpace.single])
          (outA_hasDerivAt_const_zero fun t => by simp [M4, q₀, EuclideanSpace.single])
          (outA_hasDerivAt_const_zero fun t => by simp [M4, q₀, EuclideanSpace.single]) ?_)
        have h : (fun t : ℝ => (M4 (q₀ + t • EuclideanSpace.single 2 1)) 3) =
            swarmShiftAngle ∘ fun t => ((p.2 : Euc 2) 0 + t) / 8 := by funext t; simp [M4, q₀, EuclideanSpace.single]
        rw [h]
        have hlin : HasDerivAt (fun t : ℝ => ((p.2 : Euc 2) 0 + t) / 8) (1 / 8) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add ((p.2 : Euc 2) 0)).div_const 8
        simpa [d_w0, add_zero, div_eq_mul_inv] using (hasDerivAt_swarmShiftAngle (((p.2 : Euc 2) 0 + 0) / 8)).comp (0 : ℝ) hlin
      have he3 : fderiv ℝ M4 q₀ (EuclideanSpace.single 3 1) = WithLp.toLp 2 ![d13, 0, d23, 0] := by
        refine outA_fderiv_single_eq hdiff 3 _ (outA_hasDerivAt_euc4 ?_
          (outA_hasDerivAt_const_zero fun t => by simp [M4, q₀, EuclideanSpace.single]) ?_
          (outA_hasDerivAt_const_zero fun t => by simp [M4, q₀, EuclideanSpace.single]))
        · have h : (fun t : ℝ => (M4 (q₀ + t • EuclideanSpace.single 3 1)) 0) =
              fun t => outA_s r * (1 + outA_rho r * Real.cos (outA_theta r - ((p.2 : Euc 2) 1 + t) / 8)) := by
            funext t; simp [M4, q₀, r, outA_R1, EuclideanSpace.single]
          rw [h]
          have hlin : HasDerivAt (fun t : ℝ => outA_theta r - ((p.2 : Euc 2) 1 + t) / 8) (-(1 / 8)) 0 := by
            simpa using (((hasDerivAt_id (0 : ℝ)).const_add ((p.2 : Euc 2) 1)).div_const 8).const_sub (outA_theta r)
          have hcos := ((((Real.hasDerivAt_cos _).comp (0 : ℝ) hlin).const_mul (outA_rho r)).const_add (1 : ℝ)).const_mul (outA_s r)
          convert hcos using 1
          · funext t; rfl
          · simp only [add_zero, d13, β]; ring
        · have h : (fun t : ℝ => (M4 (q₀ + t • EuclideanSpace.single 3 1)) 2) =
              fun t => 1 + outA_rho r * Real.sin (outA_theta r - ((p.2 : Euc 2) 1 + t) / 8) := by
            funext t; simp [M4, q₀, r, outA_R2, EuclideanSpace.single]
          rw [h]
          have hlin : HasDerivAt (fun t : ℝ => outA_theta r - ((p.2 : Euc 2) 1 + t) / 8) (-(1 / 8)) 0 := by
            simpa using (((hasDerivAt_id (0 : ℝ)).const_add ((p.2 : Euc 2) 1)).div_const 8).const_sub (outA_theta r)
          have hsin := (((Real.hasDerivAt_sin _).comp (0 : ℝ) hlin).const_mul (outA_rho r)).const_add (1 : ℝ)
          convert hsin using 1
          · funext t; rfl
          · simp only [add_zero, d23, β]; ring
      have h0_coord (i : Fin 4) : (fderiv ℝ M4 q₀ (EuclideanSpace.single 0 1)) i =
          deriv (fun t : ℝ => (M4 (q₀ + t • EuclideanSpace.single 0 1)) i) 0 := by
        have hg : HasDerivAt (fun t : ℝ => q₀ + t • EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).const_add q₀
        have hd : HasFDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ M4)
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ M4 q₀)) (q₀ + (0 : ℝ) • EuclideanSpace.single 0 1) := by
          simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q₀ hdiff.hasFDerivAt
        exact (hd.comp_hasDerivAt (0 : ℝ) hg).deriv.symm
      have he0_0 : (fderiv ℝ M4 q₀ (EuclideanSpace.single 0 1)) 0 = d10 := by
        rw [h0_coord 0]
        have hEq : (fun t : ℝ => (M4 (q₀ + t • EuclideanSpace.single 0 1)) 0) =
            (fun s => outA_R1 s β) ∘ fun t => r + t := by funext t; simp [M4, q₀, r, β, EuclideanSpace.single]
        rw [hEq]
        have hcdR1 : ContDiff ℝ ∞ (fun s => outA_R1 s β) :=
          contDiff_outA_s.mul (contDiff_const.add (contDiff_outA_rho.mul
            (Real.contDiff_cos.comp (contDiff_outA_theta.sub contDiff_const))))
        have hlin : HasDerivAt (fun t : ℝ => r + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add r
        simpa [d10, add_zero] using ((hcdR1.differentiable (by simp) (r + 0)).hasDerivAt.comp (0 : ℝ) hlin).deriv
      have he0_2 : (fderiv ℝ M4 q₀ (EuclideanSpace.single 0 1)) 2 = d20 := by
        rw [h0_coord 2]
        have hEq : (fun t : ℝ => (M4 (q₀ + t • EuclideanSpace.single 0 1)) 2) =
            (fun s => outA_R2 s β) ∘ fun t => r + t := by funext t; simp [M4, q₀, r, β, EuclideanSpace.single]
        rw [hEq]
        have hcdR2 : ContDiff ℝ ∞ (fun s => outA_R2 s β) :=
          contDiff_const.add (contDiff_outA_rho.mul (Real.contDiff_sin.comp (contDiff_outA_theta.sub contDiff_const)))
        have hlin : HasDerivAt (fun t : ℝ => r + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add r
        simpa [d20, add_zero] using ((hcdR2.differentiable (by simp) (r + 0)).hasDerivAt.comp (0 : ℝ) hlin).deriv
      have he0_3 : (fderiv ℝ M4 q₀ (EuclideanSpace.single 0 1)) 3 = 0 := by
        rw [h0_coord 3]
        have hEq : (fun t : ℝ => (M4 (q₀ + t • EuclideanSpace.single 0 1)) 3) = fun _ => (M4 q₀) 3 := by
          funext t; simp [M4, q₀, EuclideanSpace.single]
        rw [hEq, deriv_const]
      have hdet_pos : 0 < d10 * d23 - d20 * d13 := outA_det_pos hr0 hr1 hw1
      have hdφ_pos : 0 < d_φ := by
        obtain ⟨hc0, hc1⟩ := swarmDiskCutoff_mem_Icc (r ^ 2)
        have := abs_le.mp (Real.abs_cos_le_one φ); dsimp [d_φ]; nlinarith
      have hdw0_pos : 0 < d_w0 := by
        have := (abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 0 / 8))).2; dsimp [d_w0]; linarith
      have hinj : Function.Injective (fderiv ℝ M4 q₀) := by
        rw [injective_iff_map_eq_zero]; intro v hv
        have hv_dec : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
            v 2 • EuclideanSpace.single 2 1 + v 3 • EuclideanSpace.single 3 1 := by
          ext i; fin_cases i <;> simp [EuclideanSpace.single]
        rw [hv_dec, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1, he2, he3] at hv
        have hc0 : v 0 * d10 + v 3 * d13 = 0 := by
          have := congrArg (fun x : Euc4 => x 0) hv; simp [he0_0] at this; linarith
        have hc2 : v 0 * d20 + v 3 * d23 = 0 := by
          have := congrArg (fun x : Euc4 => x 2) hv; simp [he0_2] at this; linarith
        have hv2 : v 2 = 0 := by
          have := congrArg (fun x : Euc4 => x 3) hv; simp [he0_3] at this
          exact this.resolve_right hdw0_pos.ne'
        have hv0 : v 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination d23 * hc0 - d13 * hc2)).resolve_right hdet_pos.ne'
        have hv3 : v 3 = 0 :=
          (mul_eq_zero.mp (by linear_combination -d20 * hc0 + d10 * hc2)).resolve_right hdet_pos.ne'
        have hv1 : v 1 = 0 := by
          have hc1 := congrArg (fun x : Euc4 => x 1) hv
          simp [hv0, hv2, hv3] at hc1
          exact hc1.resolve_right hdφ_pos.ne'
        ext i; fin_cases i <;> assumption
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hRHS_bij : Function.Bijective (fderiv ℝ (P_out ∘ M4) q₀) := by
      rw [fderiv_comp q₀ (hPout_cd.differentiable (by simp) _) (hM4_cd.differentiable (by simp) _)]
      exact hPout_bij.comp hM4_bij
    have hComp_eq : fderiv ℝ (swarmOutwardMeridianAExt ∘ P_in) q₀ = fderiv ℝ (P_out ∘ M4) q₀ :=
      hComp_ev.fderiv_eq
    rw [fderiv_comp q₀ (contDiff_swarmOutwardMeridianAExt.differentiable (by simp) _)
      (hPin_cd.differentiable (by simp) _), hPin_q0] at hComp_eq
    have hsurj : Function.Surjective (fderiv ℝ swarmOutwardMeridianAExt z₀) := by
      intro y; obtain ⟨x, hx⟩ := hRHS_bij.2 y
      exact ⟨fderiv ℝ P_in q₀ x, by rw [← ContinuousLinearMap.comp_apply, hComp_eq]; exact hx⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩

/-- **Outward A-Meridian Smooth Cap (`swarmOutwardMeridianA`)**:
A genuine `C^∞`, globally embedded, everywhere regular `SmoothCap4D` for `basisA` solving
BOTH Obstruction 5A and Obstruction 5B! -/
def swarmOutwardMeridianA : SmoothCap4D (swarmModelStage.toThickened.basisA swarmModelIdx0) where
  disc := {
    framing := ⟨fun p => swarmOutwardMeridianAExt (handleToEuc4 p),
      contDiff_swarmOutwardMeridianAExt.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      change swarmOutwardMeridianAExt (handleToEuc4 p.1) = _
      rw [swarmOutwardMeridianAExt_eq_on_boundary p]
      exact swarmModelMeridianA.agrees_boundary p
    disjoint_K := disjoint_empty _
    locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
      swarmOutwardMeridianA_handle_injective h⟩
    extMap := swarmOutwardMeridianAExt
    contMDiff_extMap := contDiff_swarmOutwardMeridianAExt.contMDiff
    extMap_eq := fun _ => rfl
  }
  bij_fderiv := fun p => by
    have hchart : chartAt Euc4 (swarmOutwardMeridianAExt (handleToEuc4 p)) ∘ swarmOutwardMeridianAExt =
        swarmOutwardMeridianAExt := rfl
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (swarmOutwardMeridianAExt (handleToEuc4 p)) ∘
      swarmOutwardMeridianAExt) (handleToEuc4 p))
    rw [hchart]
    exact swarmOutwardMeridianAExt_bijective_fderiv p
  open_disj_bdy := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
    have hq_eq : (swarmModelStage.toThickened.basisA swarmModelIdx0).map q =
        swarmOutwardMeridianAExt (handleToEuc4 q.1) := by
      rw [swarmOutwardMeridianAExt_eq_on_boundary q]; exact (swarmModelMeridianA.agrees_boundary q).symm
    rw [hq_eq] at hEq
    have hpq := swarmOutwardMeridianA_handle_injective hEq.symm
    have h1 : ‖(p.1 : Euc 2)‖ = 1 := by rw [congrArg Prod.fst hpq]; exact mem_sphere_zero_iff_norm.mp q.2
    linarith [mem_ball_zero_iff.mp hp]

/-- **Obstruction 5A Solved (`swarm_geom2B_outwardMeridianA_open_disj_thickening`)**:
The entire open framing (`‖p.1‖ < 1`) of `swarmOutwardMeridianA` is **100% disjoint** from
`swarmModelStage.toThickened.thickening`! -/
theorem swarm_geom2B_outwardMeridianA_open_disj_thickening :
    Disjoint
      (swarmOutwardMeridianA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      swarmModelStage.toThickened.thickening := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hz
  have hle := swarm_oblig2B_modelStage_thickening_norm_sq_le hz
  have hgt := swarm_geom2B_outwardMeridianAExt_open_norm_sq_gt (mem_ball_zero_iff.mp hp)
  change (‖euc4FstCLM (swarmOutwardMeridianAExt (handleToEuc4 p))‖ - 1) ^ 2 +
    (‖euc4SndCLM (swarmOutwardMeridianAExt (handleToEuc4 p))‖ - 1) ^ 2 ≤ 2 / 64 ^ 2 at hle
  linarith

/-- Every point of ANY parallel torus `swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D` lies inside
the radial disk `(R₁ - 1)² + (R₂ - 1)² ≤ 2 / 64²`. -/
lemma swarm_geom2B_parTorusMap_norm_sq_le (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    (‖euc4FstCLM (swarmParTorusMap sgn α ρ z)‖ - 1) ^ 2 +
    (‖euc4SndCLM (swarmParTorusMap sgn α ρ z)‖ - 1) ^ 2 ≤ 2 / 64 ^ 2 := by
  rcases hz with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  unfold swarmParTorusMap
  rw [swarmParStrip4D_on_thick sgn α ρ hθ hφ hv]
  set vf := swarmParFlipV1 sgn v
  have hvf : ‖vf‖ ≤ 1 := by rw [norm_swarmParFlipV1]; exact hv
  set vn := normalStripMap α ρ vf
  have hvn : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα hρ0 hρ hvf
  set θ' := swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ)
  set φ' := swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ)
  have hθ' : ‖θ'‖ = 1 := by dsimp [θ']; rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ]
  have hφ' : ‖φ'‖ = 1 := by dsimp [φ']; rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ]
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 0).trans hvn)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 1).trans hvn)
  have hpn := swarmPsiShift_norms (a4CliffordTwist (torusThickMap θ' φ' vn))
  have htw := a4CliffordTwist_torusThickMap hθ' hφ'
    (abs_lt.mpr ⟨by linarith [hv0.1], by linarith [hv0.2]⟩)
    (abs_lt.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩)
  have hp1 : 0 < 1 + (vn 0 + vn 1) / 64 := by linarith [hv0.1, hv1.1]
  have hp2 : 0 < 1 + (vn 0 - vn 1) / 64 := by linarith [hv0.1, hv1.2]
  have hn1 : ‖euc4FstCLM (swarmPsiShift (a4CliffordTwist (torusThickMap θ' φ' vn)))‖ = 1 + (vn 0 + vn 1) / 64 := by
    rw [hpn.1, htw]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, Real.norm_of_nonneg hp1.le, hθ', mul_one]
  have hn2 : ‖euc4SndCLM (swarmPsiShift (a4CliffordTwist (torusThickMap θ' φ' vn)))‖ = 1 + (vn 0 - vn 1) / 64 := by
    rw [hpn.2, htw]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, Real.norm_of_nonneg hp2.le, hφ', mul_one]
  have hvsq : vn 0 ^ 2 + vn 1 ^ 2 ≤ 1 := by
    have h := EuclideanSpace.norm_sq_eq vn; rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith [norm_nonneg vn]
  rw [hn1, hn2]; nlinarith

/-- **Obstruction 5B Solved (`swarm_geom2B_outwardMeridianA_parSubCap_open_disj_parTorus`)**:
Every open parallel subcap `(swarmOutwardMeridianA.swarmParSubCap sgn ho hρ₀0 hρ₀)` is **100%
disjoint** from EVERY parallel torus `swarmParTorusMap sgn' α ρ '' swarmFullThickTorus4D`! -/
theorem swarm_geom2B_outwardMeridianA_parSubCap_open_disj_parTorus
    (sgn sgn' : Bool) {offset ρ₀ α ρ : ℝ}
    (ho : |offset| ≤ 1 / 2) (hρ₀0 : 0 < ρ₀) (hρ₀ : ρ₀ ≤ 1 / 32)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Disjoint
      ((swarmOutwardMeridianA.swarmParSubCap sgn ho hρ₀0 hρ₀).disc.framing ''
        {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (swarmParTorusMap sgn' α ρ '' swarmFullThickTorus4D) := by
  refine Disjoint.mono_left (swarmOutwardMeridianA.swarmParSubCap_open_subset sgn ho hρ₀0 hρ₀) ?_
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨z, hz, hEq⟩
  have hgt := swarm_geom2B_outwardMeridianAExt_open_norm_sq_gt (mem_ball_zero_iff.mp hp)
  have hle := swarm_geom2B_parTorusMap_norm_sq_le sgn' hα hρ0 hρ hz
  rw [hEq] at hle
  change (‖euc4FstCLM (swarmOutwardMeridianAExt (handleToEuc4 p))‖ - 1) ^ 2 +
    (‖euc4SndCLM (swarmOutwardMeridianAExt (handleToEuc4 p))‖ - 1) ^ 2 ≤ 2 / 64 ^ 2 at hle
  linarith

/-- Geometric clearances of `swarmOutwardMeridianA`: inside `Metric.ball 0 2`, `z 2 > 0 ∧ z 3 > 0`,
disjoint from `ModelWhitneyQuarter`, `swarmModelPuncture`, and `swarmModelMeridianB`! -/
theorem swarm_geom2B_outwardMeridianA_clearances :
    Set.range swarmOutwardMeridianA.disc.framing ⊆ Metric.ball (0 : Euc4) 2 ∧
    Disjoint (Set.range swarmOutwardMeridianA.disc.framing) DiffTop.ModelWhitneyQuarter ∧
    Disjoint (Set.range swarmOutwardMeridianA.disc.framing) (Set.range swarmModelPuncture.framing) ∧
    Disjoint (Set.range swarmOutwardMeridianA.disc.framing) (Set.range swarmModelMeridianB.framing) := by
  have hpos : ∀ p : StandardHandle,
      0 < (swarmOutwardMeridianA.disc.framing p) 2 ∧ 0 < (swarmOutwardMeridianA.disc.framing p) 3 ∧
      1 < ‖euc4SndCLM (swarmOutwardMeridianA.disc.framing p)‖ := fun p => by
    have hw0 : |(p.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.2.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hρ_pos : 0 < outA_rho ‖(p.1 : Euc 2)‖ :=
      lt_of_lt_of_le (by positivity) (outA_rho_bounds (mem_closedBall_zero_iff.mp p.1.2)).1
    have hR2_gt : 1 < outA_R2 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) := by
      unfold outA_R2; linarith [mul_pos hρ_pos (outA_sin_theta_sub_pos (r := ‖(p.1 : Euc 2)‖) hw1)]
    have hR2_pos : 0 < outA_R2 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) := by linarith
    have hcos := cos_swarmShiftAngle_pos_of_abs_le hw0
    have hsin := sin_swarmShiftAngle_pos_of_abs_le hw0
    have hfst : euc4FstCLM (handleToEuc4 p) = p.1.1 := by
      simp [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (handleToEuc4 p) = p.2.1 := by
      simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨?_, ?_, (swarmOutwardMeridianAExt_norms p).2 ▸ hR2_gt⟩
    · change 0 < (swarmOutwardMeridianAExt (handleToEuc4 p)) 2
      have h2 : (swarmOutwardMeridianAExt (handleToEuc4 p)) 2 =
          outA_R2 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) * Real.cos (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
        unfold swarmOutwardMeridianAExt; dsimp only; rw [hfst, hsnd]
        simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
      rw [h2]; exact mul_pos hR2_pos hcos
    · change 0 < (swarmOutwardMeridianAExt (handleToEuc4 p)) 3
      have h3 : (swarmOutwardMeridianAExt (handleToEuc4 p)) 3 =
          outA_R2 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) * Real.sin (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
        unfold swarmOutwardMeridianAExt; dsimp only; rw [hfst, hsnd]
        simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
      rw [h3]; exact mul_pos hR2_pos hsin
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    obtain ⟨hn1, hn2⟩ := swarmOutwardMeridianAExt_norms p
    have hr1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    obtain ⟨hs0, hs1⟩ := outA_s_bounds (norm_nonneg _) hr1
    obtain ⟨hρ_lo, hρ_hi⟩ := outA_rho_bounds hr1
    have hρ0 : 0 ≤ outA_rho ‖(p.1 : Euc 2)‖ := le_trans (by positivity) hρ_lo
    have h1_le : outA_R1 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) ≤ 9 / 8 := by
      unfold outA_R1
      have hc := (abs_le.mp (Real.abs_cos_le_one (outA_theta ‖(p.1 : Euc 2)‖ - (p.2 : Euc 2) 1 / 8))).2
      have hfac : 1 + outA_rho ‖(p.1 : Euc 2)‖ * Real.cos (outA_theta ‖(p.1 : Euc 2)‖ - (p.2 : Euc 2) 1 / 8) ≤ 9 / 8 := by nlinarith
      nlinarith
    have h2_le : outA_R2 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) ≤ 9 / 8 := by
      unfold outA_R2
      have := (abs_le.mp (Real.abs_sin_le_one (outA_theta ‖(p.1 : Euc 2)‖ - (p.2 : Euc 2) 1 / 8))).2; nlinarith
    have hsq : ‖swarmOutwardMeridianAExt (handleToEuc4 p)‖ ^ 2 =
        ‖euc4FstCLM (swarmOutwardMeridianAExt (handleToEuc4 p))‖ ^ 2 +
        ‖euc4SndCLM (swarmOutwardMeridianAExt (handleToEuc4 p))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    change ‖swarmOutwardMeridianAExt (handleToEuc4 p)‖ < 2
    nlinarith [norm_nonneg (swarmOutwardMeridianAExt (handleToEuc4 p)),
      norm_nonneg (euc4FstCLM (swarmOutwardMeridianAExt (handleToEuc4 p))),
      norm_nonneg (euc4SndCLM (swarmOutwardMeridianAExt (handleToEuc4 p)))]
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hW; linarith [(hpos p).2.1, hW.2.2.2]
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
    have h1 := (hpos p).1; have h2 := (swarmModelPuncture_framing_neg q).2; rw [hEq] at h2; linarith
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
    have h1 := (hpos p).2.2; have h2 := swarmModelMeridianB_snd_norm_lt_one q; rw [hEq] at h2
    change ‖euc4SndCLM (swarmOutwardMeridianA.disc.framing p)‖ < 1 at h2; linarith

/-- **Manifold-Level Outward A-Cap Outer-Half Clearance Theorem
(`swarm_geom2B_capA_outwardCollar_disj_ownBody_and_parTorus`)**:
For ANY smooth A-cap `C_A` matching `scaledEmbed ∘ swarmOutwardMeridianA` on `{1/2 ≤ ‖p.1‖}`, BOTH
`C_A` and EVERY parallel subcap `C_A.swarmParSubCap` are unconditionally disjoint on
`{1/2 ≤ ‖p.1‖ < 1}` from BOTH `(Qv.Q.transverseSurface k).body.thickening` AND every lifted parallel
torus `(swarmLiftParTorus Qv hLift k sgn' α ρ).torusMap '' swarmFullThickTorus4D`! -/
theorem swarm_geom2B_capA_outwardCollar_disj_ownBody_and_parTorus
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (k : Qv.Q.S.κ)
    (C_A : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C_A.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmOutwardMeridianA.disc.framing p)) :
    Disjoint
      (C_A.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening ∧
    (∀ (sgn sgn' : Bool) {offset ρ₀ α ρ : ℝ}
      (ho : |offset| ≤ 1 / 2) (hρ₀0 : 0 < ρ₀) (hρ₀ : ρ₀ ≤ 1 / 32)
      (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      Disjoint
        ((C_A.swarmParSubCap sgn ho hρ₀0 hρ₀).disc.framing ''
          {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2})
        ((swarmLiftParTorus Qv hLift k sgn' hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)) := by
  have hInj4 := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
  have hSub4 : ∀ p : StandardHandle, swarmOutwardMeridianA.disc.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
    fun p => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarm_geom2B_outwardMeridianA_clearances.1 ⟨p, rfl⟩))
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp_half, hp_open⟩, rfl⟩ hy
    rw [hColA p hp_half, hLift.body_thickening_eq k] at hy
    rcases hy with ⟨z, hz, hEq⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelStage_thickening_subset_ball2 hz))
    exact Set.disjoint_left.mp swarm_geom2B_outwardMeridianA_open_disj_thickening
      ⟨p, hp_open, rfl⟩ (hInj4 hz4 (hSub4 p) hEq ▸ hz)
  · intro sgn sgn' offset ρ₀ α ρ ho hρ₀0 hρ₀ hα hρ0 hρ
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp_half, hp_open⟩, rfl⟩ ⟨z, hz, hEq⟩
    obtain ⟨e, _, he, hn, _, _⟩ := C_A.swarmParSubCap_handle_control sgn ho hρ₀0 hρ₀
    have hep_half : (1 / 2 : ℝ) ≤ ‖((e p).1 : Euc 2)‖ := by rw [hn p]; exact hp_half
    have hep_open : ((e p).1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (by rw [hn p]; exact mem_ball_zero_iff.mp hp_open)
    rw [he p, hColA (e p) hep_half] at hEq
    change (Qv.Q.cornerChart k).chart.scaledEmbed (swarmParTorusMap sgn' α ρ z) =
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmOutwardMeridianA.disc.framing (e p)) at hEq
    have hz4 : swarmParTorusMap sgn' α ρ z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn' hα hρ0 hρ hz)
    have hpeq := hInj4 hz4 (hSub4 (e p)) hEq
    have hgt := swarm_geom2B_outwardMeridianAExt_open_norm_sq_gt (mem_ball_zero_iff.mp hep_open)
    have hle := swarm_geom2B_parTorusMap_norm_sq_le sgn' hα hρ0 hρ hz
    rw [hpeq] at hle
    change (‖euc4FstCLM (swarmOutwardMeridianAExt (handleToEuc4 (e p)))‖ - 1) ^ 2 +
      (‖euc4SndCLM (swarmOutwardMeridianAExt (handleToEuc4 (e p)))‖ - 1) ^ 2 ≤ 2 / 64 ^ 2 at hle
    linarith

end OutwardMeridianACap

#print axioms swarmOutwardMeridianA
#print axioms swarm_geom2B_outwardMeridianA_open_disj_thickening
#print axioms swarm_geom2B_outwardMeridianA_parSubCap_open_disj_parTorus
#print axioms swarm_geom2B_outwardMeridianA_clearances
#print axioms swarm_geom2B_capA_outwardCollar_disj_ownBody_and_parTorus

end Poincare4DModern.Core
