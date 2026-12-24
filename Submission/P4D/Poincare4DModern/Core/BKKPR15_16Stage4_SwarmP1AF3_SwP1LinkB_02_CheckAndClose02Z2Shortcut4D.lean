/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02S6_ActualReversedDonorCollars4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B0_DonorNormalExpandAndPoleMatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_02B_ArbitraryReflHandleSplice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02G_CappedReceiverInsideFullDonor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01A1_LocalCapReplace4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `SwP1LinkB_02`: Importable Native Exterior Gate & `GPT-V3B-42` `02S6` Real-B Single-Flank Two-Sided Seam Splice
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkB_02_CheckAndClose02Z2Shortcut4D`)

Compact (`≤18 KB`) module delivering two directly importable primitives for the Gap #1 / Gap #2 endgame:
1. **Importable Core Library Export of `NativeExteriorGate` (`#407` #1 & `#410` #1)**:
   - `swP1LinkB02_selective_exterior_same_native_collar_gen`: on any closed obstacle `Z` and any closed
     source exterior `E`, upgrades 2D core avoidance on `E ∩ closedBall 0 (G.r_col y)` + pointwise
     outer-collar avoidance on `G.r_col y ≤ ‖p.1‖ < 1` to full-fiber `Z`-avoidance on `E ∩ OpenD2`
     while preserving the 2D core and outer collar verbatim.
   - `swP1LinkB02_selective_exterior_same_native_collar`: specialization to `Z = v6StepDKbB Qv` for
     caps agreeing with `(G.C y).disc.core` on `E ∩ closedBall 0 (G.r_col y)` and `(G.C y).disc.framing`
     on `G.r_col y ≤ ‖p.1‖` (matching `NativeExteriorGate.lean:261`, directly importable by Gap #1 closers).
2. **`GPT-V3B-42` (`#407` #2) Exact Single-Flank Full-Parameter Seam Verification & Splice (`02S6` + `04B0` + `SwRSplice_02B`)**:
   - `swP1LinkB02_02S6_realBHit_singleFlank_exactTwoSidedSeam_and_splice`: on compiled `02S6` at
     `c = 1/4`, cuts at `j_cut = 1/2 - r_1 ∈ (1/4, 17/64]` (with `r_1 = max (15/64) c_0 < 1/4`
     above the Stage-1 retained-base reserve), matches the `04B0` collar (`r ∈ [r_1, 1/4]`, width
     `1/32 → 1`) + `SwRSplice_02B` (`d = 1/2`, `b_q = sgn p b`, `b_w = false`), proving:
     - exact full-parameter `∀ q : attachingRegion` seam equality,
     - **exact set-theoretic two-sided kept-collar intersection = prescribed seam** (`CapCollar ∩ (A_col '' cdx25B_annulus ∪ D_thin) = Seam`, zero overlap on `j ∈ (j_cut, 9/32]`),
     - smooth regular injective spliced `torusMap` preserving `torusBasisA/BMap` under
       `swRSpliceReflAttach false` and clearing ALL `(S1.T k).stage.toThickened.thickening`,
       `stage3WhitneyObstacle`, `v0AllCapBdy Qv`, and `v6StepDKbB Qv`.
   *(Note per `#408/#409/#410`: global non-reentry outside the local collar `j ∈ [j_cut, 9/32]` requires
   single-corridor exterior entry rather than `02S6`'s unguarded outer disk `j > 9/32`.)*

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

/-! ## Section 1: Importable Native Exterior Gate (`#407` #1 & `#410` #1) -/

section NativeExteriorGate

private theorem swP1LinkB02_relative_thickness {Y : Type} [TopologicalSpace Y]
    (F : Euc 2 × Euc 2 → Y) (hF : Continuous F)
    {Z : Set Y} (hZ : IsClosed Z)
    {A P : Set (Euc 2)} (hA : IsCompact A) (hP : IsClosed P)
    (hcore : ∀ u ∈ A, F (u, 0) ∉ Z)
    (hkeep : ∀ u ∈ A, u ∈ P → ∀ w ∈ closedBall (0 : Euc 2) 1, F (u, w) ∉ Z) :
    ∃ σ : Euc 2 → ℝ, ContDiff ℝ ∞ σ ∧
      (∀ u, 0 < σ u ∧ σ u ≤ 1) ∧ (∀ u ∈ P, σ u = 1) ∧
      (∀ u ∈ A, ∀ w ∈ closedBall (0 : Euc 2) 1, F (u, σ u • w) ∉ Z) := by
  let B := Prod.fst '' ((A ×ˢ closedBall (0 : Euc 2) 1) ∩ F ⁻¹' Z)
  have hB : IsCompact B := ((hA.prod (isCompact_closedBall _ _)).inter_right
    (hZ.preimage hF)).image continuous_fst
  have hdisj : Disjoint P B := by
    rw [Set.disjoint_left]
    rintro u hu ⟨⟨x, w⟩, hx, rfl⟩
    exact hkeep x hx.1.1 hu w hx.1.2 hx.2
  have hinside : A ×ˢ ({0} : Set (Euc 2)) ⊆ F ⁻¹' Zᶜ := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    obtain rfl : w = 0 := hw
    exact hcore _ hu
  obtain ⟨V, W, _, hW, hAV, hzero, hVW⟩ := generalized_tube_lemma hA isCompact_singleton
    (hZ.isOpen_compl.preimage hF) hinside
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds (hzero (Set.mem_singleton 0)))
  let ε := min 1 (r / 2)
  have he : 0 < ε := lt_min zero_lt_one (half_pos hr)
  have he1 : ε ≤ 1 := min_le_left _ _
  have her : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  obtain ⟨t, ht, htr, htP, htB⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    hP hB.isClosed hdisj
  let σ : Euc 2 → ℝ := fun u => 1 - (1 - ε) * t u
  have hσ (u : Euc 2) : 0 < σ u ∧ σ u ≤ 1 := by
    have hb := htr (Set.mem_range_self u)
    have hlo := mul_le_of_le_one_right (sub_nonneg.mpr he1) hb.2
    have hhi := mul_nonneg (sub_nonneg.mpr he1) hb.1
    dsimp [σ]; constructor <;> linarith
  refine ⟨σ, contDiff_const.sub (contDiff_const.mul ht), hσ, fun u hu => ?_, fun u hu w hw => ?_⟩
  · simp [σ, (htP u).mp hu]
  · by_cases hb : u ∈ B
    · have hεu : σ u = ε := by simp [σ, (htB u).mp hb]
      rw [hεu]
      apply hVW
      refine ⟨hAV hu, hsmall ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg he.le]
      exact (mul_le_of_le_one_right he.le (mem_closedBall_zero_iff.mp hw)).trans_lt her
    · intro hhit
      apply hb
      refine ⟨(u, σ u • w), ⟨⟨hu, ?_⟩, hhit⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hσ u).1.le]
      exact (mul_le_of_le_one_right (hσ u).1.le (mem_closedBall_zero_iff.mp hw)).trans (hσ u).2

/-- Fiberwise radial normal scaling `(u, v) ↦ (u, ρ u • v)`. -/
def swP1LinkB02Scale4 (ρ : Euc 2 → ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, ρ (euc4FstCLM z) • euc4SndCLM z)

private theorem swP1LinkB02Scale4_cd {ρ : Euc 2 → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (swP1LinkB02Scale4 ρ) :=
  euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
    ((hρ_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))

private theorem swP1LinkB02Scale4_bij {ρ : Euc 2 → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ u, 0 < ρ u) (z : Euc4) :
    Function.Bijective (fderiv ℝ (swP1LinkB02Scale4 ρ) z) := by
  let invF : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 (euc4FstCLM w, (ρ (euc4FstCLM w))⁻¹ • euc4SndCLM w)
  have hinv_cd : ContDiff ℝ ∞ invF :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (((hρ_cd.comp euc4FstCLM.contDiff).inv fun w => (hρ_pos _).ne').smul euc4SndCLM.contDiff))
  have hleft : ∀ x : Euc4, invF (swP1LinkB02Scale4 ρ x) = x := fun x => by
    have hfst : euc4FstCLM (swP1LinkB02Scale4 ρ x) = euc4FstCLM x := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (swP1LinkB02Scale4 ρ x) = ρ (euc4FstCLM x) • euc4SndCLM x := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [invF]
    rw [hfst, hsnd, smul_smul, inv_mul_cancel₀ (hρ_pos _).ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod x
  have hcomp : (fderiv ℝ invF (swP1LinkB02Scale4 ρ z)).comp
      (fderiv ℝ (swP1LinkB02Scale4 ρ) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (hinv_cd.differentiable (by simp) _)
      ((swP1LinkB02Scale4_cd hρ_cd).differentiable (by simp) z)]
    have hEq : invF ∘ swP1LinkB02Scale4 ρ = id := funext hleft
    rw [hEq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swP1LinkB02Scale4 ρ) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha; exact ha.symm.trans hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private theorem swP1LinkB02_rescale_cap {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {ρ : Euc 2 → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_bd : ∀ u, 0 < ρ u ∧ ρ u ≤ 1)
    (hfix : ∀ u : Euc 2, ‖u‖ = 1 → ρ u = 1) :
    ∃ C' : SmoothCap4D b,
      (∀ z, C'.disc.extMap z = C.disc.extMap (swP1LinkB02Scale4 ρ z)) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ p : StandardHandle, ρ p.1.1 = 1 → C'.disc.framing p = C.disc.framing p) ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing := by
  let S := swP1LinkB02Scale4 ρ
  have hρ_bounds (u : Euc 2) : 0 ≤ ρ u ∧ ρ u ≤ 1 := ⟨(hρ_bd u).1.le, (hρ_bd u).2⟩
  let fExt : Euc4 → M := C.disc.extMap ∘ S
  have hfExt_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fExt :=
    C.disc.contMDiff_extMap.comp (swP1LinkB02Scale4_cd hρ_cd).contMDiff
  have hSp_handle (p : StandardHandle) :
      ∃ q : StandardHandle, q.1 = p.1 ∧ S (handleToEuc4 p) = handleToEuc4 q := by
    let q : StandardHandle :=
      (p.1, ⟨ρ p.1.1 • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ_bounds p.1.1).1]
        nlinarith [(hρ_bounds p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
    refine ⟨q, rfl, ?_⟩
    simp [S, swP1LinkB02Scale4, handleToEuc4, q, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hbij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) (handleToEuc4 p)) := fun p => by
    obtain ⟨q, _, hSq⟩ := hSp_handle p
    have hD1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (S (handleToEuc4 p))) ∘ C.disc.extMap)
        (S (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ S (handleToEuc4 p) :=
      (swP1LinkB02Scale4_cd hρ_cd).differentiable (by simp) _
    change Function.Bijective
      (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (S (handleToEuc4 p))) ∘ C.disc.extMap) ∘ S) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hD1 hD2]
    exact (hSq ▸ C.bij_fderiv q).comp (swP1LinkB02Scale4_bij hρ_cd (fun u => (hρ_bd u).1) (handleToEuc4 p))
  let C' : SmoothCap4D b :=
    { disc :=
        { framing := ⟨fun p => fExt (handleToEuc4 p),
            hfExt_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := fun p => by
            change C.disc.extMap (S (handleToEuc4 p.1)) = b.map p
            have hS1 : S (handleToEuc4 p.1) = handleToEuc4 p.1 := by
              simp [S, swP1LinkB02Scale4, handleToEuc4, euc4FstCLM, euc4SndCLM,
                euc4ToEuc2Prod_euc2ProdToEuc4, hfix _ (mem_sphere_zero_iff_norm.mp p.2)]
            rw [hS1, C.disc.extMap_eq, C.disc.agrees_boundary]
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
            obtain ⟨q, _, hSq⟩ := hSp_handle p
            change C.disc.extMap (S (handleToEuc4 p)) ∈ K at hK
            rw [hSq, C.disc.extMap_eq] at hK
            exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, rfl⟩ hK
          locally_injective := fun p => by
            obtain ⟨V, hVp, hVinj⟩ := swFPatch_locally_inj_of_bijective_fderiv isOpen_univ
              (Set.mem_univ (handleToEuc4 p)) hfExt_cd.contMDiffOn (hbij p)
            refine ⟨handleToEuc4 ⁻¹' V, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hVp,
              fun x hx y hy hEq => isEmbedding_handleToEuc4.injective (hVinj hx hy hEq)⟩
          extMap := fExt
          contMDiff_extMap := hfExt_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hbij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        obtain ⟨q, hq1, hSq⟩ := hSp_handle p
        change C.disc.extMap (S (handleToEuc4 p)) ∈ Set.range b.map at hb
        rw [hSq, C.disc.extMap_eq] at hb
        exact Set.disjoint_left.mp C.open_disj_bdy
          ⟨q, by change (q.1 : Euc 2) ∈ OpenD2; rw [hq1]; exact hp, rfl⟩ hb }
  refine ⟨C', fun _ => rfl, ?_, ?_, ?_⟩
  · intro u
    change C.disc.extMap (S (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) = _
    have h0 : S (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [S, swP1LinkB02Scale4, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h0, C.disc.extMap_eq]; rfl
  · intro p hp
    change C.disc.extMap (S (handleToEuc4 p)) = _
    have hp' : S (handleToEuc4 p) = handleToEuc4 p := by
      simp [S, swP1LinkB02Scale4, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hp]
    rw [hp', C.disc.extMap_eq]
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, _, hSq⟩ := hSp_handle p
    exact ⟨q, by change C.disc.framing q = C.disc.extMap (S (handleToEuc4 p)); rw [hSq, C.disc.extMap_eq]⟩

/-- **Generalized Selective Exterior Gate with Extra Keep Set (`swP1LinkB02_selective_exterior_same_native_collar_gen`)**:
For any closed obstacle `Z`, any closed exterior `E ⊆ Euc 2`, any closed preserve-region `P_keep ⊆ Euc 2`
(e.g. puncture-rim collars `⋃ j, closedBall (u_p j) ((1 + ε j) * δ j)` per `#416` #2!), and any collar radius
`r_c < 1`, upgrades 2D core avoidance on `E ∩ closedBall 0 r_c` + full-fiber avoidance on
`(P_keep ∩ E ∩ closedBall 0 r_c) ∪ {r_c ≤ ‖u‖ < 1}` to full-fiber `Z`-avoidance on `E ∩ OpenD2`,
keeping the 2D core, outer collar, framing envelope, AND verbatim `σ u = 1` on ALL of `P_keep ∪ {r_c ≤ ‖u‖}`! -/
theorem swP1LinkB02_selective_exterior_same_native_collar_gen
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {Z : Set M} (hZ : IsClosed Z) {E P_keep : Set (Euc 2)} (hE : IsClosed E) (hPkeep : IsClosed P_keep)
    {r_c : ℝ} (hr_c1 : r_c < 1)
    (hcore : ∀ u : ClosedD2, u.1 ∈ E → ‖u.1‖ ≤ r_c → C.disc.core u ∉ Z)
    (hkeep_in : ∀ p : StandardHandle, p.1.1 ∈ P_keep → p.1.1 ∈ E → ‖p.1.1‖ ≤ r_c → C.disc.framing p ∉ Z)
    (hcollar : ∀ p : StandardHandle, r_c ≤ ‖p.1.1‖ → ‖p.1.1‖ < 1 → C.disc.framing p ∉ Z) :
    ∃ (C' : SmoothCap4D b) (σ : Euc 2 → ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ u, 0 < σ u ∧ σ u ≤ 1) ∧
      (∀ u, u ∈ P_keep ∨ r_c ≤ ‖u‖ → σ u = 1) ∧
      (∀ z, C'.disc.extMap z = C.disc.extMap (swP1LinkB02Scale4 σ z)) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ p : StandardHandle, p.1.1 ∈ P_keep ∨ r_c ≤ ‖p.1.1‖ → C'.disc.framing p = C.disc.framing p) ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ u ∈ E, ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ Z) := by
  let A := closedBall (0 : Euc 2) r_c ∩ E
  let Keep := P_keep ∪ {u : Euc 2 | r_c ≤ ‖u‖}
  let F : Euc 2 × Euc 2 → M := fun p => C.disc.extMap (euc2ProdToEuc4 p)
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right hE
  have hKeep : IsClosed Keep := hPkeep.union (isClosed_le continuous_const continuous_norm)
  have hF : Continuous F := C.disc.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous
  have hnative (u : Euc 2) (hlo : r_c ≤ ‖u‖) (hlt : ‖u‖ < 1) (v : ClosedD2) :
      F (u, v.1) ∉ Z := by
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hlt.le⟩
    change C.disc.extMap (handleToEuc4 (uD, v)) ∉ Z
    rw [C.disc.extMap_eq]
    exact hcollar (uD, v) hlo hlt
  have hcoreA (u : Euc 2) (hu : u ∈ A) : F (u, 0) ∉ Z := by
    have hur := mem_closedBall_zero_iff.mp hu.1
    have hu1 := hur.trans_lt hr_c1
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩
    change C.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ Z
    rw [C.disc.extMap_eq]
    exact hcore uD hu.2 hur
  have hkeepA (u : Euc 2) (hu : u ∈ A) (hku : u ∈ Keep) (w : Euc 2)
      (hw : w ∈ closedBall (0 : Euc 2) 1) : F (u, w) ∉ Z := by
    have hur := mem_closedBall_zero_iff.mp hu.1
    rcases hku with hp | hrc
    · let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (hur.trans hr_c1.le)⟩
      change C.disc.extMap (handleToEuc4 (uD, ⟨w, hw⟩)) ∉ Z
      rw [C.disc.extMap_eq]
      exact hkeep_in (uD, ⟨w, hw⟩) hp hu.2 hur
    · exact hnative u hrc (hur.trans_lt hr_c1) ⟨w, hw⟩
  obtain ⟨σ, hσ, hsb, hfix, hclear⟩ := swP1LinkB02_relative_thickness F hF hZ
    hA hKeep hcoreA hkeepA
  obtain ⟨C', hext, hcore', hframe, hsub⟩ := swP1LinkB02_rescale_cap C hσ hsb
    (fun u hu => hfix u (Or.inr (show r_c ≤ ‖u‖ by rw [hu]; exact hr_c1.le)))
  refine ⟨C', σ, hσ, hsb, hfix, hext, hcore', fun p hp => hframe p (hfix _ hp), hsub, ?_⟩
  intro u hE_u hu1 v
  rw [hext]
  change C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (u, v.1)),
    σ (euc4FstCLM (euc2ProdToEuc4 (u, v.1))) • euc4SndCLM (euc2ProdToEuc4 (u, v.1)))) ∉ Z
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4]
  by_cases hr : ‖u‖ ≤ r_c
  · exact hclear u ⟨mem_closedBall_zero_iff.mpr hr, hE_u⟩ v.1 v.2
  · have hrc : r_c ≤ ‖u‖ := le_of_not_ge hr
    rw [hfix _ (Or.inr hrc), one_smul]
    exact hnative u hrc hu1 v

variable [SecondCountableTopology M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

private theorem swP1LinkB02_native_outer_collar_bB
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (p : StandardHandle) (hlo : G.r_col y ≤ ‖p.1.1‖) (hlt : ‖p.1.1‖ < 1) :
    (G.C y).disc.framing p ∉ v6StepDKbB Qv := by
  have hhalf := (G.hr_col y).1.trans hlo
  rw [G.collar y p hlo]
  obtain ⟨k, ⟨j, hp⟩⟩ := y
  cases j with
  | inl j =>
    let l := S1.parTorusLabel k (j.cast (sep.hG_eq k)) hp
    let s := S1.parTorusSgn k (j.cast (sep.hG_eq k)) hp
    have hb := S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hp
    obtain ⟨u, w, _, _, hu, _, he⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capA l) s
      (extra05E_abs_eight_le_half hb.1) hb.2.1 hb.2.2 p
    change (sep.C_parA k j hp).disc.framing p ∉ _
    rw [(sep.hCpar_collar k j hp p hhalf).1, he]
    intro hm
    obtain ⟨m, q, hq⟩ := Set.mem_iUnion.mp hm
    have hbody : (oc.toF3S2.clean.capA l).disc.framing (u, w) ∈
        (Qv.Q.transverseSurface m).body.thickening :=
      hq ▸ (Qv.Q.transverseSurface m).body.basisB_subset _ ⟨q, rfl⟩
    by_cases hl : l = m
    · subst m; exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_open_disj_own_body l)
        ⟨(u, w), mem_ball_zero_iff.mpr (hu.trans_lt hlt), rfl⟩ hbody
    · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_foreign_body l m hl) ⟨(u, w), rfl⟩ hbody
  | inr j =>
    let l := S1.parTorusLabel k (j.cast (sep.hG_eq k)) hp
    let s := S1.parTorusSgn k (j.cast (sep.hG_eq k)) hp
    have hb := S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hp
    obtain ⟨u, w, _, _, hu, _, he⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l) s
      (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 p
    change (sep.C_parB k j hp).disc.framing p ∉ _
    rw [(sep.hCpar_collar k j hp p hhalf).2, he]
    intro hm
    obtain ⟨m, q, hq⟩ := Set.mem_iUnion.mp hm
    have hbody : (oc.toF3S2.clean.capB l).disc.framing (u, w) ∈
        (Qv.Q.transverseSurface m).body.thickening :=
      hq ▸ (Qv.Q.transverseSurface m).body.basisB_subset _ ⟨q, rfl⟩
    by_cases hl : l = m
    · subst m; exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_open_disj_own_body l)
        ⟨(u, w), mem_ball_zero_iff.mpr (hu.trans_lt hlt), rfl⟩ hbody
    · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_foreign_body l m hl) ⟨(u, w), rfl⟩ hbody

/-- **Importable `NativeExteriorGate.lean:261` + `#416` #2 Puncture-Rim Drop-In (`swP1LinkB02_selective_exterior_same_native_collar`)**:
For any branch `y`, any closed exterior `E ⊆ Euc 2`, any closed preserve-region `P_keep ⊆ Euc 2`
(e.g. `∅` or puncture-rim collars `⋃ j, closedBall (u_p j) ((1 + ε j) * δ j)` where full fibers
already avoid `v6StepDKbB Qv`), and any cap `C : SmoothCap4D (s2bParBdry y)` agreeing with
`(G.C y).disc.core` on `E ∩ closedBall 0 (G.r_col y)` and with `(G.C y).disc.framing` on
`G.r_col y ≤ ‖p.1‖`, yields a rescaled cap `C'` keeping the core, `P_keep`, outer collar, and
framing envelope while clearing full-width `v6StepDKbB Qv` on ALL of `E ∩ OpenD2`. -/
theorem swP1LinkB02_selective_exterior_same_native_collar
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (C : SmoothCap4D (s2bParBdry y)) {E P_keep : Set (Euc 2)} (hE : IsClosed E) (hPkeep : IsClosed P_keep)
    (hcore : ∀ u : ClosedD2, u.1 ∈ E → ‖u.1‖ ≤ G.r_col y → C.disc.core u = (G.C y).disc.core u)
    (hkeep_in : ∀ p : StandardHandle, p.1.1 ∈ P_keep → p.1.1 ∈ E → ‖p.1.1‖ ≤ G.r_col y →
      C.disc.framing p ∉ v6StepDKbB Qv)
    (hcoll : ∀ p : StandardHandle, G.r_col y ≤ ‖p.1.1‖ →
      C.disc.framing p = (G.C y).disc.framing p) :
    ∃ (C' : SmoothCap4D (s2bParBdry y)) (σ : Euc 2 → ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ u, 0 < σ u ∧ σ u ≤ 1) ∧
      (∀ u, u ∈ P_keep ∨ G.r_col y ≤ ‖u‖ → σ u = 1) ∧
      (∀ z, C'.disc.extMap z = C.disc.extMap (swP1LinkB02Scale4 σ z)) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ p : StandardHandle, p.1.1 ∈ P_keep → C'.disc.framing p = C.disc.framing p) ∧
      (∀ p : StandardHandle, G.r_col y ≤ ‖p.1.1‖ → C'.disc.framing p = (G.C y).disc.framing p) ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ u ∈ E, ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) := by
  obtain ⟨C', σ, hσ, hsb, hfix, hext, hcore', hframe, hsub, hclear⟩ :=
    swP1LinkB02_selective_exterior_same_native_collar_gen C (bdyV2_v6StepDKbB_isClosed Qv) hE hPkeep
      (G.hr_col y).2
      (fun u hu hr => by
        rw [hcore u hu hr]
        exact cdxSolUltra_actual_generic_openCore_clear_fullB (G := G) y u (hr.trans_lt (G.hr_col y).2))
      hkeep_in
      (fun p hlo hlt => by
        rw [hcoll p hlo]
        exact swP1LinkB02_native_outer_collar_bB sep G y p hlo hlt)
  exact ⟨C', σ, hσ, hsb, hfix, hext, hcore', fun p hp => hframe p (Or.inl hp),
    fun p hp => (hframe p (Or.inr hp)).trans (hcoll p hp), hsub, hclear⟩

end NativeExteriorGate

/-! ## Section 2: `GPT-V3B-42` Exact Real-B Single-Flank Two-Sided Seam & Splice (`02S6` + `04B0` + `SwRSplice_02B`) -/

section RealBSingleFlankSeam

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

private lemma swP1LinkB02_torusNormalScale_torusChordMap
    {d : ℝ} {q v : Euc 2} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    torusNormalScale d (torusChordMap (euc2ProdToEuc4 (q, v))) =
      torusChordMap (euc2ProdToEuc4 (q, d • v)) := by
  have hcoord (i : Fin 2) : |q i| ≤ 1 :=
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le q i : |q i| ≤ ‖q‖).trans hq
  have h0 : ‖chordS1 (q 0)‖ = 1 := norm_chordS1 ((hcoord 0).trans (by norm_num))
  have h1 : ‖chordS1 (q 1)‖ = 1 := norm_chordS1 ((hcoord 1).trans (by norm_num))
  have hEq (w : Euc 2) : torusChordMap (euc2ProdToEuc4 (q, w)) =
      torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) w := by
    unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hEq v, hEq (d • v), torusNormalScale_torusThickMap h0 h1 hv]

private lemma swP1LinkB02_halfScale_mem_full {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    torusNormalScale (1 / 2) z ∈ swarmFullThickTorus4D := by
  rcases hz with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  rw [torusNormalScale_torusThickMap hθ hφ hv]
  exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ, by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith, rfl⟩

/-- **`GPT-V3B-42` (`#407` #2) Real B-Hit Single-Flank Exact Two-Sided Seam & Splice**:
On compiled `02S6` at `c = 1/4` (`|j - 1/4| ≤ 1/32`, `width = 1/64`), for EVERY actual crossing
`p : S2BPuncIdx Sel` and flank `b : Bool`, cuts at `j_cut = 1/2 - r_1 ∈ (1/4, 17/64]` (where
`r_1 = max (15/64) c_0 ∈ [15/64, 1/4)` clears Stage-1's retained base), attaches the `04B0` collar
`A_col` (`r ∈ [r_1, 1/4]`, width `1/32 → 1`) and splices it onto `((R b).torus p)` via `SwRSplice_02B`
(`d = 1/2`, `b_q = sgn p b`, `b_w = false`), proving:
1. Exact full-parameter `∀ q : attachingRegion` seam equality between `(B p.1)` at puncture radius
   `a p b * j_cut`, `A_col` at `‖w‖ = 1`, and the spliced `torusMap`;
2. **Exact set-theoretic two-sided kept-collar intersection = prescribed seam**:
   `CapCollar ∩ (A_col.F '' cdx25B_annulus ∪ D_thin) = Seam` (zero overlap on `j ∈ (j_cut, 9/32]`);
3. Smooth regular injective `torusMap` preserving `torusBasisAMap/BMap` under `swRSpliceReflAttach false`,
   staying inside `((R b).torus p).torusMap '' swarmFullThickTorus4D`, and clearing ALL
   `(S1.T k).stage.toThickened.thickening`, `stage3WhitneyObstacle`, `v0AllCapBdy Qv`, and `v6StepDKbB Qv`. -/
theorem swP1LinkB02_02S6_realBHit_singleFlank_exactTwoSidedSeam_and_splice
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (hBanks : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (θ₀ limit : S2BPuncIdx Sel → ℝ) (hlim : ∀ p, 0 < limit p) :
    ∃ (B : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Bool → ClosedD2)
      (sgn : S2BPuncIdx Sel → Bool → Bool) (a : S2BPuncIdx Sel → Bool → ℝ),
      (∀ p, 0 < s p ∧ s p < limit p) ∧
      (∀ p, (w p true).1 = p.2.1.1 + s p • (WithLp.toLp 2 ![0, 1] : Euc 2) ∧
        (w p false).1 = p.2.1.1 - s p • (WithLp.toLp 2 ![0, 1] : Euc 2)) ∧
      (∀ p b, 0 < a p b ∧ a p b * (5 / 16) < s p / 8 ∧ ‖(w p b).1‖ + a p b * (5 / 16) < G.r_col p.1) ∧
      (∀ p, ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 4 ∧ ∀ v : ClosedD2,
        (B p.1).disc.framing (p.2.1, v) = swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
          (Real.arcsin (-(8 * D.num.offset p))) (θ₀ p) e (WithLp.toLp 2 ![1, 0, v.1 0, v.1 1])) ∧
      ∀ (p : S2BPuncIdx Sel) (b : Bool),
        let T := (R b).torus p
        let F_donor := T.torusMap ∘ torusNormalScale (1 / 2)
        let D_thin := F_donor '' modelPuncturedTorus4D
        ∃ (r_1 j_cut : ℝ) (A_col : Cdx25B2RegularAnnulus M)
          (torusMap : Euc4 → M) (torusOpenDom : Set Euc4),
          (15 / 64 : ℝ) ≤ r_1 ∧ r_1 < 1 / 4 ∧
          j_cut = 1 / 2 - r_1 ∧ (1 / 4 : ℝ) < j_cut ∧ j_cut ≤ 17 / 64 ∧
          IsOpen torusOpenDom ∧ modelPuncturedTorus4D ⊆ torusOpenDom ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom ∧
          (∀ z ∈ torusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z)) ∧
          Set.InjOn torusMap modelPuncturedTorus4D ∧
          -- 1. Full-parameter `∀ q : attachingRegion` seam identity:
          (∀ q : attachingRegion,
            (B p.1).disc.extMap (euc2ProdToEuc4 ((w p b).1 + (a p b * j_cut) • q.1.1.1, q.1.2.1)) =
              A_col.F (handleToEuc4 q.1) ∧
            A_col.F (handleToEuc4 q.1) =
              torusMap (torusThickMap
                (SwarmV5.swarmNeckSeamParam (sgn p b) ⟨q.1.1.1, q.2⟩).1.1.1
                (SwarmV5.swarmNeckSeamParam (sgn p b) ⟨q.1.1.1, q.2⟩).1.2.1
                q.1.2.1)) ∧
          -- 2. Exact set-theoretic two-sided kept-collar intersection = prescribed seam:
          let CapCollar : Set M :=
            {y | ∃ (j : ℝ) (u : BoundaryS1) (v : ClosedD2), j ∈ Icc j_cut (9 / 32) ∧
              y = (B p.1).disc.extMap (euc2ProdToEuc4 ((w p b).1 + a p b • (j • u.1), v.1))}
          let Seam : Set M :=
            {y | ∃ q : attachingRegion,
              y = (B p.1).disc.extMap (euc2ProdToEuc4 ((w p b).1 + (a p b * j_cut) • q.1.1.1, q.1.2.1))}
          CapCollar ∩ (A_col.F '' cdx25B_annulus ∪ D_thin) = Seam ∧
          -- 3. Verbatim basis preservation & full obstacle clearances:
          (∀ q : attachingRegion, torusMap (torusBasisAMap q) = F_donor (torusBasisAMap (swRSpliceReflAttach false q))) ∧
          (∀ q : attachingRegion, torusMap (torusBasisBMap q) = F_donor (torusBasisBMap (swRSpliceReflAttach false q))) ∧
          torusMap '' modelPuncturedTorus4D ⊆ T.torusMap '' swarmFullThickTorus4D ∧
          (∀ k, Disjoint (torusMap '' modelPuncturedTorus4D) (S1.T k).stage.toThickened.thickening) ∧
          Disjoint (torusMap '' modelPuncturedTorus4D) (stage3WhitneyObstacle P Qv.Q.S.F' ∪ v0AllCapBdy Qv) ∧
          Disjoint (torusMap '' modelPuncturedTorus4D) (v6StepDKbB Qv) := by
  classical
  obtain ⟨B, s, w, sgn, a, hs, hw, ha, hCenter, hRev⟩ :=
    cdxAstraV3B_actual_reversed_donor_collars hCorner D R hBanks
      (fun _ _ => (1 / 4 : ℝ)) (fun _ _ => by norm_num) (fun _ _ => le_rfl) θ₀ limit hlim
  refine ⟨B, s, w, sgn, a, hs, hw, ha, hCenter, ?_⟩
  intro p b T F_donor D_thin
  let H := F_donor ∘ torusChordMap
  have hD_sub : D_thin ⊆ T.torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, torusNormalScale_mem_torus (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hz, rfl⟩
  obtain ⟨a_res, ha_res0, ha_res_lt, _, _, hSt_res, hW_res, _⟩ :=
    cdxUltra25_transfer_reserved_actual_rim T
      (fun k => ((R b).properties.2.2.1 p k).mono_left hD_sub) ((R b).properties.2.2.2.2.1 p)
  let c₀ : ℝ := 3 / 16 + a_res
  have hc₀_lt : c₀ < 1 / 4 := by dsimp only [c₀]; linarith
  have hc₀_sq : a_res ≤ c₀ ^ 2 := by
    have hmul := mul_nonneg (show (0 : ℝ) ≤ 1 / 16 - a_res by linarith) (show (0 : ℝ) ≤ 9 / 16 - a_res by linarith)
    dsimp only [c₀]; nlinarith
  let r_1 : ℝ := max (15 / 64 : ℝ) c₀
  let j_cut : ℝ := 1 / 2 - r_1
  have hr1_ge15 : (15 / 64 : ℝ) ≤ r_1 := le_max_left _ _
  have hr1_gec0 : c₀ ≤ r_1 := le_max_right _ _
  have hr1_pos : (0 : ℝ) < r_1 := lt_of_lt_of_le (by norm_num) hr1_ge15
  have hr1_lt : r_1 < 1 / 4 := max_lt (by norm_num) hc₀_lt
  have hj_gt : (1 / 4 : ℝ) < j_cut := by dsimp only [j_cut]; linarith
  have hj_le : j_cut ≤ 17 / 64 := by dsimp only [j_cut]; linarith
  have hc₀_pos : (0 : ℝ) < c₀ := by dsimp only [c₀]; linarith
  have ha_le_r1sq : a_res ≤ r_1 ^ 2 := hc₀_sq.trans (by nlinarith [hr1_gec0, hr1_pos, hc₀_pos])
  -- Construct `04B0` normal-expansion collar on `r ∈ [r_1, 1/4]`, width `1/32 → 1`:
  obtain ⟨A_col, hIn_col, hOut_col, hCol_sub, hCol_full, hCol_disj⟩ :=
    sub24Prot_04B0_donor_collar_expand T hr1_pos hr1_lt (by norm_num : (0 : ℝ) < 1 / 32)
      (by norm_num : (1 / 32 : ℝ) ≤ 1) (sgn p b) false
  -- `B p.1` on the collar `j ∈ [j_cut, 9/32]` evaluates verbatim to `H ((1/2 - j) • refl u, (1/32) • refl v)`:
  have hB_eval (j : ℝ) (hj : j ∈ Icc j_cut (9 / 32)) (u : BoundaryS1) (v : ClosedD2) :
      (B p.1).disc.extMap (euc2ProdToEuc4 ((w p b).1 + a p b • (j • u.1), v.1)) =
        H (euc2ProdToEuc4 ((1 / 2 - j) • tgReflX2D (sgn p b) u.1, (1 / 32 : ℝ) • tgReflX2D false v.1)) := by
    have hj_band : |j - 1 / 4| ≤ (1 / 4 : ℝ) / 8 := abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
    have hR := hRev p b u v j hj_band
    have h12 : (2 : ℝ) * (1 / 4) - j = 1 / 2 - j := by ring
    have h16 : (1 / 4 : ℝ) / 16 = 1 / 64 := by norm_num
    rw [h12, h16] at hR
    have hq_norm : ‖(1 / 2 - j) • tgReflX2D (sgn p b) u.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hj.2]), tgReflX2D_norm,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]; linarith [hj.1]
    have hv_norm : ‖(1 / 32 : ℝ) • tgReflX2D false v.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32), tgReflX2D_norm]
      linarith [mem_closedBall_zero_iff.mp v.2]
    have hscale : ((1 / 2 : ℝ) • ((1 / 32 : ℝ) • tgReflX2D false v.1)) =
        (1 / 64 : ℝ) • tgReflX2D false v.1 := by rw [smul_smul]; norm_num
    rw [hR]
    change T.torusMap _ = T.torusMap (torusNormalScale (1 / 2) (torusChordMap _))
    rw [swP1LinkB02_torusNormalScale_torusChordMap hq_norm hv_norm, hscale]
  -- Exact seam identity at `j = j_cut`:
  have hSeam_in (q : attachingRegion) :
      (B p.1).disc.extMap (euc2ProdToEuc4 ((w p b).1 + (a p b * j_cut) • q.1.1.1, q.1.2.1)) =
        A_col.F (handleToEuc4 q.1) := by
    let uS : BoundaryS1 := ⟨q.1.1.1, q.2⟩
    have hev := hB_eval j_cut ⟨le_rfl, by linarith⟩ uS q.1.2
    rw [smul_smul] at hev
    rw [hev, hIn_col q]
    have hmr : (1 / 2 : ℝ) - j_cut = r_1 := by dsimp only [j_cut]; ring
    rw [hmr]
  -- Obstacle clearance of `D_thin ∪ A_col.F '' cdx25B_annulus`:
  have hCol_lit : A_col.F '' cdx25B_annulus ⊆ H '' cdxUltra25_literalDonorCollarDom a_res := by
    rintro _ hx
    obtain ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩ := hCol_sub hx
    refine ⟨z, ⟨ha_le_r1sq.trans ?_, hz2, hzv⟩, rfl⟩
    nlinarith [hz1, hr1_pos]
  have hTot_sub : D_thin ∪ A_col.F '' cdx25B_annulus ⊆ D_thin ∪ H '' cdxUltra25_literalDonorCollarDom a_res :=
    union_subset_union_right _ hCol_lit
  have hTot_stage (k : Qv.Q.S.κ) :
      Disjoint (D_thin ∪ A_col.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening :=
    (hSt_res k).mono_left hTot_sub
  have hTot_bdy : Disjoint (D_thin ∪ A_col.F '' cdx25B_annulus) (v0AllCapBdy Qv) :=
    hW_res.mono_left hTot_sub
  -- Open smoothing room `V_seam` strictly inside `interior (T.torusMap '' swarmFullThickTorus4D)` and clear of all obstacles:
  let O_all : Set M :=
    (⋃ k, (S1.T k).stage.toThickened.thickening) ∪ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ v0AllCapBdy Qv)
  have hO_cl : IsClosed O_all :=
    ((s2b_stage1_thickening_lf S1).isClosed_iUnion fun k =>
      (S1.T k).stage.toThickened.isCompact_thickening.isClosed).union
      (Qv.Q.S.isClosed_obstacleW.union (v0AllCapBdy_isClosed Qv))
  let V_seam : Set M := interior (T.torusMap '' swarmFullThickTorus4D) \ O_all
  have hV_open : IsOpen V_seam := isOpen_interior.sdiff hO_cl
  have hV_rim (q : attachingRegion) : H (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_seam := by
    have hqn : ‖(1 / 4 : ℝ) • q.1.1.1‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hm : torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ modelPuncturedTorus4D :=
      torusChordMap_mem_modelPuncturedTorus4D
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hqn])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hqn]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2)
    have hD_mem : H (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ D_thin := ⟨_, hm, rfl⟩
    refine ⟨cdxSolUltra_halfModel_image_mem_fullInterior T.torusMap T.htor_open T.htor_dom_full
      T.htor_cd T.htor_bij hm, ?_⟩
    rintro (hS | (hK | hW))
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hS
      exact disjoint_left.mp (hTot_stage k) (Or.inl hD_mem) hk
    · exact disjoint_left.mp T.disjoint_obstacle
        (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D (hD_sub hD_mem)) hK
    · exact disjoint_left.mp hTot_bdy (Or.inl hD_mem) hW
  -- Splice `A_col` onto `T` via `SwRSplice_02B`:
  obtain ⟨torusMap, torusOpenDom, hU_open, hDom, hcd, hbij, hinj, hseam_tor, _, hBasA, hBasB, hImg, _⟩ :=
    swRSplice_glue_annulus_onto_thinDonor_torusMap_bw T (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (sgn p b) false A_col hOut_col hCol_disj hV_open hV_rim
  have hImg_full : torusMap '' modelPuncturedTorus4D ⊆ T.torusMap '' swarmFullThickTorus4D := by
    intro y hy
    rcases hImg hy with (hA | hV) | hD
    · exact hCol_full hA
    · exact interior_subset hV.1
    · exact image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D (hD_sub hD)
  have hImg_clear_O : Disjoint (torusMap '' modelPuncturedTorus4D) O_all := by
    rw [Set.disjoint_left]
    intro y hy hO
    rcases hImg hy with (hA | hV) | hD
    · rcases hO with hS | (hK | hW)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hS
        exact disjoint_left.mp (hTot_stage k) (Or.inr hA) hk
      · exact disjoint_left.mp T.disjoint_obstacle (hCol_full hA) hK
      · exact disjoint_left.mp hTot_bdy (Or.inr hA) hW
    · exact hV.2 hO
    · rcases hO with hS | (hK | hW)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hS
        exact disjoint_left.mp (hTot_stage k) (Or.inl hD) hk
      · exact disjoint_left.mp T.disjoint_obstacle
          (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D (hD_sub hD)) hK
      · exact disjoint_left.mp hTot_bdy (Or.inl hD) hW
  refine ⟨r_1, j_cut, A_col, torusMap, torusOpenDom, hr1_ge15, hr1_lt, rfl, hj_gt, hj_le,
    hU_open, hDom, hcd, hbij, hinj,
    fun q => ⟨hSeam_in q, hseam_tor q⟩, ?_, hBasA, hBasB, hImg_full,
    fun k => hImg_clear_O.mono_right ((subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans subset_union_left),
    hImg_clear_O.mono_right subset_union_right,
    hImg_clear_O.mono_right (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy.trans (subset_union_right.trans subset_union_right))⟩
  -- Exact set-theoretic two-sided intersection `CapCollar ∩ (A_col '' cdx25B_annulus ∪ D_thin) = Seam`:
  ext y
  constructor
  · rintro ⟨⟨j, u, v, hj, rfl⟩, hDon⟩
    have hjeq : j = j_cut := by
      by_contra hne
      have hjgt : j_cut < j := lt_of_le_of_ne hj.1 (Ne.symm hne)
      have hr_lt : 1 / 2 - j < r_1 := by dsimp only [j_cut] at hjgt; linarith
      have hr_pos : (0 : ℝ) < 1 / 2 - j := by linarith [hj.2]
      let z₀ : Euc4 := euc2ProdToEuc4 ((1 / 2 - j) • tgReflX2D (sgn p b) u.1, (1 / 32 : ℝ) • tgReflX2D false v.1)
      have hz₀_fst : ‖(euc4ToEuc2Prod z₀).1‖ = 1 / 2 - j := by
        simp only [z₀, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr_pos.le,
          tgReflX2D_norm, mem_sphere_zero_iff_norm.mp u.2, mul_one]
      have hz₀_snd : ‖(euc4ToEuc2Prod z₀).2‖ ≤ 1 / 32 := by
        simp only [z₀, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32), tgReflX2D_norm]
        linarith [mem_closedBall_zero_iff.mp v.2]
      have hf₀ : torusChordMap z₀ ∈ swarmFullThickTorus4D := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₀]
        exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D
          (by change ‖(euc4ToEuc2Prod z₀).1‖ ≤ 1; rw [hz₀_fst]; linarith)
          (by change ‖(euc4ToEuc2Prod z₀).2‖ ≤ 1; linarith [hz₀_snd])
      have hev := hB_eval j hj u v
      rw [hev] at hDon
      rcases hDon with hA | hD
      · obtain ⟨z₁, ⟨hz1_lo, hz1_hi, hz1_v⟩, hEq⟩ := hCol_sub hA
        have hf₁ : torusChordMap z₁ ∈ swarmFullThickTorus4D := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁]
          exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hz1_hi.trans (by norm_num)) hz1_v
        have hts := T.htor_inj_full (swP1LinkB02_halfScale_mem_full hf₁)
          (swP1LinkB02_halfScale_mem_full hf₀) hEq
        have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          (swarmFullThickTorus4D_subset_openDom hf₁).1 (swarmFullThickTorus4D_subset_openDom hf₀).1 hts
        have hcd₀ := (torusChordInv_torusChordMap (w := z₀) (by rw [hz₀_fst]; linarith)
          (by linarith [hz₀_snd])).2
        have hcd₁ := (torusChordInv_torusChordMap (w := z₁) (by linarith) (by linarith)).2
        have hzEq : z₁ = z₀ := by rw [← hcd₁, ← hcd₀, hcm]
        rw [hzEq, hz₀_fst] at hz1_lo
        linarith
      · obtain ⟨w_d, hw_d, hEq⟩ := hD
        have hf_d := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hw_d
        have hts := T.htor_inj_full (swP1LinkB02_halfScale_mem_full hf_d)
          (swP1LinkB02_halfScale_mem_full hf₀) hEq
        have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          (swarmFullThickTorus4D_subset_openDom hf_d).1 (swarmFullThickTorus4D_subset_openDom hf₀).1 hts
        rcases hw_d with ⟨⟨⟨θ, φ⟩, vw⟩, ⟨hp, _⟩, rfl⟩
        have hcd₀ := torusChordInv_torusChordMap (w := z₀) (by rw [hz₀_fst]; linarith)
          (by linarith [hz₀_snd])
        have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp vw.2)
        have hsq := torusChordInv_fst_norm_sq (hcm.symm ▸ hcd₀.1)
        rw [h1.1, h1.2.1, hcm, hcd₀.2, hz₀_fst] at hsq
        change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hp
        nlinarith only [hp, hsq, hr_lt, hr1_lt, hr_pos]
    let q : attachingRegion := ⟨(⟨u.1, sphere_subset_closedBall u.2⟩, v), u.2⟩
    refine ⟨q, ?_⟩
    rw [hjeq, smul_smul]
  · rintro ⟨q, rfl⟩
    let uS : BoundaryS1 := ⟨q.1.1.1, q.2⟩
    refine ⟨⟨j_cut, uS, q.1.2, ⟨le_rfl, by linarith⟩, by rw [smul_smul]⟩, ?_⟩
    rw [hSeam_in q]
    exact Or.inl ⟨handleToEuc4 q.1, ⟨by
      rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2], by
      change ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖ ≤ 3 / 2
      rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num, by
      rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2⟩, rfl⟩

end RealBSingleFlankSeam

#print axioms swP1LinkB02_selective_exterior_same_native_collar_gen
#print axioms swP1LinkB02_selective_exterior_same_native_collar
#print axioms swP1LinkB02_02S6_realBHit_singleFlank_exactTwoSidedSeam_and_splice

end Poincare4DModern.Core
