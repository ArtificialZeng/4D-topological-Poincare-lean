/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98_MasterAssemblyContract4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_03_MultiPSpacingAndFlankRimsToP1Wire4D

/-!
# Final Endgame — Group A2: Punctured Base-Cap Clearance, Core-to-4D `hC_inj`, Pairwise Rooms & Unconditional LF (`SwFinal_GroupA2`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA2_BaseCapClearanceAndLF4D`)

Compact (`≤ 26 KB`), zero-boilerplate Group-A2 module directly targeting ALL 8 Group-A2 ledger
fields of `Sub24_08F3` / `SwFinal_00` / `SwFinal_98.SwFinalInstAPack` (`#9 hC_inj`,
`#10 hC_punc_lower`, `#11 hZeroWall`, `#12 hBase_pw`, `#13 hBase_lf`, `#14 hBase_P1`,
`#15 hBase_zero`, `#16 hBase_N`, plus `#38 hD_disj_allBase` & `#39 hTop_core_base` via
`SwFinal_Room01` / `SwFinal_98`):

1. **`swFinalGroupA2_punctured_injOn_of_core_and_keep`** (Field `#9 hC_inj` from pure 2D-core
   injectivity + injectivity on kept puncture/outer collars `Keep := P_keep ∪ {r_c ≤ ‖u‖}`):
   smoothly thins normal fibers outside `Keep` (`σ = 1` on `Keep`, preserving verbatim `#17 hRim_in`,
   `core`, and `BasePunc` containment) to upgrade pure 2D-core injectivity to full 4D-fiber `hC_inj`.
2. **`swFinalGroupA2_parBdry_disj_zeroCores`** & **`swFinalGroupA2_closed_clear_collar_of_bdy_disj`**:
   unconditional boundary-vs-zero-cores disjointness and compact boundary-collar lifting
   (`Disjoint (range b.map) Z_bdy → ∃ r_bdy ∈ (r₀, 1), ∀ p, r_bdy ≤ ‖p.1‖ → C.framing p ∉ Z_bdy`).
3. **`swFinalGroupA2_singleBranch_multiObs_and_room_gate`**:
   1-shot single-branch `SwP1LinkA_03` multi-obstacle + open-room gate raising the outer collar to
   `r_bdy ∈ (r_c, 1)` and simultaneously discharging `#9 hC_inj`, `#10 hC_punc_lower`,
   `#11 hZeroWall`, and `swFinalBasePunc C' u δ ⊆ U_req` (which delivers `#14`, `#15`, `#16`,
   `#38`, `#39` in one stroke whenever `U_req ⊆ swFinalRoom01_U_base_req`) while preserving `core`
   and verbatim `#17 hRim_in` on `P_keep`.
4. **`swFinalGroupA2_basePunc_meets_ownStage1`** & **`swFinalGroupA2_hBase_lf_of_N_small`**:
   unconditional `#13 hBase_lf` (and `LocallyFinite N_br`) directly from `HasControlDiameter` +
   `hBase_N` + `‖u x j‖ + δ x j < 1` (zero extra LF hypothesis).
5. **`swFinalGroupA2_instAPack_of_inj_and_coreKeep_pw`** &
   **`swFinalGroupA2_instAPack_of_core_and_keep_pw`**:
   1-call Group-A2 → **`SwFinal_98.SwFinalInstAPack`** closers (`17/45` fields `#2–#16, #38, #39`!)
   expanding pairwise-disjoint compact skeletons `CorePunc ∪ PKeepPunc ∪ range b_x.map ⊆ U_base_req`
   into open PW+LF rooms `W_base x` and fiberwise-thinning every `C₀ x` into `W_base x` while
   preserving `core` and verbatim `#17 hRim_in` for `SwFinal_InstA` / `SwFinal_InstB`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Fiberwise Rescaling & Core-to-4D-Fiber Punctured Injectivity (`#9 hC_inj`) -/

section CoreToFiberInj

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swFinalGroupA2_scale4_cd {ρ : Euc 2 → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (swP1LinkB02Scale4 ρ) :=
  euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
    ((hρ_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))

private lemma swFinalGroupA2_scale4_bij {ρ : Euc 2 → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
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
      ((swFinalGroupA2_scale4_cd hρ_cd).differentiable (by simp) z)]
    have hEq : invF ∘ swP1LinkB02Scale4 ρ = id := funext hleft
    rw [hEq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swP1LinkB02Scale4 ρ) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha; exact ha.symm.trans hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma swFinalGroupA2_rescale_cap {K' : Set M} {b : FramedDiskBoundary M K'}
    (C : SmoothCap4D b) {ρ : Euc 2 → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_bd : ∀ u, 0 < ρ u ∧ ρ u ≤ 1) (hfix : ∀ u : Euc 2, ‖u‖ = 1 → ρ u = 1) :
    ∃ C' : SmoothCap4D b,
      (∀ z, C'.disc.extMap z = C.disc.extMap (swP1LinkB02Scale4 ρ z)) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ p : StandardHandle, ρ p.1.1 = 1 → C'.disc.framing p = C.disc.framing p) := by
  let S := swP1LinkB02Scale4 ρ
  let fExt : Euc4 → M := C.disc.extMap ∘ S
  have hfExt_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fExt :=
    C.disc.contMDiff_extMap.comp (swFinalGroupA2_scale4_cd hρ_cd).contMDiff
  have hSp (p : StandardHandle) :
      ∃ q : StandardHandle, q.1 = p.1 ∧ S (handleToEuc4 p) = handleToEuc4 q := by
    let q : StandardHandle :=
      (p.1, ⟨ρ p.1.1 • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ_bd p.1.1).1.le]
        nlinarith [(hρ_bd p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
    refine ⟨q, rfl, ?_⟩
    simp [S, swP1LinkB02Scale4, handleToEuc4, q, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hbij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) (handleToEuc4 p)) := fun p => by
    obtain ⟨q, _, hSq⟩ := hSp p
    have hD1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (S (handleToEuc4 p))) ∘ C.disc.extMap)
        (S (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
            (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ S (handleToEuc4 p) :=
      (swFinalGroupA2_scale4_cd hρ_cd).differentiable (by simp) _
    change Function.Bijective
      (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (S (handleToEuc4 p))) ∘ C.disc.extMap) ∘ S) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hD1 hD2]
    exact (hSq ▸ C.bij_fderiv q).comp (swFinalGroupA2_scale4_bij hρ_cd (fun u => (hρ_bd u).1) (handleToEuc4 p))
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
            obtain ⟨q, _, hSq⟩ := hSp p
            change C.disc.extMap (S (handleToEuc4 p)) ∈ K' at hK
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
        obtain ⟨q, hq1, hSq⟩ := hSp p
        change C.disc.extMap (S (handleToEuc4 p)) ∈ Set.range b.map at hb
        rw [hSq, C.disc.extMap_eq] at hb
        exact Set.disjoint_left.mp C.open_disj_bdy
          ⟨q, by change (q.1 : Euc 2) ∈ OpenD2; rw [hq1]; exact hp, rfl⟩ hb }
  refine ⟨C', fun _ => rfl, ?_, ?_⟩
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

private lemma swFinalGroupA2_mem_of_infDist_eq_zero {s : Set (Euc 2)} (hs : IsClosed s)
    (hne : s.Nonempty) {x : Euc 2} (h0 : Metric.infDist x s = 0) : x ∈ s := by
  by_contra hnot
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hs.isOpen_compl.mem_nhds hnot)
  have hle : r ≤ Metric.infDist x s := (Metric.le_infDist hne).mpr fun y hy => by
    by_contra hlt; exact hball (by simpa [Metric.mem_ball, dist_comm] using not_le.mp hlt) hy
  linarith

/-- **Core-to-Full-4D-Fiber Punctured Injectivity Upgrade (`swFinalGroupA2_punctured_injOn_of_core_and_keep`)**:
Upgrades pure 2D-core injectivity on `{u' : ClosedD2 | ∀ j, δ j ≤ ‖u'.1 - u j‖}` + full-4D
injectivity on `Keep := (⋃ j, closedBall (u j) ((1 + ε j) * δ j)) ∪ {r_c ≤ ‖u'‖}` + avoidance of
`C.disc.framing '' H_keep` by the non-`Keep` punctured core to **full 4D-fiber `hC_inj`** (`#9`),
via smooth fiberwise normal thinning (`σ = 1` on `Keep`, preserving `core`, verbatim `#17 hRim_in`,
and both closed/open `BasePunc` inclusions)! -/
theorem swFinalGroupA2_punctured_injOn_of_core_and_keep
    {K' : Set M} {b : FramedDiskBoundary M K'} (C : SmoothCap4D b)
    {g : ℕ} (u : Fin g → Euc 2) (δ ε : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hε0 : ∀ j, 0 < ε j) {r_c : ℝ} (hrc1 : r_c < 1)
    (hCore_inj : Set.InjOn C.disc.core {u' : ClosedD2 | ∀ j : Fin g, δ j ≤ ‖(u' : Euc 2) - u j‖})
    (hKeep_inj : Set.InjOn C.disc.framing
      {p : StandardHandle | (∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖) ∧
        (p.1.1 ∈ (⋃ j : Fin g, Metric.closedBall (u j) ((1 + ε j) * δ j)) ∨ r_c ≤ ‖p.1.1‖)})
    (hCore_disj_keep : ∀ u' : ClosedD2, (∀ j : Fin g, δ j ≤ ‖(u' : Euc 2) - u j‖) →
      ¬ (u'.1 ∈ (⋃ j : Fin g, Metric.closedBall (u j) ((1 + ε j) * δ j)) ∨ r_c ≤ ‖u'.1‖) →
      C.disc.core u' ∉ C.disc.framing ''
        {p : StandardHandle | (∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖) ∧
          (p.1.1 ∈ (⋃ j : Fin g, Metric.closedBall (u j) ((1 + ε j) * δ j)) ∨ r_c ≤ ‖p.1.1‖)}) :
    let P_keep : Set (Euc 2) := ⋃ j : Fin g, Metric.closedBall (u j) ((1 + ε j) * δ j)
    ∃ (C' : SmoothCap4D b) (σ : Euc 2 → ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ u', 0 < σ u' ∧ σ u' ≤ 1) ∧
      (∀ u', u' ∈ P_keep ∨ r_c ≤ ‖u'‖ → σ u' = 1) ∧
      (∀ u' : ClosedD2, C'.disc.core u' = C.disc.core u') ∧
      (∀ p : StandardHandle, p.1.1 ∈ P_keep ∨ r_c ≤ ‖p.1.1‖ → C'.disc.framing p = C.disc.framing p) ∧
      (∀ (j : Fin g) (q : attachingRegion),
        C'.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) =
          C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1))) ∧
      C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆
        C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∧
      Set.InjOn C'.disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) := by
  intro P_keep
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let E : Set (Euc 2) := {u' : Euc 2 | ∀ j : Fin g, δ j ≤ ‖u' - u j‖}
  let Keep : Set (Euc 2) := P_keep ∪ {u' : Euc 2 | r_c ≤ ‖u'‖}
  have hE_cl : IsClosed E := by
    have hEq : E = ⋂ j : Fin g, {u' : Euc 2 | δ j ≤ ‖u' - u j‖} := by ext u'; simp [E]
    rw [hEq]; exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)
  have hP_cl : IsClosed P_keep := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
  have hKeep_cl : IsClosed Keep := hP_cl.union (isClosed_le continuous_const continuous_norm)
  have hKeep_ne : Keep.Nonempty :=
    ⟨(extra05E_baseAttPt.1.1 : Euc 2), Or.inr (by
      change r_c ≤ ‖(extra05E_baseAttPt.1.1 : Euc 2)‖
      rw [mem_sphere_zero_iff_norm.mp extra05E_baseAttPt.2]; exact hrc1.le)⟩
  let H_punc : Set StandardHandle := {p : StandardHandle | p.1.1 ∈ E}
  let E_D2 : Set ClosedD2 := {u' : ClosedD2 | u'.1 ∈ E}
  have hHpunc_cpt : IsCompact H_punc :=
    (hE_cl.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have hED2_cpt : IsCompact E_D2 := (hE_cl.preimage continuous_subtype_val).isCompact
  have hinf_cont : Continuous (fun x : Euc 2 => Metric.infDist x Keep) := Metric.continuous_infDist_pt Keep
  -- Step 1a: `η₁ > 0` where `C.disc.framing` is injective on `{p ∈ H_punc | infDist p.1 Keep ≤ η₁}`.
  have hEta1 : ∃ η₁ : ℝ, 0 < η₁ ∧ Set.InjOn C.disc.framing
      {p : StandardHandle | p ∈ H_punc ∧ Metric.infDist p.1.1 Keep ≤ η₁} := by
    by_contra hno; push Not at hno
    have hex (n : ℕ) : ∃ pq : StandardHandle × StandardHandle,
        pq.1 ∈ H_punc ∧ Metric.infDist pq.1.1.1 Keep ≤ (1 : ℝ) / (n + 1) ∧
        pq.2 ∈ H_punc ∧ Metric.infDist pq.2.1.1 Keep ≤ (1 : ℝ) / (n + 1) ∧
        C.disc.framing pq.1 = C.disc.framing pq.2 ∧ pq.1 ≠ pq.2 := by
      have hnot := hno ((1 : ℝ) / (n + 1)) (by positivity)
      unfold Set.InjOn at hnot; push Not at hnot
      rcases hnot with ⟨p, hp, q, hq, hEq, hne⟩
      exact ⟨(p, q), hp.1, hp.2, hq.1, hq.2, hEq, hne⟩
    choose seq hseq using hex
    obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, φ, hφ_mono, hφ_lim⟩ :=
      (hHpunc_cpt.prod hHpunc_cpt).tendsto_subseq fun n => ⟨(hseq n).1, (hseq n).2.2.1⟩
    have hlim_p : Tendsto (fun n => (seq (φ n)).1) atTop (𝓝 p₀) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hlim_q : Tendsto (fun n => (seq (φ n)).2) atTop (𝓝 q₀) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hp₀K : p₀.1.1 ∈ Keep := swFinalGroupA2_mem_of_infDist_eq_zero hKeep_cl hKeep_ne <|
      le_antisymm (le_of_tendsto_of_tendsto ((hinf_cont.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.tendsto.comp hlim_p)
        hinv0 (Eventually.of_forall fun n => (hseq (φ n)).2.1)) Metric.infDist_nonneg
    have hq₀K : q₀.1.1 ∈ Keep := swFinalGroupA2_mem_of_infDist_eq_zero hKeep_cl hKeep_ne <|
      le_antisymm (le_of_tendsto_of_tendsto ((hinf_cont.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.tendsto.comp hlim_q)
        hinv0 (Eventually.of_forall fun n => (hseq (φ n)).2.2.2.1)) Metric.infDist_nonneg
    have hEq₀ : C.disc.framing p₀ = C.disc.framing q₀ :=
      tendsto_nhds_unique (C.disc.framing.continuous.continuousAt.tendsto.comp hlim_p)
        ((C.disc.framing.continuous.continuousAt.tendsto.comp hlim_q).congr fun n => ((hseq (φ n)).2.2.2.2.1).symm)
    have hpq₀ : p₀ = q₀ := @hKeep_inj p₀ ⟨hp₀, hp₀K⟩ q₀ ⟨hq₀, hq₀K⟩ hEq₀
    subst hpq₀
    obtain ⟨V, hVp, hVinj⟩ := C.disc.locally_injective p₀
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hlim_p.eventually hVp).and (hlim_q.eventually hVp))
    exact (hseq (φ N)).2.2.2.2.2 (hVinj (hN N le_rfl).1 (hN N le_rfl).2 (hseq (φ N)).2.2.2.2.1)
  obtain ⟨η₁, hη₁0, hInj_η₁⟩ := hEta1
  -- Step 1b: `η ∈ (0, η₁]` separating `C.disc.core '' {infDist ≥ η}` from `C.disc.framing '' {infDist ≤ η/2}`.
  have hEta : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧
      ∀ u' : ClosedD2, u'.1 ∈ E → η ≤ Metric.infDist u'.1 Keep →
        ∀ q ∈ H_punc, Metric.infDist q.1.1 Keep ≤ η / 2 → C.disc.core u' ≠ C.disc.framing q := by
    by_contra hno; push Not at hno
    have hex (n : ℕ) : ∃ uq : ClosedD2 × StandardHandle,
        uq.1 ∈ E_D2 ∧ η₁ / (n + 1) ≤ Metric.infDist uq.1.1 Keep ∧
        uq.2 ∈ H_punc ∧ Metric.infDist uq.2.1.1 Keep ≤ (η₁ / (n + 1)) / 2 ∧
        C.disc.core uq.1 = C.disc.framing uq.2 := by
      have hle : η₁ / (n + 1 : ℝ) ≤ η₁ := div_le_self hη₁0.le (by linarith)
      obtain ⟨u', huE, huD, q, hqH, hqD, hEq⟩ := hno (η₁ / (n + 1)) (by positivity) hle
      exact ⟨(u', q), huE, huD, hqH, hqD, hEq⟩
    choose seq hseq using hex
    obtain ⟨⟨u₀, q₀⟩, ⟨hu₀, hq₀⟩, φ, hφ_mono, hφ_lim⟩ :=
      (hED2_cpt.prod hHpunc_cpt).tendsto_subseq fun n => ⟨(hseq n).1, (hseq n).2.2.1⟩
    have hlim_u : Tendsto (fun n => (seq (φ n)).1) atTop (𝓝 u₀) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hlim_q : Tendsto (fun n => (seq (φ n)).2) atTop (𝓝 q₀) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hinv0 : Tendsto (fun n : ℕ => (η₁ / ((φ n : ℝ) + 1)) / 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using (h1.const_mul (η₁ / 2))
    have hq₀K : q₀.1.1 ∈ Keep := swFinalGroupA2_mem_of_infDist_eq_zero hKeep_cl hKeep_ne <|
      le_antisymm (le_of_tendsto_of_tendsto ((hinf_cont.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.tendsto.comp hlim_q)
        hinv0 (Eventually.of_forall fun n => (hseq (φ n)).2.2.2.1)) Metric.infDist_nonneg
    have hEq₀ : C.disc.core u₀ = C.disc.framing q₀ :=
      tendsto_nhds_unique (C.disc.core.continuous.continuousAt.tendsto.comp hlim_u)
        ((C.disc.framing.continuous.continuousAt.tendsto.comp hlim_q).congr fun n => ((hseq (φ n)).2.2.2.2).symm)
    by_cases hu₀K : u₀.1 ∈ Keep
    · let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      have hEq₀' : C.disc.framing (u₀, z₀) = C.disc.framing q₀ := hEq₀
      have hq₀_eq : (u₀, z₀) = q₀ := @hKeep_inj (u₀, z₀) ⟨hu₀, hu₀K⟩ q₀ ⟨hq₀, hq₀K⟩ hEq₀'
      obtain ⟨V, hVp, hVinj⟩ := C.disc.locally_injective (u₀, z₀)
      have hlim_uz : Tendsto (fun n => ((seq (φ n)).1, z₀)) atTop (𝓝 (u₀, z₀)) :=
        hlim_u.prodMk_nhds tendsto_const_nhds
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((hlim_uz.eventually hVp).and ((hq₀_eq ▸ hlim_q).eventually hVp))
      have hEqN_fr : C.disc.framing ((seq (φ N)).1, z₀) = C.disc.framing (seq (φ N)).2 := (hseq (φ N)).2.2.2.2
      have hEqN : ((seq (φ N)).1, z₀) = (seq (φ N)).2 :=
        hVinj (hN N le_rfl).1 (hN N le_rfl).2 hEqN_fr
      have h1N : (seq (φ N)).1.1 = (seq (φ N)).2.1.1 := congrArg (fun p : StandardHandle => p.1.1) hEqN
      have hposN : 0 < η₁ / ((φ N : ℝ) + 1) := by positivity
      have hloN := (hseq (φ N)).2.1
      have hhiN := (hseq (φ N)).2.2.2.1
      rw [h1N] at hloN; linarith
    · exact hCore_disj_keep u₀ hu₀ hu₀K ⟨q₀, ⟨hq₀, hq₀K⟩, hEq₀.symm⟩
  obtain ⟨η, hη0, hη_le, hCore_sep⟩ := hEta
  have hInj_η : Set.InjOn C.disc.framing {p : StandardHandle | p ∈ H_punc ∧ Metric.infDist p.1.1 Keep ≤ η} :=
    hInj_η₁.mono (by rintro p ⟨hpH, hpD⟩; exact ⟨hpH, hpD.trans hη_le⟩)
  -- Step 2a: `ε₁ ∈ (0, 1]` where `C.disc.framing` is injective on `{p ∈ H_punc | ‖p.2‖ ≤ ε₁}`.
  have hEps1 : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 ∧ Set.InjOn C.disc.framing
      {p : StandardHandle | p ∈ H_punc ∧ ‖(p.2 : Euc 2)‖ ≤ ε₁} := by
    by_contra hno; push Not at hno
    have hex (n : ℕ) : ∃ pq : StandardHandle × StandardHandle,
        pq.1 ∈ H_punc ∧ ‖(pq.1.2 : Euc 2)‖ ≤ (1 : ℝ) / (n + 1) ∧
        pq.2 ∈ H_punc ∧ ‖(pq.2.2 : Euc 2)‖ ≤ (1 : ℝ) / (n + 1) ∧
        C.disc.framing pq.1 = C.disc.framing pq.2 ∧ pq.1 ≠ pq.2 := by
      have hle : (1 : ℝ) / (n + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hnot := hno ((1 : ℝ) / (n + 1)) (by positivity) hle
      unfold Set.InjOn at hnot; push Not at hnot
      rcases hnot with ⟨p, hp, q, hq, hEq, hne⟩
      exact ⟨(p, q), hp.1, hp.2, hq.1, hq.2, hEq, hne⟩
    choose seq hseq using hex
    obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, φ, hφ_mono, hφ_lim⟩ :=
      (hHpunc_cpt.prod hHpunc_cpt).tendsto_subseq fun n => ⟨(hseq n).1, (hseq n).2.2.1⟩
    have hlim_p : Tendsto (fun n => (seq (φ n)).1) atTop (𝓝 p₀) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hlim_q : Tendsto (fun n => (seq (φ n)).2) atTop (𝓝 q₀) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hp₀2 : p₀.2.1 = 0 := norm_eq_zero.mp <| le_antisymm
      (le_of_tendsto_of_tendsto ((continuous_subtype_val.comp continuous_snd).norm.continuousAt.tendsto.comp hlim_p)
        hinv0 (Eventually.of_forall fun n => (hseq (φ n)).2.1)) (norm_nonneg _)
    have hq₀2 : q₀.2.1 = 0 := norm_eq_zero.mp <| le_antisymm
      (le_of_tendsto_of_tendsto ((continuous_subtype_val.comp continuous_snd).norm.continuousAt.tendsto.comp hlim_q)
        hinv0 (Eventually.of_forall fun n => (hseq (φ n)).2.2.2.1)) (norm_nonneg _)
    have hEq₀ : C.disc.framing p₀ = C.disc.framing q₀ :=
      tendsto_nhds_unique (C.disc.framing.continuous.continuousAt.tendsto.comp hlim_p)
        ((C.disc.framing.continuous.continuousAt.tendsto.comp hlim_q).congr fun n => ((hseq (φ n)).2.2.2.2.1).symm)
    have hcoreEq : C.disc.core p₀.1 = C.disc.core q₀.1 := by
      have hp' : C.disc.framing p₀ = C.disc.core p₀.1 :=
        congrArg C.disc.framing (Prod.ext rfl (Subtype.ext hp₀2))
      have hq' : C.disc.framing q₀ = C.disc.core q₀.1 :=
        congrArg C.disc.framing (Prod.ext rfl (Subtype.ext hq₀2))
      exact hp'.symm.trans (hEq₀.trans hq')
    have hpq₀ : p₀ = q₀ := Prod.ext (hCore_inj hp₀ hq₀ hcoreEq) (Subtype.ext (hp₀2.trans hq₀2.symm))
    subst hpq₀
    obtain ⟨V, hVp, hVinj⟩ := C.disc.locally_injective p₀
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hlim_p.eventually hVp).and (hlim_q.eventually hVp))
    exact (hseq (φ N)).2.2.2.2.2 (hVinj (hN N le_rfl).1 (hN N le_rfl).2 (hseq (φ N)).2.2.2.2.1)
  obtain ⟨ε₁, hε₁0, hε₁1, hInj_ε₁⟩ := hEps1
  -- Step 2b: `ε₂ ∈ (0, 1]` separating `B_out × closedBall 0 ε₂` from compact `K_half = framing '' {infDist ≤ η/2}`.
  let H_half : Set StandardHandle := {p : StandardHandle | p ∈ H_punc ∧ Metric.infDist p.1.1 Keep ≤ η / 2}
  have hHhalf_cpt : IsCompact H_half :=
    hHpunc_cpt.of_isClosed_subset
      ((hE_cl.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (isClosed_le (hinf_cont.comp (continuous_subtype_val.comp continuous_fst)) continuous_const))
      (fun _ h => h.1)
  let K_half : Set M := C.disc.framing '' H_half
  have hKhalf_cl : IsClosed K_half := (hHhalf_cpt.image C.disc.framing.continuous).isClosed
  let A_out : Set (Euc 2) := {u' : Euc 2 | u' ∈ ClosedD2 ∧ u' ∈ E ∧ η ≤ Metric.infDist u' Keep}
  have hAout_cpt : IsCompact A_out :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      (isClosed_closedBall.inter (hE_cl.inter (isClosed_le continuous_const hinf_cont)))
      (fun _ h => h.1)
  let F : Euc 2 × Euc 2 → M := fun p => C.disc.extMap (euc2ProdToEuc4 p)
  have hF_cont : Continuous F := C.disc.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous
  have hInside : A_out ×ˢ ({0} : Set (Euc 2)) ⊆ F ⁻¹' K_halfᶜ := by
    rintro ⟨u', w⟩ ⟨⟨huD, huE, huη⟩, hw⟩ ⟨q, ⟨hqH, hqD⟩, hEq⟩
    obtain rfl : w = 0 := hw
    have hcore : C.disc.core ⟨u', huD⟩ = F (u', 0) := by
      change C.disc.framing (⟨u', huD⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [← C.disc.extMap_eq]; rfl
    exact hCore_sep ⟨u', huD⟩ huE huη q hqH hqD (hcore.trans hEq.symm)
  obtain ⟨_, W, _, hW_open, hAV, hzero, hVW⟩ := generalized_tube_lemma hAout_cpt isCompact_singleton
    (hKhalf_cl.isOpen_compl.preimage hF_cont) hInside
  obtain ⟨r₂, hr₂0, hsmall₂⟩ := Metric.mem_nhds_iff.mp (hW_open.mem_nhds (hzero (Set.mem_singleton 0)))
  let ε : ℝ := min ε₁ (min 1 (r₂ / 2))
  have hε0' : 0 < ε := lt_min hε₁0 (lt_min zero_lt_one (half_pos hr₂0))
  have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_ε₁ : ε ≤ ε₁ := min_le_left _ _
  have hε_lt_r₂ : ε < r₂ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₂0)
  -- Step 3: Smooth `σ : Euc 2 → ℝ` with `σ = 1` on `Keep` and `σ = ε` on `C_out := {u' ∈ E | η / 2 ≤ infDist u' Keep}`.
  let C_out : Set (Euc 2) := {u' : Euc 2 | u' ∈ E ∧ η / 2 ≤ Metric.infDist u' Keep}
  have hCout_cl : IsClosed C_out := hE_cl.inter (isClosed_le continuous_const hinf_cont)
  have hDisj_KC : Disjoint Keep C_out := Set.disjoint_left.mpr fun u' huK huC => by
    have := huC.2; rw [Metric.infDist_zero_of_mem huK] at this; linarith
  obtain ⟨t, ht_cd, htr, htKeep, htCout⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    hKeep_cl hCout_cl hDisj_KC
  let σ : Euc 2 → ℝ := fun u' => 1 - (1 - ε) * t u'
  have hσ_cd : ContDiff ℝ ∞ σ := contDiff_const.sub (contDiff_const.mul ht_cd)
  have hσ_bd (u' : Euc 2) : 0 < σ u' ∧ σ u' ≤ 1 := by
    have hb := htr (Set.mem_range_self u')
    have hlo := mul_le_of_le_one_right (sub_nonneg.mpr hε_le1) hb.2
    have hhi := mul_nonneg (sub_nonneg.mpr hε_le1) hb.1
    dsimp [σ]; constructor <;> linarith
  have hσ_keep (u' : Euc 2) (h : u' ∈ Keep) : σ u' = 1 := by simp [σ, (htKeep u').mp h]
  have hσ_cout (u' : Euc 2) (h : u' ∈ C_out) : σ u' = ε := by simp [σ, (htCout u').mp h]
  obtain ⟨C', hC'_ext, hC'_core, hC'_fr⟩ := swFinalGroupA2_rescale_cap C hσ_cd hσ_bd
    fun u' hu1 => hσ_keep u' (Or.inr (by change r_c ≤ ‖u'‖; rw [hu1]; exact hrc1.le))
  have hScale_h (p : StandardHandle) :
      ∃ q : StandardHandle, q.1 = p.1 ∧ q.2.1 = σ p.1.1 • p.2.1 ∧
        swP1LinkB02Scale4 σ (handleToEuc4 p) = handleToEuc4 q := by
    let q : StandardHandle :=
      (p.1, ⟨σ p.1.1 • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hσ_bd p.1.1).1.le]
        nlinarith [(hσ_bd p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
    refine ⟨q, rfl, rfl, ?_⟩
    simp [swP1LinkB02Scale4, handleToEuc4, q, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨C', σ, hσ_cd, hσ_bd, hσ_keep, hC'_core, fun p hp => hC'_fr p (hσ_keep _ hp), ?_, ?_, ?_, ?_⟩
  · intro j q
    rw [hC'_ext]
    have hmem : u j + δ j • q.1.1.1 ∈ P_keep := by
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      nlinarith [hδ0 j, hε0 j]
    have hσ1 := hσ_keep _ (Or.inl hmem)
    congr 1; simp [swP1LinkB02Scale4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hσ1]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq1, _, hSq⟩ := hScale_h p
    exact ⟨q, by simpa [hq1] using hp, by rw [← C.disc.extMap_eq, ← hSq, ← hC'_ext, C'.disc.extMap_eq]⟩
  · rintro _ ⟨p, ⟨hpO, hpE⟩, rfl⟩
    obtain ⟨q, hq1, _, hSq⟩ := hScale_h p
    exact ⟨q, ⟨by simpa [hq1] using hpO, by simpa [hq1] using hpE⟩,
      by rw [← C.disc.extMap_eq, ← hSq, ← hC'_ext, C'.disc.extMap_eq]⟩
  · -- Step 4: Global punctured 4D-fiber injectivity `hC_inj`!
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    rw [hC'_ext, hC'_ext] at hEq
    obtain ⟨q₁, hq₁1, hq₁2, hS₁⟩ := hScale_h p₁
    obtain ⟨q₂, hq₂1, hq₂2, hS₂⟩ := hScale_h p₂
    rw [hS₁, hS₂, C.disc.extMap_eq, C.disc.extMap_eq] at hEq
    have hq₁H : q₁ ∈ H_punc := by simpa [H_punc, E, hq₁1] using hp₁
    have hq₂H : q₂ ∈ H_punc := by simpa [H_punc, E, hq₂1] using hp₂
    have hFinish : q₁ = q₂ → handleToEuc4 p₁ = handleToEuc4 p₂ := fun hqEq => by
      have h1 : p₁.1 = p₂.1 := by rw [← hq₁1, ← hq₂1, hqEq]
      have h2 : σ p₁.1.1 • p₁.2.1 = σ p₂.1.1 • p₂.2.1 := by
        rw [← hq₁2, ← hq₂2]; exact congrArg (fun p : StandardHandle => p.2.1) hqEq
      rw [h1] at h2
      have hp2Eq : p₁.2.1 = p₂.2.1 := smul_right_injective (Euc 2) (hσ_bd p₂.1.1).1.ne' h2
      exact congrArg handleToEuc4 (Prod.ext h1 (Subtype.ext hp2Eq))
    by_cases h1η : Metric.infDist p₁.1.1 Keep ≤ η
    · by_cases h2η : Metric.infDist p₂.1.1 Keep ≤ η
      · exact hFinish (hInj_η ⟨hq₁H, by rwa [hq₁1]⟩ ⟨hq₂H, by rwa [hq₂1]⟩ hEq)
      · have h2gt : η < Metric.infDist p₂.1.1 Keep := not_le.mp h2η
        by_cases h1half : Metric.infDist p₁.1.1 Keep ≤ η / 2
        · exfalso
          have hσ₂ : σ p₂.1.1 = ε := hσ_cout p₂.1.1 ⟨hp₂, by linarith⟩
          have hF₂ : F (p₂.1.1, q₂.2.1) = C.disc.framing q₂ := by
            change C.disc.extMap (euc2ProdToEuc4 (p₂.1.1, q₂.2.1)) = C.disc.framing q₂
            rw [← hq₂1, ← C.disc.extMap_eq]; rfl
          have hW₂ : q₂.2.1 ∈ W := hsmall₂ <| by
            rw [mem_ball_zero_iff, hq₂2, hσ₂, norm_smul, Real.norm_of_nonneg hε0'.le]
            exact (mul_le_of_le_one_right hε0'.le (mem_closedBall_zero_iff.mp p₂.2.2)).trans_lt hε_lt_r₂
          have hmem : F (p₂.1.1, q₂.2.1) ∈ K_half := ⟨q₁, ⟨hq₁H, by rwa [hq₁1]⟩, hEq.trans hF₂.symm⟩
          have hnot : F (p₂.1.1, q₂.2.1) ∉ K_half := hVW ⟨hAV ⟨p₂.1.2, hp₂, h2gt.le⟩, hW₂⟩
          exact hnot hmem
        · have h1ge : η / 2 ≤ Metric.infDist p₁.1.1 Keep := le_of_not_ge h1half
          have hσ₁ : σ p₁.1.1 = ε := hσ_cout p₁.1.1 ⟨hp₁, h1ge⟩
          have hσ₂ : σ p₂.1.1 = ε := hσ_cout p₂.1.1 ⟨hp₂, by linarith⟩
          have hn₁ : ‖(q₁.2 : Euc 2)‖ ≤ ε₁ := by
            rw [hq₁2, hσ₁, norm_smul, Real.norm_of_nonneg hε0'.le]
            exact (mul_le_of_le_one_right hε0'.le (mem_closedBall_zero_iff.mp p₁.2.2)).trans hε_le_ε₁
          have hn₂ : ‖(q₂.2 : Euc 2)‖ ≤ ε₁ := by
            rw [hq₂2, hσ₂, norm_smul, Real.norm_of_nonneg hε0'.le]
            exact (mul_le_of_le_one_right hε0'.le (mem_closedBall_zero_iff.mp p₂.2.2)).trans hε_le_ε₁
          exact hFinish (hInj_ε₁ ⟨hq₁H, hn₁⟩ ⟨hq₂H, hn₂⟩ hEq)
    · have h1gt : η < Metric.infDist p₁.1.1 Keep := not_le.mp h1η
      by_cases h2half : Metric.infDist p₂.1.1 Keep ≤ η / 2
      · exfalso
        have hσ₁ : σ p₁.1.1 = ε := hσ_cout p₁.1.1 ⟨hp₁, by linarith⟩
        have hF₁ : F (p₁.1.1, q₁.2.1) = C.disc.framing q₁ := by
          change C.disc.extMap (euc2ProdToEuc4 (p₁.1.1, q₁.2.1)) = C.disc.framing q₁
          rw [← hq₁1, ← C.disc.extMap_eq]; rfl
        have hW₁ : q₁.2.1 ∈ W := hsmall₂ <| by
          rw [mem_ball_zero_iff, hq₁2, hσ₁, norm_smul, Real.norm_of_nonneg hε0'.le]
          exact (mul_le_of_le_one_right hε0'.le (mem_closedBall_zero_iff.mp p₁.2.2)).trans_lt hε_lt_r₂
        have hmem : F (p₁.1.1, q₁.2.1) ∈ K_half := ⟨q₂, ⟨hq₂H, by rwa [hq₂1]⟩, hEq.symm.trans hF₁.symm⟩
        have hnot : F (p₁.1.1, q₁.2.1) ∉ K_half := hVW ⟨hAV ⟨p₁.1.2, hp₁, h1gt.le⟩, hW₁⟩
        exact hnot hmem
      · have h2ge : η / 2 ≤ Metric.infDist p₂.1.1 Keep := le_of_not_ge h2half
        have hσ₁ : σ p₁.1.1 = ε := hσ_cout p₁.1.1 ⟨hp₁, by linarith⟩
        have hσ₂ : σ p₂.1.1 = ε := hσ_cout p₂.1.1 ⟨hp₂, h2ge⟩
        have hn₁ : ‖(q₁.2 : Euc 2)‖ ≤ ε₁ := by
          rw [hq₁2, hσ₁, norm_smul, Real.norm_of_nonneg hε0'.le]
          exact (mul_le_of_le_one_right hε0'.le (mem_closedBall_zero_iff.mp p₁.2.2)).trans hε_le_ε₁
        have hn₂ : ‖(q₂.2 : Euc 2)‖ ≤ ε₁ := by
          rw [hq₂2, hσ₂, norm_smul, Real.norm_of_nonneg hε0'.le]
          exact (mul_le_of_le_one_right hε0'.le (mem_closedBall_zero_iff.mp p₂.2.2)).trans hε_le_ε₁
        exact hFinish (hInj_ε₁ ⟨hq₁H, hn₁⟩ ⟨hq₂H, hn₂⟩ hEq)

/-- Compact boundary-collar clearance: if `Set.range b.map` avoids a closed set `Z_bdy`, then
for any `r₀ < 1`, every cap `C : SmoothCap4D b` avoids `Z_bdy` on some outer collar `r_bdy ≤ ‖p.1‖`
(`r₀ < r_bdy < 1`). -/
theorem swFinalGroupA2_closed_clear_collar_of_bdy_disj
    {K' : Set M} {b : FramedDiskBoundary M K'} (C : SmoothCap4D b)
    {Z_bdy : Set M} (hZ_cl : IsClosed Z_bdy)
    (hBdy : Disjoint (Set.range b.map) Z_bdy) {r₀ : ℝ} (hr₀ : r₀ < 1) :
    ∃ r_bdy : ℝ, r₀ < r_bdy ∧ r_bdy < 1 ∧
      ∀ p : StandardHandle, r_bdy ≤ ‖(p.1 : Euc 2)‖ → C.disc.framing p ∉ Z_bdy := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  by_contra hno; push Not at hno
  have hex (n : ℕ) : ∃ p : StandardHandle,
      1 - (1 - r₀) / (n + 2) ≤ ‖(p.1 : Euc 2)‖ ∧ C.disc.framing p ∈ Z_bdy := by
    have hgt : r₀ < 1 - (1 - r₀) / (n + 2 : ℝ) := by
      have h1 : 0 < 1 - r₀ := sub_pos.mpr hr₀
      have h2 : (1 - r₀) / (n + 2 : ℝ) < 1 - r₀ := div_lt_self h1 (by linarith)
      linarith
    have hlt : 1 - (1 - r₀) / (n + 2 : ℝ) < 1 := by
      have h1 : 0 < (1 - r₀) / (n + 2 : ℝ) := div_pos (sub_pos.mpr hr₀) (by positivity)
      linarith
    exact hno (1 - (1 - r₀) / (n + 2)) hgt hlt
  choose seq hseq using hex
  obtain ⟨p₀, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq fun n => Set.mem_univ (seq n)
  have hinv0 : Tendsto (fun n : ℕ => 1 - (1 - r₀) / ((φ n : ℝ) + 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 2)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun n : ℕ => (1 : ℝ) / (((φ n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      exact hcomp.congr fun n => by congr 1; push_cast; ring
    have h2 : Tendsto (fun n : ℕ => 1 - (1 - r₀) * ((1 : ℝ) / ((φ n : ℝ) + 2))) atTop (𝓝 (1 - (1 - r₀) * 0)) :=
      tendsto_const_nhds.sub (h1.const_mul (1 - r₀))
    simpa [div_eq_mul_inv] using h2
  have hn_ge : 1 ≤ ‖(p₀.1 : Euc 2)‖ :=
    le_of_tendsto_of_tendsto hinv0
      ((continuous_subtype_val.comp continuous_fst).norm.continuousAt.tendsto.comp hφ_lim)
      (Eventually.of_forall fun n => (hseq (φ n)).1)
  have hn_eq : ‖(p₀.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p₀.1.2) hn_ge
  have hp₀_att : p₀ ∈ attachingRegion := mem_sphere_zero_iff_norm.mpr hn_eq
  have hmemZ : C.disc.framing p₀ ∈ Z_bdy :=
    hZ_cl.mem_of_tendsto (C.disc.framing.continuous.continuousAt.tendsto.comp hφ_lim)
      (Eventually.of_forall fun n => (hseq (φ n)).2)
  exact Set.disjoint_left.mp hBdy ⟨⟨p₀, hp₀_att⟩, (C.disc.agrees_boundary ⟨p₀, hp₀_att⟩).symm⟩ hmemZ

end CoreToFiberInj

/-! ## Section 2: Boundary Clearances, Multi-Obstacle Room Gate & Unconditional LF -/

section GroupA2ClearanceAndInstA

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Unconditional Boundary-vs-Zero-Cores Disjointness (`swFinalGroupA2_parBdry_disj_zeroCores`)**:
Every positive-branch attaching boundary `Set.range (extra05E_sub25_parBdry x.1).map` is
unconditionally disjoint from `swFinalZeroCores G Sel`. -/
theorem swFinalGroupA2_parBdry_disj_zeroCores
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (x : SwFinalGroupFPosIdx Sel) :
    Disjoint (Set.range (extra05E_sub25_parBdry x.1).map) (swFinalZeroCores G Sel) := by
  have hBdy_sub (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Set.range (extra05E_sub25_parBdry z).map ⊆ (S1.T z.1).stage.toThickened.thickening := by
    rcases z with ⟨k, ⟨j | j, _⟩⟩
    · exact (S1.T k).stage.toThickened.basisA_subset j
    · exact (S1.T k).stage.toThickened.basisB_subset j
  refine disjoint_iUnion_right.mpr fun y => Set.disjoint_left.mpr ?_
  rintro _ ⟨q, rfl⟩ ⟨u, hu⟩
  by_cases hu1 : ‖(u : Euc 2)‖ < 1
  · have hmem_Zopen : (G.C y.1).disc.core u ∈ s2bZopen Qv S1 := by
      rw [hu]
      exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x.1.1, hBdy_sub x.1 ⟨q, rfl⟩⟩))
    exact G.open_disj y.1 u (mem_ball_zero_iff.mpr hu1) hmem_Zopen
  · have hu_eq : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt hu1)
    let p_att : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu_eq⟩
    have hcore_bdy : (G.C y.1).disc.core u = (extra05E_sub25_parBdry y.1).map p_att :=
      (G.C y.1).disc.agrees_boundary p_att
    have hxy : x.1 ≠ y.1 := fun h => x.2 (h ▸ y.2)
    by_cases hk : x.1.1 = y.1.1
    · rcases x with ⟨⟨kx, ⟨ix, hx⟩⟩, hxp⟩
      rcases y with ⟨⟨ky, ⟨iy, hy⟩⟩, hyp⟩
      dsimp only at hk; subst hk
      have hi : ix ≠ iy := fun h => hxy (by subst h; rfl)
      have hdisj := (S1.T kx).stage.toThickened.basis_pairwiseDisjoint hi
      have hdisj' : Disjoint (Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) ⟨kx, ⟨ix, hx⟩⟩).map)
          (Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) ⟨kx, ⟨iy, hy⟩⟩).map) := by
        cases ix <;> cases iy <;> exact hdisj
      exact Set.disjoint_left.mp hdisj' ⟨q, rfl⟩ ⟨p_att, hcore_bdy.symm.trans hu⟩
    · exact Set.disjoint_left.mp (S1.stage1_pw hk)
        (hBdy_sub x.1 ⟨q, rfl⟩) (hBdy_sub y.1 ⟨p_att, hcore_bdy.symm.trans hu⟩)

/-- **1-Shot Single-Branch Multi-Obstacle + Open-Room Exterior Gate (`swFinalGroupA2_singleBranch_multiObs_and_room_gate`)**:
Simultaneously discharges `#9 hC_inj`, `#10 hC_punc_lower`, `#11 hZeroWall`, AND
`swFinalBasePunc C' u δ ⊆ U_req` (for ANY open room `U_req`, e.g., `W_base x ⊆ swFinalRoom01_U_base_req x`,
which immediately yields `#14 hBase_P1`, `#15 hBase_zero`, `#16 hBase_N`, `#38 hD_disj_allBase`,
`#39 hTop_core_base`!) while preserving `core`, `BasePunc` inclusion, and verbatim `#17 hRim_in`! -/
theorem swFinalGroupA2_singleBranch_multiObs_and_room_gate
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (x : SwFinalGroupFPosIdx Sel)
    (C : SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : ℕ} (u : Fin g → Euc 2) (δ ε : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hε0 : ∀ j, 0 < ε j) {r_c : ℝ} (hrc1 : r_c < 1)
    {U_req : Set M} (hU_open : IsOpen U_req)
    (hBdy_U : Set.range (extra05E_sub25_parBdry x.1).map ⊆ U_req)
    (hC_inj : Set.InjOn C.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
    (hCore_clear : ∀ u' : ClosedD2, (u' : Euc 2) ∈ OpenD2 →
      (∀ j : Fin g, δ j ≤ ‖(u' : Euc 2) - u j‖) →
      C.disc.core u' ∉ (v6StepDKbB Qv ∪ (S1.T x.1.1).stage.toThickened.thickening) ∧
      C.disc.core u' ∈ U_req)
    (hKeep_clear : ∀ (j : Fin g) (p : StandardHandle),
      p.1.1 ∈ Metric.closedBall (u j) ((1 + ε j) * δ j) →
      (∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖) → (p.1 : Euc 2) ∈ OpenD2 →
      C.disc.framing p ∉ (v6StepDKbB Qv ∪ (S1.T x.1.1).stage.toThickened.thickening) ∧
      C.disc.framing p ∈ U_req)
    (hCollar_clear : ∀ p : StandardHandle, r_c ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
      C.disc.framing p ∉ (v6StepDKbB Qv ∪ (S1.T x.1.1).stage.toThickened.thickening)) :
    let P_keep : Set (Euc 2) := ⋃ j : Fin g, Metric.closedBall (u j) ((1 + ε j) * δ j)
    ∃ C' : SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ u' : ClosedD2, C'.disc.core u' = C.disc.core u') ∧
      (∀ p : StandardHandle, p.1.1 ∈ P_keep → C'.disc.framing p = C.disc.framing p) ∧
      (∀ (j : Fin g) (q : attachingRegion),
        C'.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) =
          C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1))) ∧
      C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆
        C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∧
      Set.InjOn C'.disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) ∧
      Disjoint
        (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})
        (S1.T x.1.1).stage.toThickened.thickening ∧
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
      C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆ U_req := by
  intro P_keep
  have hBdy_Uc : Disjoint (Set.range (extra05E_sub25_parBdry x.1).map) U_reqᶜ :=
    Set.disjoint_compl_right_iff_subset.mpr hBdy_U
  obtain ⟨r_bdy, hr_gt, hr_lt1, hCollar_U⟩ :=
    swFinalGroupA2_closed_clear_collar_of_bdy_disj C hU_open.isClosed_compl hBdy_Uc hrc1
  let Z_tot : Set M := (v6StepDKbB Qv ∪ (S1.T x.1.1).stage.toThickened.thickening) ∪ U_reqᶜ
  have hZtot_cl : IsClosed Z_tot :=
    ((bdyV2_v6StepDKbB_isClosed Qv).union
      (S1.T x.1.1).stage.toThickened.isCompact_thickening.isClosed).union hU_open.isClosed_compl
  obtain ⟨C', _, _, _, _, hCore', hFr', hRim', hInj', hSub', _, hClear'⟩ :=
    swP1LinkA03_zeroWall_puncturedCap_exteriorGate_for_sub24_08D C hZtot_cl u δ ε hδ0 hε0 hr_lt1
      (fun u' huE huR => by
        have huO : (u' : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (huR.trans_lt hr_lt1)
        obtain ⟨h1, h2⟩ := hCore_clear u' huO huE
        exact fun h => h.elim h1 (fun hU => hU h2))
      (fun j p hpP hpE hpR => by
        have hpO : (p.1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (hpR.trans_lt hr_lt1)
        obtain ⟨h1, h2⟩ := hKeep_clear j p hpP hpE hpO
        exact fun h => h.elim h1 (fun hU => hU h2))
      (fun p hlo hlt h => h.elim
        (hCollar_clear p (hr_gt.le.trans hlo) hlt)
        (hCollar_U p hlo))
      hC_inj
  refine ⟨C', hCore', fun p hp => hFr' p (Or.inl hp), hRim', hSub', hInj', ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨p, ⟨hpO, hpE⟩, rfl⟩ hT
    rw [← C'.disc.extMap_eq] at hT
    exact hClear' p.1.1 (mem_ball_zero_iff.mp hpO) hpE p.2 (Or.inl (Or.inr hT))
  · intro u' hu1 huE v hv6
    exact hClear' u' hu1 huE v (Or.inl (Or.inl hv6))
  · rintro _ ⟨p, hpE, rfl⟩
    by_cases hp1 : ‖(p.1 : Euc 2)‖ < 1
    · by_contra hnotU
      have hnotU' : C'.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2.1)) ∈ U_reqᶜ := by
        change C'.disc.extMap (handleToEuc4 p) ∉ U_req
        rw [C'.disc.extMap_eq]; exact hnotU
      exact hClear' p.1.1 hp1 hpE p.2 (Or.inr hnotU')
    · have hp_eq : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt hp1)
      let p_att : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp_eq⟩
      have heq : C'.disc.framing p = (extra05E_sub25_parBdry x.1).map p_att := C'.disc.agrees_boundary p_att
      rw [heq]; exact hBdy_U ⟨p_att, rfl⟩

/-- Every punctured positive-branch base cap with `∀ j, ‖u x j‖ + δ x j < 1` meets its own
Stage-1 surface `(S1.T x.1.1).stage.toThickened.thickening` at `extra05E_baseAttPt`. -/
theorem swFinalGroupA2_basePunc_meets_ownStage1
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {g : SwFinalGroupFPosIdx Sel → ℕ}
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (hu_lt1 : ∀ x (j : Fin (g x)), ‖u x j‖ + δ x j < 1)
    (x : SwFinalGroupFPosIdx Sel) :
    (swFinalBasePunc C u δ x ∩ (S1.T x.1.1).stage.toThickened.thickening).Nonempty := by
  refine ⟨(extra05E_sub25_parBdry x.1).map extra05E_baseAttPt, ?_, ?_⟩
  · refine ⟨extra05E_baseAttPt.1, fun j => ?_, (C x).disc.agrees_boundary extra05E_baseAttPt⟩
    have h1 : ‖(extra05E_baseAttPt.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp extra05E_baseAttPt.2
    have htri := norm_sub_norm_le (extra05E_baseAttPt.1.1 : Euc 2) (u x j)
    linarith [hu_lt1 x j]
  · rcases x with ⟨⟨k, ⟨j | j, _⟩⟩, _⟩
    · exact (S1.T k).stage.toThickened.basisA_subset j ⟨extra05E_baseAttPt, rfl⟩
    · exact (S1.T k).stage.toThickened.basisB_subset j ⟨extra05E_baseAttPt, rfl⟩

/-- **Unconditional `#13 hBase_lf` (and `LocallyFinite N_br`) from `HasControlDiameter` + `hBase_N`**:
Requires ZERO prior `LocallyFinite` assumption on `N_br`! -/
theorem swFinalGroupA2_hBase_lf_of_N_small
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {g : SwFinalGroupFPosIdx Sel → ℕ}
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (hu_lt1 : ∀ x (j : Fin (g x)), ‖u x j‖ + δ x j < 1)
    {η : ControlRadius} (N_br : SwFinalGroupFPosIdx Sel → Set M)
    (hN_small : ∀ x, HasControlDiameter r η (N_br x))
    (hBase_N : ∀ x, swFinalBasePunc C u δ x ⊆ N_br x) :
    LocallyFinite N_br ∧ LocallyFinite (swFinalBasePunc C u δ) := by
  have hN_lf : LocallyFinite N_br :=
    swFinal_locallyFinite_of_branchRooms
      (fun x => (swFinalGroupA2_basePunc_meets_ownStage1 C u δ hu_lt1 x).mono
        (Set.inter_subset_inter_left _ (hBase_N x)))
      hN_small
  exact ⟨hN_lf, hN_lf.subset hBase_N⟩

/-! ## Section 3: 1-Call Group-A2 → `SwFinal_98.SwFinalInstAPack` (`17/45` Fields `#2–#16, #38, #39`) -/

/-- **1-Call `SwFinalInstAPack` Closer (from pre-existing `hC_inj₀` + pairwise-disjoint compact core/keep skeletons)**:
Expands the compact skeletons `CorePunc ∪ PKeepPunc ∪ range b_x.map ⊆ swFinalRoom01_U_base_req`
into open PW+LF rooms `W_base x`, applies `swFinalGroupA2_singleBranch_multiObs_and_room_gate` on
every `x : SwFinalGroupFPosIdx Sel`, and delivers **`SwFinal_98.SwFinalInstAPack`** (`#2–#16, #38, #39`,
all 17 Group-A fields verbatim!) while preserving `core` and verbatim `#17 hRim_in`! -/
theorem swFinalGroupA2_instAPack_of_inj_and_coreKeep_pw
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (C₀ : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src r_c : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hrc1 : ∀ x, r_c x < 1)
    (hC_inj₀ : ∀ x, Set.InjOn (C₀ x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hCore_clear : ∀ x (u' : ClosedD2), (u' : Euc 2) ∈ OpenD2 →
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖) →
      (C₀ x).disc.core u' ∉ (v6StepDKbB Qv ∪ (S1.T x.1.1).stage.toThickened.thickening))
    (hKeep_clear : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p : StandardHandle),
      p.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) →
      (∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖) →
      (p.1 : Euc 2) ∈ OpenD2 →
      (C₀ x).disc.framing p ∉ (v6StepDKbB Qv ∪ (S1.T x.1.1).stage.toThickened.thickening))
    (hCollar_clear : ∀ x (p : StandardHandle), r_c x ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
      (C₀ x).disc.framing p ∉ (v6StepDKbB Qv ∪ (S1.T x.1.1).stage.toThickened.thickening))
    (hSkel_sub : ∀ x,
      ((C₀ x).disc.core '' {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖} ∪
       (C₀ x).disc.framing '' {p : StandardHandle |
         (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖) ∧
         p.1.1 ∈ ⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)} ∪
       Set.range (extra05E_sub25_parBdry x.1).map) ⊆
      swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x)
    (hSkel_pw : Pairwise (Disjoint on fun x : SwFinalGroupFPosIdx Sel =>
      (C₀ x).disc.core '' {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖} ∪
      (C₀ x).disc.framing '' {p : StandardHandle |
        (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖) ∧
        p.1.1 ∈ ⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)} ∪
      Set.range (extra05E_sub25_parBdry x.1).map)) :
    ∃ (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
      (W_base : SwFinalGroupFPosIdx Sel → Set M),
      (∀ x (u' : ClosedD2), (C x).disc.core u' = (C₀ x).disc.core u') ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (C₀ x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, swFinalBasePunc C u δ x ⊆ swFinalBasePunc C₀ u δ x) ∧
      (∀ x, IsOpen (W_base x)) ∧
      Pairwise (Disjoint on W_base) ∧
      LocallyFinite W_base ∧
      (∀ x, swFinalBasePunc C u δ x ⊆ W_base x) ∧
      (∀ x, W_base x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x) ∧
      SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (Metric.isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let Skel (x : SwFinalGroupFPosIdx Sel) : Set M :=
    (C₀ x).disc.core '' {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖} ∪
    (C₀ x).disc.framing '' {p : StandardHandle |
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖) ∧
      p.1.1 ∈ ⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)} ∪
    Set.range (extra05E_sub25_parBdry x.1).map
  have hSkel_cl (x : SwFinalGroupFPosIdx Sel) : IsClosed (Skel x) := by
    have hE_u : IsClosed {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖} := by
      have hEq : {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖} =
          ⋂ j, {u' : ClosedD2 | δ x j ≤ ‖(u' : Euc 2) - u x j‖} := by ext a; simp
      rw [hEq]; exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
    have hE_p : IsClosed {p : StandardHandle |
        (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖) ∧
        p.1.1 ∈ ⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)} := by
      have h1 : IsClosed {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
        have hEq : {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} =
            ⋂ j, {p : StandardHandle | δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by ext p; simp
        rw [hEq]; exact isClosed_iInter fun j => isClosed_le continuous_const
          (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
      have h2 : IsClosed (⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)) :=
        isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
      exact h1.inter (h2.preimage (continuous_subtype_val.comp continuous_fst))
    exact ((hE_u.isCompact.image (C₀ x).disc.core.continuous).isClosed.union
      (hE_p.isCompact.image (C₀ x).disc.framing.continuous).isClosed).union
      (isCompact_range (extra05E_sub25_parBdry x.1).isEmbedding.continuous).isClosed
  have hSkel_lf : LocallyFinite Skel :=
    (swFinalRoom01_N_br_lf Sel R).subset fun x =>
      (hSkel_sub x).trans (swFinalRoom01_U_base_req_props hFull h04A x).2.1
  obtain ⟨W_base, hW_open, hSkel_W, hW_sub, hW_pw, hW_lf⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms Skel
      (swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext)
      hSkel_cl hSkel_pw hSkel_lf
      (fun x => (swFinalRoom01_U_base_req_props hFull h04A x).1)
      hSkel_sub
  have hEach (x : SwFinalGroupFPosIdx Sel) :
      ∃ C' : SmoothCap4D (extra05E_sub25_parBdry x.1),
        (∀ u' : ClosedD2, C'.disc.core u' = (C₀ x).disc.core u') ∧
        (∀ (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
          C'.disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
            (C₀ x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
        C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ⊆
          (C₀ x).disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ∧
        Set.InjOn C'.disc.extMap
          (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) ∧
        Disjoint
          (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
          (S1.T x.1.1).stage.toThickened.thickening ∧
        (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
          ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
        C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ⊆ W_base x := by
    obtain ⟨C', hCore', _, hRim', hSub', hInj', hLow', hZero', hInW'⟩ :=
      swFinalGroupA2_singleBranch_multiObs_and_room_gate x (C₀ x) (u x) (δ x) (ε_p x)
        (hCollar.hδ0 x) (hCollar.hε0 x) (hrc1 x) (hW_open x)
        (Set.subset_union_right.trans (hSkel_W x))
        (hC_inj₀ x)
        (fun u' huO huE => ⟨hCore_clear x u' huO huE,
          hSkel_W x (Or.inl (Or.inl ⟨u', huE, rfl⟩))⟩)
        (fun j p hpP hpE hpO => ⟨hKeep_clear x j p hpP hpE hpO,
          hSkel_W x (Or.inl (Or.inr ⟨p, ⟨hpE, Set.mem_iUnion.mpr ⟨j, hpP⟩⟩, rfl⟩))⟩)
        (hCollar_clear x)
    exact ⟨C', hCore', hRim', hSub', hInj', hLow', hZero', hInW'⟩
  choose C hC using hEach
  have hBase_pw : Pairwise (Disjoint on swFinalBasePunc C u δ) :=
    fun x y hxy => (hW_pw hxy).mono (hC x).2.2.2.2.2.2 (hC y).2.2.2.2.2.2
  have hBase_Ureq (x : SwFinalGroupFPosIdx Sel) :
      swFinalBasePunc C u δ x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x :=
    (hC x).2.2.2.2.2.2.trans (hW_sub x)
  exact ⟨C, W_base, fun x => (hC x).1, fun x => (hC x).2.1, fun x => (hC x).2.2.1,
    hW_open, hW_pw, hW_lf, fun x => (hC x).2.2.2.2.2.2, hW_sub,
    swFinal98_instAPack_of_U_base_req hFull h04A hCollar
      (fun x => (hC x).2.2.2.1) (fun x => (hC x).2.2.2.2.1) (fun x => (hC x).2.2.2.2.2.1)
      hBase_pw hBase_Ureq⟩

/-- **1-Call `SwFinalInstAPack` Closer (upgrading pure 2D-core injectivity + `Keep` injectivity automatically!)**:
Combines `swFinalGroupA2_punctured_injOn_of_core_and_keep` + `swFinalGroupA2_instAPack_of_inj_and_coreKeep_pw`
to deliver ALL 17 Group-A fields (`SwFinal_98.SwFinalInstAPack`, `#2–#16, #38, #39`) from pure
2D-core injectivity + kept-collar injectivity + pairwise-disjoint compact core/keep skeletons! -/
theorem swFinalGroupA2_instAPack_of_core_and_keep_pw
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (C₀ : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src r_c : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hrc1 : ∀ x, r_c x < 1)
    (hCore_inj : ∀ x, Set.InjOn (C₀ x).disc.core
      {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖})
    (hKeep_inj : ∀ x, Set.InjOn (C₀ x).disc.framing
      {p : StandardHandle | (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖) ∧
        (p.1.1 ∈ (⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)) ∨
          r_c x ≤ ‖p.1.1‖)})
    (hCore_disj_keep : ∀ x (u' : ClosedD2),
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖) →
      ¬ (u'.1 ∈ (⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)) ∨
          r_c x ≤ ‖u'.1‖) →
      (C₀ x).disc.core u' ∉ (C₀ x).disc.framing ''
        {p : StandardHandle | (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖) ∧
          (p.1.1 ∈ (⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)) ∨
            r_c x ≤ ‖p.1.1‖)})
    (hCore_clear : ∀ x (u' : ClosedD2), (u' : Euc 2) ∈ OpenD2 →
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖) →
      (C₀ x).disc.core u' ∉ (v6StepDKbB Qv ∪ (S1.T x.1.1).stage.toThickened.thickening))
    (hKeep_clear : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p : StandardHandle),
      p.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) →
      (∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖) →
      (p.1 : Euc 2) ∈ OpenD2 →
      (C₀ x).disc.framing p ∉ (v6StepDKbB Qv ∪ (S1.T x.1.1).stage.toThickened.thickening))
    (hCollar_clear : ∀ x (p : StandardHandle), r_c x ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
      (C₀ x).disc.framing p ∉ (v6StepDKbB Qv ∪ (S1.T x.1.1).stage.toThickened.thickening))
    (hSkel_sub : ∀ x,
      ((C₀ x).disc.core '' {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖} ∪
       (C₀ x).disc.framing '' {p : StandardHandle |
         (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖) ∧
         p.1.1 ∈ ⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)} ∪
       Set.range (extra05E_sub25_parBdry x.1).map) ⊆
      swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x)
    (hSkel_pw : Pairwise (Disjoint on fun x : SwFinalGroupFPosIdx Sel =>
      (C₀ x).disc.core '' {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖} ∪
      (C₀ x).disc.framing '' {p : StandardHandle |
        (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖) ∧
        p.1.1 ∈ ⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)} ∪
      Set.range (extra05E_sub25_parBdry x.1).map)) :
    ∃ (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
      (W_base : SwFinalGroupFPosIdx Sel → Set M),
      (∀ x (u' : ClosedD2), (C x).disc.core u' = (C₀ x).disc.core u') ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (C₀ x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, swFinalBasePunc C u δ x ⊆ swFinalBasePunc C₀ u δ x) ∧
      (∀ x, IsOpen (W_base x)) ∧
      Pairwise (Disjoint on W_base) ∧
      LocallyFinite W_base ∧
      (∀ x, swFinalBasePunc C u δ x ⊆ W_base x) ∧
      (∀ x, W_base x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x) ∧
      SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p := by
  have hStep1 (x : SwFinalGroupFPosIdx Sel) :=
    swFinalGroupA2_punctured_injOn_of_core_and_keep (C₀ x) (u x) (δ x) (ε_p x)
      (hCollar.hδ0 x) (hCollar.hε0 x) (hrc1 x) (hCore_inj x) (hKeep_inj x) (hCore_disj_keep x)
  choose C₁ σ₁ _ _ _ hCore₁ hFr₁ hRim₁ hSub₁ _ hInj₁ using hStep1
  have hSkel_eq (x : SwFinalGroupFPosIdx Sel) :
      ((C₁ x).disc.core '' {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖} ∪
       (C₁ x).disc.framing '' {p : StandardHandle |
         (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖) ∧
         p.1.1 ∈ ⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)} ∪
       Set.range (extra05E_sub25_parBdry x.1).map) =
      ((C₀ x).disc.core '' {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(u' : Euc 2) - u x j‖} ∪
       (C₀ x).disc.framing '' {p : StandardHandle |
         (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖) ∧
         p.1.1 ∈ ⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)} ∪
       Set.range (extra05E_sub25_parBdry x.1).map) := by
    congr 1; congr 1
    · ext y; simp [hCore₁ x]
    · ext y; constructor
      · rintro ⟨p, ⟨hpE, hpP⟩, rfl⟩; exact ⟨p, ⟨hpE, hpP⟩, (hFr₁ x p (Or.inl hpP)).symm⟩
      · rintro ⟨p, ⟨hpE, hpP⟩, rfl⟩; exact ⟨p, ⟨hpE, hpP⟩, hFr₁ x p (Or.inl hpP)⟩
  obtain ⟨C, W_base, hCore, hRim, hSub, hW_open, hW_pw, hW_lf, hInW, hW_sub, hPack⟩ :=
    swFinalGroupA2_instAPack_of_inj_and_coreKeep_pw hFull h04A C₁ hCollar hrc1 hInj₁
      (fun x u' huO huE => by rw [hCore₁ x u']; exact hCore_clear x u' huO huE)
      (fun x j p hpP hpE hpO => by
        rw [hFr₁ x p (Or.inl (Set.mem_iUnion.mpr ⟨j, hpP⟩))]; exact hKeep_clear x j p hpP hpE hpO)
      (fun x p hlo hlt => by rw [hFr₁ x p (Or.inr hlo)]; exact hCollar_clear x p hlo hlt)
      (fun x => by rw [hSkel_eq x]; exact hSkel_sub x)
      (fun x y hxy => by dsimp only [Function.onFun]; rw [hSkel_eq x, hSkel_eq y]; exact hSkel_pw hxy)
  exact ⟨C, W_base, fun x u' => (hCore x u').trans (hCore₁ x u'),
    fun x j q => (hRim x j q).trans (hRim₁ x j q),
    fun x => (hSub x).trans (hSub₁ x),
    hW_open, hW_pw, hW_lf, hInW, hW_sub, hPack⟩

end GroupA2ClearanceAndInstA

#print axioms Poincare4DModern.Core.swFinalGroupA2_punctured_injOn_of_core_and_keep
#print axioms Poincare4DModern.Core.swFinalGroupA2_closed_clear_collar_of_bdy_disj
#print axioms Poincare4DModern.Core.swFinalGroupA2_parBdry_disj_zeroCores
#print axioms Poincare4DModern.Core.swFinalGroupA2_singleBranch_multiObs_and_room_gate
#print axioms Poincare4DModern.Core.swFinalGroupA2_basePunc_meets_ownStage1
#print axioms Poincare4DModern.Core.swFinalGroupA2_hBase_lf_of_N_small
#print axioms Poincare4DModern.Core.swFinalGroupA2_instAPack_of_inj_and_coreKeep_pw
#print axioms Poincare4DModern.Core.swFinalGroupA2_instAPack_of_core_and_keep_pw

end Poincare4DModern.Core
