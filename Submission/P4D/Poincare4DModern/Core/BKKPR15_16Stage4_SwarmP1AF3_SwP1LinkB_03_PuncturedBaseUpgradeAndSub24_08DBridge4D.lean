/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkB_02_CheckAndClose02Z2Shortcut4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_08_CombinedABBranchBaseCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08D_LinkBEndToEndPoleAndFlankJoin4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_04B_SimultaneousPositiveCapCoreClearance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `SwP1LinkB_03`: Punctured-Base Mixed A+B Upgrade, Exact Puncture-Collar Restoration & Canonical `Sub24_08D` Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkB_03_PuncturedBaseUpgradeAndSub24_08DBridge4D`)

Compact (`≤22 KB`), zero-overlap closing module under `SwP1LinkB_*` resolving `#416` #1/#2, `#417`,
`#425`, and the unified `#432` zero-wall A+B route:

1. **Exact Puncture-Collar Restoration (`swP1LinkB03_restore_puncture_collars`)**:
   Given `(C, C', ρ_ext)` agreeing via `C'.disc.extMap z = C.disc.extMap (u, ρ_ext u • v)` outside
   `⋃ i, ball (c i) (R_out i)`, restores **`C''.disc.extMap (u, v) = C.disc.extMap (u, v)` verbatim
   on EVERY puncture collar `closedBall (u_p j) ((1 + ε j) * δ j) × Euc 2`** (`#416` #2 for
   `Sub24_08D.hRim_in`!), while keeping `C''.disc.extMap = C'.disc.extMap` verbatim on every wall
   patch `closedBall (c i) (R_out i)` and `R_src ≤ ‖u‖`, and preserving same-base fiber containment
   in `C` across the puncture buffer.
2. **Punctured-Exterior Upgrade of `SwBBPush_06` + `SwAlphaBody_08` (`swP1LinkB03_puncturedBase_singleBranch_mixedAB` & `swP1LinkB03_allPosBranches_puncturedBase_mixedAB`)**:
   Weakens `hC_P1`, `hC_emp`, `hC_U` (and `hC_ownS1`) from whole pre-puncture `range C.disc.framing`
   to the **punctured base** `swP1LinkB03PuncBase C u_p δ` (`#416` #1), restores verbatim puncture
   collars (`#416` #2), and directly exports `Sub24_08D`'s `hPatch_fiberImg`, `hBad_conv`, and
   `hOutside_clear` (plus simultaneous `∀ x : Ipos` pairwise disjointness).
3. **Direct Unified Zero-Wall A+B Bridge into `Sub24_08D` (`swP1LinkB03_positiveBranch_halfBranch_of_zeroWallPuncturedBase_and_arms`)**:
   Pipes a punctured base cap `C` clearing `v6StepDKbB Qv` on its punctured 2D core + puncture
   collars + native outer collar (the `#432` unified A+B route!) through `SwP1LinkB_02`'s
   `P_keep`-preserving exterior gate (automatically preserving `hC_inj`, `hC_punc_lower`, and
   verbatim `hRim_in` against ORIGINAL `C`!) + `g ≥ 1` Link-B arms straight into
   `Sub24_08D.sub24_08D_positiveBranch_halfBranch_of_tubeArms` → `CdxSolUltraHalfBranch (sep := sep) x`.
4. **Canonical Fixed-Instance Closure (`swP1LinkB03_canonical_P1P2_and_controlledInvariant_of_positiveOpenCore`)**:
   On ONE fixed canonical `(S1, sep, G, Sel)` instance (`#417`, zero `∀ G, Sel`), upgrades open
   top-cap core clearance via `CdxSolUltra_04B` + `CdxSolUltra_03H` + `Sub24_08D` into BOTH
   `SwV3BSub32P1Good sep st ∧ SwV3BSub32P2Good sep st CA CB` AND
   `∃ S2, CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2`.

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

/-- Punctured handle domain `{p : StandardHandle | ∀ j, δ j ≤ ‖p.1 - u_p j‖}`. -/
def swP1LinkB03PuncDom {g : ℕ} (u_p : Fin g → Euc 2) (δ : Fin g → ℝ) : Set StandardHandle :=
  {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖}

/-- Punctured base carrier `C.disc.framing '' swP1LinkB03PuncDom u_p δ`. -/
def swP1LinkB03PuncBase {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {L : Set M} {b : FramedDiskBoundary M L}
    (C : SmoothCap4D b) {g : ℕ} (u_p : Fin g → Euc 2) (δ : Fin g → ℝ) : Set M :=
  C.disc.framing '' swP1LinkB03PuncDom u_p δ

private lemma swP1LinkB03_fst (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swP1LinkB03_snd (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swP1LinkB03_fst_handle (p : StandardHandle) : euc4FstCLM (handleToEuc4 p) = p.1.1 :=
  swP1LinkB03_fst p.1.1 p.2.1

private lemma swP1LinkB03_snd_handle (p : StandardHandle) : euc4SndCLM (handleToEuc4 p) = p.2.1 :=
  swP1LinkB03_snd p.1.1 p.2.1

private theorem swP1LinkB03Scale4_cd {ρ : Euc 2 → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (swP1LinkB02Scale4 ρ) :=
  euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
    ((hρ.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))

private theorem swP1LinkB03Scale4_inj {ρ : Euc 2 → ℝ} (hρ_pos : ∀ u, 0 < ρ u) :
    Function.Injective (swP1LinkB02Scale4 ρ) := by
  intro z₁ z₂ hEq
  have h1 : euc4FstCLM z₁ = euc4FstCLM z₂ := by
    have := congrArg euc4FstCLM hEq
    simpa [swP1LinkB02Scale4, swP1LinkB03_fst] using this
  have h2 : euc4SndCLM z₁ = euc4SndCLM z₂ := by
    have := congrArg euc4SndCLM hEq
    simp only [swP1LinkB02Scale4, swP1LinkB03_snd, h1] at this
    exact smul_right_injective (Euc 2) (hρ_pos _).ne' this
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
  exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2)

private theorem swP1LinkB03Scale4_bij {ρ : Euc 2 → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ u, 0 < ρ u) (z : Euc4) :
    Function.Bijective (fderiv ℝ (swP1LinkB02Scale4 ρ) z) := by
  let invF : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 (euc4FstCLM w, (ρ (euc4FstCLM w))⁻¹ • euc4SndCLM w)
  have hinv_cd : ContDiff ℝ ∞ invF :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (((hρ.comp euc4FstCLM.contDiff).inv fun w => (hρ_pos _).ne').smul euc4SndCLM.contDiff))
  have hleft : invF ∘ swP1LinkB02Scale4 ρ = id := funext fun x => by
    dsimp only [Function.comp_apply, invF, swP1LinkB02Scale4, id_eq]
    rw [swP1LinkB03_fst, swP1LinkB03_snd, smul_smul, inv_mul_cancel₀ (hρ_pos _).ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod x
  have hcomp : (fderiv ℝ invF (swP1LinkB02Scale4 ρ z)).comp
      (fderiv ℝ (swP1LinkB02Scale4 ρ) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (hinv_cd.differentiable (by simp) _)
      ((swP1LinkB03Scale4_cd hρ).differentiable (by simp) z), hleft, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swP1LinkB02Scale4 ρ) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha; exact ha.symm.trans hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private theorem swP1LinkB03_isClosed_emptyBranchCores
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {L : Set M} {I : Type} {B : I → FramedDiskBoundary M L} {C0 : ∀ x, SmoothCap4D (B x)}
    {O : SmoothOrientation4D M} {Zopen : Set M} {Zcore : I → Set M}
    (G : Extra05EGenericCapFamily B C0 O Zopen Zcore) (Sel : Extra05EPunctureSelection G) :
    IsClosed (⋃ z : {z : I // Sel.P z = ∅}, Set.range (G.C z.1).disc.core) := by
  let _ : CompactSpace ClosedD2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  exact ((G.lf.comp_injective Subtype.val_injective).subset
    fun z => (G.C z.1).disc.range_core_subset).isClosed_iUnion
    fun z => (isCompact_range (G.C z.1).disc.core.continuous).isClosed

/-! ## Section 1: Exact Puncture-Collar Restoration (`#416` #2) -/

section RestorePunctureCollars

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Exact Puncture-Collar Restoration (`swP1LinkB03_restore_puncture_collars`)**:
Given `(C, C', ρ_ext)` with `C'.disc.extMap z = C.disc.extMap (u, ρ_ext u • v)` outside
`⋃ i, ball (c i) (R_out i)`, restores **`C''.disc.extMap (u, v) = C.disc.extMap (u, v)` verbatim
on EVERY puncture collar `closedBall (u_p j) ((1 + ε j) * δ j) × Euc 2`**, while keeping
`C''.disc.extMap = C'.disc.extMap` verbatim on every wall patch `closedBall (c i) (R_out i)` and on
`R_src ≤ ‖u‖`, and preserving same-base fiber containment inside `C` on the puncture buffer! -/
theorem swP1LinkB03_restore_puncture_collars
    {L : Set M} {b : FramedDiskBoundary M L} (C C' : SmoothCap4D b)
    {ρ_ext : Euc 2 → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ_ext)
    (hρ_bd : ∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1)
    {g m : ℕ} {R_src R_bdy : ℝ} (hRsrc_lt : R_src < R_bdy) (hRb1 : R_bdy < 1)
    (hρ_bdy : ∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1)
    (u_p : Fin g → Euc 2) (δ ε : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hε0 : ∀ j, 0 < ε j)
    (hu_col_in : ∀ j, ‖u_p j‖ + (1 + ε j) * δ j < R_src)
    (hu_col_disj : Pairwise fun j₁ j₂ : Fin g =>
      (1 + ε j₁) * δ j₁ + (1 + ε j₂) * δ j₂ < ‖u_p j₁ - u_p j₂‖)
    (c : Fin m → Euc 2) (R_out : Fin m → ℝ)
    (hc_avoid_col : ∀ (i : Fin m) (j : Fin g), R_out i + (1 + ε j) * δ j < ‖c i - u_p j‖)
    (hcore' : ∀ u : ClosedD2, C'.disc.core u = C.disc.core u)
    (hext' : ∀ z : Euc4, (∀ i : Fin m, R_out i ≤ ‖euc4FstCLM z - c i‖) →
      C'.disc.extMap z = C.disc.extMap (swP1LinkB02Scale4 ρ_ext z)) :
    ∃ (C'' : SmoothCap4D b) (ρ_ext'' : Euc 2 → ℝ) (η_buf : ℝ),
      0 < η_buf ∧
      (∀ (i : Fin m) (j : Fin g), R_out i + ((1 + ε j) * δ j + η_buf) < ‖c i - u_p j‖) ∧
      ContDiff ℝ ∞ ρ_ext'' ∧
      (∀ u, 0 < ρ_ext'' u ∧ ρ_ext'' u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext'' u = 1) ∧
      (∀ j (u : Euc 2), u ∈ closedBall (u_p j) ((1 + ε j) * δ j) → ρ_ext'' u = 1) ∧
      (∀ u : ClosedD2, C''.disc.core u = C.disc.core u) ∧
      (∀ j (u : Euc 2), u ∈ closedBall (u_p j) ((1 + ε j) * δ j) → ∀ v : Euc 2,
        C''.disc.extMap (euc2ProdToEuc4 (u, v)) = C.disc.extMap (euc2ProdToEuc4 (u, v))) ∧
      (∀ z : Euc4, (∀ j : Fin g, (1 + ε j) * δ j + η_buf ≤ ‖euc4FstCLM z - u_p j‖) →
        C''.disc.extMap z = C'.disc.extMap z) ∧
      (∀ i (u : Euc 2), u ∈ closedBall (c i) (R_out i) → ∀ v : Euc 2,
        C''.disc.extMap (euc2ProdToEuc4 (u, v)) = C'.disc.extMap (euc2ProdToEuc4 (u, v))) ∧
      (∀ z : Euc4, (∀ i : Fin m, R_out i ≤ ‖euc4FstCLM z - c i‖) →
        C''.disc.extMap z = C.disc.extMap (swP1LinkB02Scale4 ρ_ext'' z)) ∧
      (∀ (u v : ClosedD2), (∃ j : Fin g, ‖u.1 - u_p j‖ < (1 + ε j) * δ j + η_buf) →
        ∃ v' : ClosedD2, C''.disc.framing (u, v) = C.disc.framing (u, v')) := by
  classical
  let r₁ : Fin g → ℝ := fun j => (1 + ε j) * δ j
  have hr₁_nonneg : ∀ j, 0 ≤ r₁ j := fun j => mul_nonneg (by linarith [hε0 j]) (hδ0 j).le
  let S_gap : Finset ℝ :=
    ({1} : Finset ℝ) ∪
    (Finset.univ.image fun j : Fin g => R_src - (‖u_p j‖ + r₁ j)) ∪
    (Finset.univ.offDiag.image fun p : Fin g × Fin g =>
      (‖u_p p.1 - u_p p.2‖ - (r₁ p.1 + r₁ p.2)) / 2) ∪
    ((Finset.univ ×ˢ Finset.univ).image fun p : Fin m × Fin g =>
      (‖c p.1 - u_p p.2‖ - (R_out p.1 + r₁ p.2)) / 2)
  have hS_ne : S_gap.Nonempty := ⟨1, by simp [S_gap]⟩
  have hS_pos : ∀ s ∈ S_gap, 0 < s := by
    intro s hs
    simp only [S_gap, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      Finset.mem_offDiag, Finset.mem_product, true_and] at hs
    rcases hs with ((rfl | ⟨j, rfl⟩) | ⟨⟨j₁, j₂⟩, hne, rfl⟩) | ⟨⟨i, j⟩, rfl⟩
    · exact zero_lt_one
    · linarith [hu_col_in j]
    · linarith [hu_col_disj hne]
    · linarith [hc_avoid_col i j]
  let η_buf : ℝ := S_gap.min' hS_ne / 2
  have hη_pos : 0 < η_buf := half_pos (hS_pos _ (Finset.min'_mem S_gap hS_ne))
  have hη_lt : ∀ s ∈ S_gap, η_buf < s := fun s hs =>
    lt_of_lt_of_le (half_lt_self (hS_pos _ (Finset.min'_mem S_gap hS_ne))) (Finset.min'_le S_gap s hs)
  have hη_src : ∀ j, ‖u_p j‖ + r₁ j + η_buf < R_src := fun j => by
    have h := hη_lt (R_src - (‖u_p j‖ + r₁ j)) (by simp [S_gap])
    linarith
  have hη_disj : ∀ {j₁ j₂ : Fin g}, j₁ ≠ j₂ → (r₁ j₁ + η_buf) + (r₁ j₂ + η_buf) < ‖u_p j₁ - u_p j₂‖ := by
    intro j₁ j₂ hne
    have h := hη_lt ((‖u_p j₁ - u_p j₂‖ - (r₁ j₁ + r₁ j₂)) / 2)
      (by simp only [S_gap, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ,
            true_and]; exact Or.inl (Or.inr ⟨(j₁, j₂), hne, rfl⟩))
    linarith
  have hη_wall : ∀ (i : Fin m) (j : Fin g), R_out i + (r₁ j + η_buf) < ‖c i - u_p j‖ := fun i j => by
    have h := hη_lt ((‖c i - u_p j‖ - (R_out i + r₁ j)) / 2)
      (by simp only [S_gap, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
            and_self, true_and]; exact Or.inr ⟨(i, j), rfl⟩)
    linarith
  let r₂ : Fin g → ℝ := fun j => r₁ j + η_buf / 2
  have hr₁₂ : ∀ j, r₁ j < r₂ j := fun j => by dsimp [r₂]; linarith
  let χ : Euc 2 → ℝ := fun u => ∑ j : Fin g, swBBPush03RadCut (r₁ j) (r₂ j) (u - u_p j)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    ContDiff.sum fun j _ => (swBBPush03RadCut_contDiff (r₁ j) (r₂ j)).comp
      (contDiff_id.sub contDiff_const)
  have hχ_zero_of : ∀ (u : Euc 2), (∀ j, r₂ j ≤ ‖u - u_p j‖) → χ u = 0 := fun u hu =>
    Finset.sum_eq_zero fun j _ => swBBPush03RadCut_zero_of_ge (hr₁_nonneg j) (hr₁₂ j) (hu j)
  have hχ_bounds : ∀ u : Euc 2, 0 ≤ χ u ∧ χ u ≤ 1 := fun u => by
    by_cases hex : ∃ j : Fin g, ‖u - u_p j‖ < r₂ j
    · rcases hex with ⟨j, hj⟩
      have hsum : χ u = swBBPush03RadCut (r₁ j) (r₂ j) (u - u_p j) := by
        refine Finset.sum_eq_single j (fun j' _ hne => ?_) (fun h => (h (Finset.mem_univ j)).elim)
        have htri := norm_add_le (u_p j - u) (u - u_p j')
        rw [sub_add_sub_cancel, norm_sub_rev (u_p j) u] at htri
        have hge : r₂ j' ≤ ‖u - u_p j'‖ := by dsimp only [r₂] at hj ⊢; linarith [hη_disj hne.symm, hη_pos]
        exact swBBPush03RadCut_zero_of_ge (hr₁_nonneg j') (hr₁₂ j') hge
      rw [hsum]; exact swBBPush03RadCut_bounds (r₁ j) (r₂ j) (u - u_p j)
    · push Not at hex
      rw [hχ_zero_of u hex]; exact ⟨le_refl 0, zero_le_one⟩
  have hχ_one : ∀ j (u : Euc 2), u ∈ closedBall (u_p j) (r₁ j) → χ u = 1 := fun j u hu => by
    have hle : ‖u - u_p j‖ ≤ r₁ j := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hsum : χ u = swBBPush03RadCut (r₁ j) (r₂ j) (u - u_p j) := by
      refine Finset.sum_eq_single j (fun j' _ hne => ?_) (fun h => (h (Finset.mem_univ j)).elim)
      have htri := norm_add_le (u_p j - u) (u - u_p j')
      rw [sub_add_sub_cancel, norm_sub_rev (u_p j) u] at htri
      have hge : r₂ j' ≤ ‖u - u_p j'‖ := by dsimp only [r₂]; linarith [hη_disj hne.symm, hη_pos]
      exact swBBPush03RadCut_zero_of_ge (hr₁_nonneg j') (hr₁₂ j') hge
    rw [hsum]; exact swBBPush03RadCut_one_of_le (hr₁_nonneg j) (hr₁₂ j) hle
  let τ : Euc 2 → ℝ := fun u => 1 + χ u * ((ρ_ext u)⁻¹ - 1)
  have hτ_cd : ContDiff ℝ ∞ τ :=
    contDiff_const.add (hχ_cd.mul ((hρ_cd.inv fun u => (hρ_bd u).1.ne').sub contDiff_const))
  let ρ_ext'' : Euc 2 → ℝ := fun u => ρ_ext u * τ u
  have hρ''_cd : ContDiff ℝ ∞ ρ_ext'' := hρ_cd.mul hτ_cd
  have hρ''_eq : ∀ u, ρ_ext'' u = ρ_ext u + χ u * (1 - ρ_ext u) := fun u => by
    dsimp only [ρ_ext'', τ]
    have hne : ρ_ext u ≠ 0 := (hρ_bd u).1.ne'
    field_simp [hne]
  have hρ''_bd : ∀ u, 0 < ρ_ext'' u ∧ ρ_ext'' u ≤ 1 := fun u => by
    rw [hρ''_eq u]
    have h1 := hρ_bd u; have h2 := hχ_bounds u
    constructor
    · nlinarith
    · nlinarith
  have hbuf_out_wall : ∀ (u : Euc 2), (∃ j : Fin g, ‖u - u_p j‖ < r₁ j + η_buf) →
      ∀ i : Fin m, R_out i < ‖u - c i‖ := by
    rintro u ⟨j, hj⟩ i
    have htri := norm_add_le (c i - u) (u - u_p j)
    rw [sub_add_sub_cancel, norm_sub_rev (c i) u] at htri
    linarith [hη_wall i j]
  let fExt : Euc4 → M := C'.disc.extMap ∘ swP1LinkB02Scale4 τ
  have hfExt_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fExt :=
    C'.disc.contMDiff_extMap.comp (swP1LinkB03Scale4_cd hτ_cd).contMDiff
  have hfExt_out_wall : ∀ z : Euc4, (∀ i : Fin m, R_out i ≤ ‖euc4FstCLM z - c i‖) →
      fExt z = C.disc.extMap (swP1LinkB02Scale4 ρ_ext'' z) := fun z hz => by
    dsimp only [Function.comp_apply, fExt]
    rw [hext' (swP1LinkB02Scale4 τ z) (by simpa [swP1LinkB02Scale4, swP1LinkB03_fst] using hz)]
    congr 1
    dsimp only [swP1LinkB02Scale4]
    rw [swP1LinkB03_fst, swP1LinkB03_snd, smul_smul]
  have hfExt_eq_C' : ∀ z : Euc4, (∀ j : Fin g, r₂ j ≤ ‖euc4FstCLM z - u_p j‖) →
      fExt z = C'.disc.extMap z := fun z hz => by
    dsimp only [Function.comp_apply, fExt, swP1LinkB02Scale4]
    have hτ1 : τ (euc4FstCLM z) = 1 := by simp [τ, hχ_zero_of _ hz]
    rw [hτ1, one_smul]
    exact congrArg C'.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z)
  have hC''_frame_buf : ∀ (u v : ClosedD2), (∃ j : Fin g, ‖u.1 - u_p j‖ < r₁ j + η_buf) →
      ∃ v' : ClosedD2, fExt (handleToEuc4 (u, v)) = C.disc.framing (u, v') := fun u v hbuf => by
    let v' : ClosedD2 := ⟨ρ_ext'' u.1 • v.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ''_bd u.1).1.le]
      nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1, (hρ''_bd u.1).2]⟩
    refine ⟨v', ?_⟩
    rw [hfExt_out_wall _ (fun i => by rw [swP1LinkB03_fst_handle]; exact (hbuf_out_wall u.1 hbuf i).le),
      ← C.disc.extMap_eq (u, v')]
    congr 1; simp [swP1LinkB02Scale4, handleToEuc4, swP1LinkB03_fst, swP1LinkB03_snd, v']
  have hbij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) (handleToEuc4 p)) := by
    intro p
    let z₀ := handleToEuc4 p
    by_cases hbuf : ∃ j : Fin g, ‖p.1.1 - u_p j‖ < r₁ j + η_buf
    · let V : Set Euc4 := ⋂ i : Fin m, {z : Euc4 | R_out i < ‖euc4FstCLM z - c i‖}
      have hV_open : IsOpen V := isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
      have hz₀V : z₀ ∈ V := Set.mem_iInter.mpr fun i => by
        rw [Set.mem_ofPred_eq, swP1LinkB03_fst_handle]; exact hbuf_out_wall p.1.1 hbuf i
      have hEv : fExt =ᶠ[𝓝 z₀] (C.disc.extMap ∘ swP1LinkB02Scale4 ρ_ext'') :=
        Filter.eventually_of_mem (hV_open.mem_nhds hz₀V) fun z hz =>
          hfExt_out_wall z fun i => (Set.mem_iInter.mp hz i).le
      have hfEq : chartAt Euc4 (fExt z₀) ∘ fExt =ᶠ[𝓝 z₀]
          (chartAt Euc4 (C.disc.extMap (swP1LinkB02Scale4 ρ_ext'' z₀)) ∘ C.disc.extMap) ∘
            swP1LinkB02Scale4 ρ_ext'' := by
        rw [hEv.self_of_nhds]; exact hEv.fun_comp _
      rw [hfEq.fderiv_eq]
      let q : StandardHandle := (p.1, ⟨ρ_ext'' p.1.1 • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ''_bd p.1.1).1.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, (hρ''_bd p.1.1).2]⟩)
      have hSq : swP1LinkB02Scale4 ρ_ext'' z₀ = handleToEuc4 q := by
        simp [z₀, q, swP1LinkB02Scale4, handleToEuc4, swP1LinkB03_fst, swP1LinkB03_snd]
      have hD1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (swP1LinkB02Scale4 ρ_ext'' z₀)) ∘
          C.disc.extMap) (swP1LinkB02Scale4 ρ_ext'' z₀) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      rw [fderiv_comp z₀ hD1 ((swP1LinkB03Scale4_cd hρ''_cd).differentiable (by simp) z₀)]
      exact (hSq ▸ C.bij_fderiv q).comp (swP1LinkB03Scale4_bij hρ''_cd (fun u => (hρ''_bd u).1) z₀)
    · push Not at hbuf
      let W : Set Euc4 := ⋂ j : Fin g, {z : Euc4 | r₂ j < ‖euc4FstCLM z - u_p j‖}
      have hW_open : IsOpen W := isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
      have hz₀W : z₀ ∈ W := Set.mem_iInter.mpr fun j => by
        rw [Set.mem_ofPred_eq, swP1LinkB03_fst_handle]; dsimp only [r₂]; linarith [hbuf j, hη_pos]
      have hEv : fExt =ᶠ[𝓝 z₀] C'.disc.extMap :=
        Filter.eventually_of_mem (hW_open.mem_nhds hz₀W) fun z hz =>
          hfExt_eq_C' z fun j => (Set.mem_iInter.mp hz j).le
      have hfEq : chartAt Euc4 (fExt z₀) ∘ fExt =ᶠ[𝓝 z₀]
          chartAt Euc4 (C'.disc.extMap z₀) ∘ C'.disc.extMap := by
        rw [hEv.self_of_nhds]; exact hEv.fun_comp _
      rw [hfEq.fderiv_eq]; exact C'.bij_fderiv p
  have hsrc_ge : ∀ (u : Euc 2), R_src ≤ ‖u‖ → ∀ j : Fin g, r₁ j + η_buf ≤ ‖u - u_p j‖ := fun u hu j => by
    have htri := norm_add_le (u - u_p j) (u_p j); rw [sub_add_cancel] at htri
    linarith [hη_src j]
  let C'' : SmoothCap4D b :=
    { disc :=
        { framing := ⟨fun p => fExt (handleToEuc4 p),
            hfExt_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := fun p => by
            have hnorm : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
            have hge : ∀ j, r₂ j ≤ ‖euc4FstCLM (handleToEuc4 p.1) - u_p j‖ := fun j => by
              rw [swP1LinkB03_fst_handle]
              dsimp only [r₂]; linarith [hsrc_ge p.1.1 (by linarith) j, hη_pos]
            change fExt (handleToEuc4 p.1) = b.map p
            rw [hfExt_eq_C' _ hge, C'.disc.extMap_eq, C'.disc.agrees_boundary]
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨⟨u, v⟩, rfl⟩ hK
            by_cases hbuf : ∃ j : Fin g, ‖u.1 - u_p j‖ < r₁ j + η_buf
            · obtain ⟨v', hv'⟩ := hC''_frame_buf u v hbuf
              change fExt (handleToEuc4 (u, v)) ∈ L at hK
              rw [hv'] at hK; exact Set.disjoint_left.mp C.disc.disjoint_K ⟨(u, v'), rfl⟩ hK
            · push Not at hbuf
              have hge : ∀ j, r₂ j ≤ ‖euc4FstCLM (handleToEuc4 (u, v)) - u_p j‖ := fun j => by
                rw [swP1LinkB03_fst_handle]; dsimp only [r₂]; linarith [hbuf j, hη_pos]
              change fExt (handleToEuc4 (u, v)) ∈ L at hK
              rw [hfExt_eq_C' _ hge, C'.disc.extMap_eq] at hK
              exact Set.disjoint_left.mp C'.disc.disjoint_K ⟨(u, v), rfl⟩ hK
          locally_injective := fun p => by
            obtain ⟨V, hVp, hVinj⟩ := swFPatch_locally_inj_of_bijective_fderiv isOpen_univ
              (Set.mem_univ (handleToEuc4 p)) hfExt_cd.contMDiffOn (hbij p)
            refine ⟨handleToEuc4 ⁻¹' V,
              isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hVp,
              fun x hx y hy hEq => isEmbedding_handleToEuc4.injective (hVinj hx hy hEq)⟩
          extMap := fExt
          contMDiff_extMap := hfExt_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hbij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨⟨u, v⟩, hu, rfl⟩ hb
        by_cases hbuf : ∃ j : Fin g, ‖u.1 - u_p j‖ < r₁ j + η_buf
        · obtain ⟨v', hv'⟩ := hC''_frame_buf u v hbuf
          change fExt (handleToEuc4 (u, v)) ∈ Set.range b.map at hb
          rw [hv'] at hb; exact Set.disjoint_left.mp C.open_disj_bdy ⟨(u, v'), hu, rfl⟩ hb
        · push Not at hbuf
          have hge : ∀ j, r₂ j ≤ ‖euc4FstCLM (handleToEuc4 (u, v)) - u_p j‖ := fun j => by
            rw [swP1LinkB03_fst_handle]; dsimp only [r₂]; linarith [hbuf j, hη_pos]
          change fExt (handleToEuc4 (u, v)) ∈ Set.range b.map at hb
          rw [hfExt_eq_C' _ hge, C'.disc.extMap_eq] at hb
          exact Set.disjoint_left.mp C'.open_disj_bdy ⟨(u, v), hu, rfl⟩ hb }
  refine ⟨C'', ρ_ext'', η_buf, hη_pos, hη_wall, hρ''_cd, hρ''_bd, ?_, ?_, ?_, ?_, ?_, ?_, hfExt_out_wall, hC''_frame_buf⟩
  · intro u hu
    rw [hρ''_eq u, hρ_bdy u hu, sub_self, mul_zero, add_zero]
  · intro j u hu
    rw [hρ''_eq u, hχ_one j u hu, one_mul]; ring
  · intro u
    change fExt (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = C.disc.core u
    dsimp only [fExt, Function.comp_apply, swP1LinkB02Scale4]
    rw [swP1LinkB03_fst_handle, swP1LinkB03_snd_handle, smul_zero]
    exact (C'.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).trans (hcore' u)
  · intro j u hu v
    have hge_w : ∀ i : Fin m, R_out i ≤ ‖euc4FstCLM (euc2ProdToEuc4 (u, v)) - c i‖ := fun i => by
      rw [swP1LinkB03_fst]
      have hle : ‖u - u_p j‖ ≤ r₁ j := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      exact (hbuf_out_wall u ⟨j, by linarith⟩ i).le
    change fExt (euc2ProdToEuc4 (u, v)) = _
    rw [hfExt_out_wall _ hge_w]
    dsimp only [swP1LinkB02Scale4]
    rw [swP1LinkB03_fst, swP1LinkB03_snd, hρ''_eq u, hχ_one j u hu, one_mul,
      show ρ_ext u + (1 - ρ_ext u) = 1 by ring, one_smul]
  · intro z hz
    exact hfExt_eq_C' z fun j => by dsimp only [r₂]; linarith [hz j, hη_pos]
  · intro i u hu v
    have hle : ‖u - c i‖ ≤ R_out i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    refine hfExt_eq_C' (euc2ProdToEuc4 (u, v)) fun j => ?_
    rw [swP1LinkB03_fst]
    have htri := norm_add_le (c i - u) (u - u_p j)
    rw [sub_add_sub_cancel, norm_sub_rev (c i) u] at htri
    dsimp only [r₂]; linarith [hη_wall i j, hη_pos]

end RestorePunctureCollars

/-! ## Section 2: Punctured-Exterior Mixed A+B Base Upgrade (`#416` #1 & #2, `#425` #1) -/

section PuncturedBaseMixedAB

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- **Punctured-Exterior Single-Branch Mixed A+B Upgrade (`swP1LinkB03_puncturedBase_singleBranch_mixedAB`)**:
Upgrades `SwBBPush_06` + `SwAlphaBody_08` to require `hC_P1`, `hC_emp`, `hC_U`, and `hC_ownS1`
**ONLY on the punctured base `swP1LinkB03PuncBase C u_p δ`** (`#416` #1 — allowing A/B-partner
finger pushes inside excised `ball (u_p j) (δ j)` to cross foreign `S1.T l`!), restores
**`C''.disc.extMap = C.disc.extMap` verbatim on EVERY puncture collar `closedBall (u_p j) ((1 + ε j) * δ j)`**
(`#416` #2!), and directly exports `Sub24_08D`'s `hPatch_fiberImg`, `hBad_conv`, and `hOutside_clear`! -/
theorem swP1LinkB03_puncturedBase_singleBranch_mixedAB
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {B : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C0 : ∀ x, SmoothCap4D (B x)} {Zopen : Set M}
    {Zcore : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set M}
    (G : Extra05EGenericCapFamily B C0 P.orient Zopen Zcore)
    (Sel : Extra05EPunctureSelection G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (C : SmoothCap4D (extra05E_sub25_parBdry x))
    {Z_extra U_env : Set M} (hZ_cl : IsClosed Z_extra) (hU_open : IsOpen U_env)
    (hU_diam : HasControlDiameter r (extra05E_r1BodyRadius η_fill) U_env)
    {g m : ℕ} (isB : Fin m → Bool)
    {R_src R_bdy : ℝ} (hRsrc_lt : R_src < R_bdy) (hRb1 : R_bdy < 1)
    (u_p : Fin g → Euc 2) (δ ε : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hε0 : ∀ j, 0 < ε j)
    (hu_col_in : ∀ j, ‖u_p j‖ + (1 + ε j) * δ j < R_src)
    (hu_col_disj : Pairwise fun j₁ j₂ : Fin g =>
      (1 + ε j₁) * δ j₁ + (1 + ε j₂) * δ j₂ < ‖u_p j₁ - u_p j₂‖)
    -- Punctured-exterior-only clearances (`#416` #1!)
    (hC_P1 : Disjoint (swP1LinkB03PuncBase C u_p δ) (swBBPush06ParBranchP1Obs sep x ∪ Z_extra))
    (hC_emp : ∀ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
      Disjoint (Set.range (G.C z.1).disc.core) (swP1LinkB03PuncBase C u_p δ))
    (hC_U : swP1LinkB03PuncBase C u_p δ ⊆ U_env)
    (hC_ownS1 : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖})
      (S1.T x.1).stage.toThickened.thickening)
    -- B-partner generalized-affine real-wall patches (empty when `∀ i, isB i = false`)
    (c : Fin m → Euc 2) (r_wall R_mid R_out R_wall : Fin m → ℝ)
    (hr0 : ∀ i, isB i = true → 0 < r_wall i)
    (hrM : ∀ i, isB i = true → r_wall i < R_mid i)
    (hMo : ∀ i, isB i = true → R_mid i < R_out i)
    (hoW : ∀ i, isB i = true → R_out i ≤ R_wall i)
    (hc_in : ∀ i, isB i = true → ‖c i‖ + R_wall i < R_src)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m =>
      isB i₁ = true → isB i₂ = true → R_wall i₁ + R_wall i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_col : ∀ (i : Fin m) (j : Fin g), isB i = true →
      R_wall i + (1 + ε j) * δ j < ‖c i - u_p j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (A_of : Fin m → Fin 2 → Fin 2 → ℝ)
    (hθ_of : ∀ i, isB i = true → |θ_of i| ≤ 3 / 4)
    (he0_of : ∀ i, isB i = true → e_of i ≠ 0)
    (he_of : ∀ i, isB i = true → |e_of i| ≤ 1 / 4)
    (hdet_of : ∀ i, isB i = true → swBBPush03Det2 (A_of i) ≠ 0)
    (hbox_in : ∀ i, isB i = true → ∀ u' : Euc 2, ‖u' - c i‖ < R_out i →
      euc2ProdToEuc4 (u', 0) ∈ swBBPush06GenAffineBox (A_of i) (c i))
    (hseg_strict : ∀ i, isB i = true →
      Real.sqrt ((1 - Real.sin (θ_of i) ^ 2) * (A_of i 0 0 ^ 2 + A_of i 0 1 ^ 2)) /
        |swBBPush03Det2 (A_of i)| < r_wall i)
    (hcore_eq : ∀ i, isB i = true → ∀ u' : Euc 2, ‖u' - c i‖ < R_out i →
      swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i)
        (euc2ProdToEuc4 (u', 0)) = C.disc.extMap (euc2ProdToEuc4 (u', 0)))
    (hDock_clear : ∀ i, isB i = true → ∀ u' : Euc 2, u' ∈ closedBall (c i) (r_wall i) → ∀ n : ClosedD2,
      let pt := swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i)
        (euc2ProdToEuc4 (u', n.1))
      pt ∉ (swBBPush06ParBranchP1Obs sep x ∪ Z_extra) ∧
      (∀ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
        pt ∉ Set.range (G.C z.1).disc.core) ∧
      pt ∉ (S1.T x.1).stage.toThickened.thickening ∧
      pt ∈ U_env)
    (hOutside_C : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      (∀ i : Fin m, isB i = true → R_mid i ≤ ‖u' - c i‖) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    ∃ (C'' : SmoothCap4D (extra05E_sub25_parBdry x)) (ρ_ext'' : Euc 2 → ℝ),
      ContDiff ℝ ∞ ρ_ext'' ∧
      (∀ u, 0 < ρ_ext'' u ∧ ρ_ext'' u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext'' u = 1) ∧
      (∀ j (u : Euc 2), u ∈ closedBall (u_p j) ((1 + ε j) * δ j) → ρ_ext'' u = 1) ∧
      (∀ u : ClosedD2, C''.disc.core u = C.disc.core u) ∧
      -- Exact verbatim puncture-collar preservation (`#416` #2 for `Sub24_08D.hRim_in`!)
      (∀ j (u : Euc 2), u ∈ closedBall (u_p j) ((1 + ε j) * δ j) → ∀ v : Euc 2,
        C''.disc.extMap (euc2ProdToEuc4 (u, v)) = C.disc.extMap (euc2ProdToEuc4 (u, v))) ∧
      -- Punctured-base-only clearances (`#416` #1!)
      swP1LinkB03PuncBase C'' u_p δ ⊆ U_env ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (swP1LinkB03PuncBase C'' u_p δ) ∧
      Disjoint (swP1LinkB03PuncBase C'' u_p δ) Z_extra ∧
      (∀ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
        Disjoint (Set.range (G.C z.1).disc.core) (swP1LinkB03PuncBase C'' u_p δ)) ∧
      Disjoint
        (C''.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖})
        (S1.T x.1).stage.toThickened.thickening ∧
      (∀ l : Qv.Q.S.κ, x.1 ≠ l →
        Disjoint (swP1LinkB03PuncBase C'' u_p δ) (S1.T l).stage.toThickened.thickening) ∧
      Disjoint (swP1LinkB03PuncBase C'' u_p δ) (s2bLocalFillGropeUnion S1) ∧
      Disjoint (swP1LinkB03PuncBase C'' u_p δ) ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∧
      (∀ l : Qv.Q.S.κ, x.1 ≠ l →
        Disjoint (swP1LinkB03PuncBase C'' u_p δ) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
      (∀ m' : Qv.Q.S.κ,
        Disjoint (swP1LinkB03PuncBase C'' u_p δ) (SwarmV5.swarmRound2ExactDualCore Qv m' (sep.M_B1 m'))) ∧
      (∀ m' : Qv.Q.S.κ,
        Disjoint (swP1LinkB03PuncBase C'' u_p δ) ((Qv.Q.cornerChart m').chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      -- Direct `Sub24_08D` wall-patch predicates (`hPatch_fiberImg`, `hBad_conv`, `hOutside_clear`)!
      (∀ i, isB i = true → ∀ u' : Euc 2, u' ∈ closedBall (c i) (r_wall i) → ∀ v : ClosedD2,
        ∃ n : ClosedD2, C''.disc.extMap (euc2ProdToEuc4 (u', v.1)) =
          swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
            (WithLp.toLp 2 ![1 + A_of i 0 0 * (u' 0 - c i 0) + A_of i 0 1 * (u' 1 - c i 1),
                             A_of i 1 0 * (u' 0 - c i 0) + A_of i 1 1 * (u' 1 - c i 1),
                             n.1 0, n.1 1])) ∧
      (∀ i, isB i = true → Convex ℝ
        {u' : Euc 2 | u' ∈ closedBall (c i) (r_wall i) ∧
          1 + A_of i 0 0 * (u' 0 - c i 0) + A_of i 0 1 * (u' 1 - c i 1) = 1 ∧
          (A_of i 1 0 * (u' 0 - c i 0) + A_of i 1 1 * (u' 1 - c i 1)) ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1}) ∧
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
        (∀ i : Fin m, isB i = true → u' ∉ closedBall (c i) (r_wall i)) →
        ∀ v : ClosedD2, C''.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) := by
  classical
  have hCorner_pw := hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
  let Z_emp : Set M := ⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
    Set.range (G.C z.1).disc.core
  let Z_obs : Set M := swBBPush06ParBranchP1Obs sep x ∪ Z_extra ∪ Z_emp
  let S1_own : Set M := (S1.T x.1).stage.toThickened.thickening
  have hZobs_cl : IsClosed Z_obs :=
    ((swBBPush06_actualParBranch_P1Obs_isClosed hFull sep x).union hZ_cl).union
      (swP1LinkB03_isClosed_emptyBranchCores G Sel)
  have hS1own_cl : IsClosed S1_own := (S1.T x.1).stage.toThickened.isCompact_thickening.isClosed
  let wall_tot : Set M := v6StepDKbB Qv ∪ (Z_obs ∪ S1_own ∪ U_envᶜ)
  have hwall_cl : IsClosed wall_tot :=
    (bdyV2_v6StepDKbB_isClosed Qv).union ((hZobs_cl.union hS1own_cl).union hU_open.isClosed_compl)
  have hC_Zobs : Disjoint (swP1LinkB03PuncBase C u_p δ) Z_obs :=
    hC_P1.union_right (Set.disjoint_iUnion_right.mpr fun z => (hC_emp z).symm)
  let eB := Fintype.equivFin {i : Fin m // isB i = true}
  let mB : ℕ := Fintype.card {i : Fin m // isB i = true}
  let idxB : Fin mB → Fin m := fun k => (eB.symm k).1
  have hisB : ∀ k, isB (idxB k) = true := fun k => (eB.symm k).2
  have hreg (k : Fin mB) := swBBPush06_genAffineWall_regular_embedding Qv hLift hCorner_pw
    (l_of (idxB k)) (θ₀ := θ₀_of (idxB k)) (A_of (idxB k)) (c (idxB k))
    (hθ_of _ (hisB k)) (he0_of _ (hisB k)) (he_of _ (hisB k)) (hdet_of _ (hisB k))
  have hcon (k : Fin mB) := swBBPush06_genAffineWall_contactSet_convex_and_radius Qv hLift hCorner_pw
    (l_of (idxB k)) (θ₀ := θ₀_of (idxB k)) (A_of (idxB k)) (c (idxB k))
    (hθ_of _ (hisB k)) (he_of _ (hisB k)) (hdet_of _ (hisB k))
  have hwall_collar : ∀ (k : Fin mB) (u : ClosedD2),
      u.1 ∈ closedBall (c (idxB k)) (R_mid (idxB k)) \ ball (c (idxB k)) (r_wall (idxB k)) →
      C.disc.core u ∉ wall_tot := by
    intro k u hu hmem
    have hu_mid : ‖u.1 - c (idxB k)‖ ≤ R_mid (idxB k) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1
    have hu_out : ‖u.1 - c (idxB k)‖ < R_out (idxB k) := lt_of_le_of_lt hu_mid (hMo _ (hisB k))
    have hu_punc : ∀ j : Fin g, δ j ≤ ‖u.1 - u_p j‖ := fun j => by
      have htri := norm_add_le (c (idxB k) - u.1) (u.1 - u_p j)
      rw [sub_add_sub_cancel, norm_sub_rev (c (idxB k)) u.1] at htri
      have hδe : δ j < (1 + ε j) * δ j := by nlinarith [hδ0 j, hε0 j]
      linarith [hc_avoid_col (idxB k) j (hisB k), hoW _ (hisB k)]
    have hu_open : (u : Euc 2) ∈ OpenD2 := by
      rw [mem_ball_zero_iff]
      have htri := norm_add_le (u.1 - c (idxB k)) (c (idxB k)); rw [sub_add_cancel] at htri
      linarith [hc_in _ (hisB k), hoW _ (hisB k), hRsrc_lt, hRb1]
    let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp0_mem : C.disc.core u ∈ swP1LinkB03PuncBase C u_p δ := ⟨p0, hu_punc, rfl⟩
    rcases hmem with hv6 | ((hZ | hS1) | hU)
    · have hcore_eq' : C.disc.core u =
          swBBPush06GenAffineWall Qv (l_of (idxB k)) (θ_of (idxB k)) (θ₀_of (idxB k))
            (e_of (idxB k)) (A_of (idxB k)) (c (idxB k)) (euc2ProdToEuc4 (u.1, 0)) := by
        have h1 : C.disc.extMap (euc2ProdToEuc4 (u.1, 0)) = C.disc.core u := C.disc.extMap_eq p0
        rw [← h1, ← hcore_eq _ (hisB k) u.1 hu_out]
      rw [hcore_eq'] at hv6
      have hct := ((hcon k).2.2 u.1 ⟨0, mem_closedBall_self zero_le_one⟩
        (hbox_in _ (hisB k) u.1 hu_out)).mp hv6
      have hle := (hcon k).2.1 u.1 hct
      have hge : r_wall (idxB k) ≤ ‖u.1 - c (idxB k)‖ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu.2
      linarith [hseg_strict _ (hisB k)]
    · exact Set.disjoint_left.mp hC_Zobs hp0_mem hZ
    · exact Set.disjoint_left.mp hC_ownS1 ⟨p0, ⟨hu_open, hu_punc⟩, rfl⟩ hS1
    · exact hU (hC_U hp0_mem)
  obtain ⟨C', sgn_n, scale, ρ_ext, hsgn, hsc_bd, hρ_cd, hρ_bd, hρ_bdy,
    hcore', halign', hcol', hout', hext'⟩ :=
    swBBPush06_iter_pure2DCore_reframe_smoothRho Qv.Q.S.isClosed_obstacleW C hRb1 hwall_cl mB
      (fun k => c (idxB k)) (fun k => r_wall (idxB k)) (fun k => R_mid (idxB k))
      (fun k => R_out (idxB k))
      (fun k => hr0 _ (hisB k)) (fun k => hrM _ (hisB k)) (fun k => hMo _ (hisB k))
      (fun k => lt_of_le_of_lt (by linarith [hoW _ (hisB k)]) ((hc_in _ (hisB k)).trans hRsrc_lt))
      (fun k₁ k₂ hne => lt_of_le_of_lt (add_le_add (hoW _ (hisB k₁)) (hoW _ (hisB k₂)))
        (hc_disj (fun h => hne (eB.symm.injective (Subtype.ext h))) (hisB k₁) (hisB k₂)))
      (fun k => swBBPush06GenAffineBox (A_of (idxB k)) (c (idxB k)))
      (fun k => swBBPush06GenAffineWall Qv (l_of (idxB k)) (θ_of (idxB k)) (θ₀_of (idxB k))
        (e_of (idxB k)) (A_of (idxB k)) (c (idxB k)))
      (fun k => (hreg k).1) (fun k => (hreg k).2.1) (fun k => (hreg k).2.2.1) (fun k => (hreg k).2.2.2)
      (fun k => hbox_in _ (hisB k)) (fun k => hcore_eq _ (hisB k)) hwall_collar
  obtain ⟨C'', ρ_ext'', η_buf, _, hη_wall, hρ''_cd, hρ''_bd, hρ''_bdy, hρ''_col, hcore'',
    hCol_eq, hOut_buf_eq, hWall_eq, _, hBuf_in_C⟩ :=
    swP1LinkB03_restore_puncture_collars C C' hρ_cd hρ_bd hRsrc_lt hRb1 hρ_bdy
      u_p δ ε hδ0 hε0 hu_col_in hu_col_disj (fun k => c (idxB k)) (fun k => R_out (idxB k))
      (fun k j => by linarith [hoW _ (hisB k), hc_avoid_col _ j (hisB k)])
      hcore' hext'
  let n_map : Fin mB → Euc 2 → ClosedD2 → ClosedD2 := fun k u' v =>
    (swRootWire_signed_scaled_normal_parameter v (sgn_n k) (scale k u')
      (hsgn k) (hsc_bd k u').1.le (hsc_bd k u').2).choose
  have hn_spec : ∀ k u' v,
      (n_map k u' v).1 0 = sgn_n k * (scale k u' * v.1 0) ∧
      (n_map k u' v).1 1 = scale k u' * v.1 1 := fun k u' v =>
    (swRootWire_signed_scaled_normal_parameter v (sgn_n k) (scale k u')
      (hsgn k) (hsc_bd k u').1.le (hsc_bd k u').2).choose_spec
  have hAlign_C'' : ∀ (k : Fin mB) (u : ClosedD2), u.1 ∈ closedBall (c (idxB k)) (r_wall (idxB k)) →
      ∀ v : ClosedD2, C''.disc.framing (u, v) =
        swBBPush06GenAffineWall Qv (l_of (idxB k)) (θ_of (idxB k)) (θ₀_of (idxB k))
          (e_of (idxB k)) (A_of (idxB k)) (c (idxB k)) (euc2ProdToEuc4 (u.1, (n_map k u.1 v).1)) := by
    intro k u hu v
    have hu_out : u.1 ∈ closedBall (c (idxB k)) (R_out (idxB k)) :=
      Metric.closedBall_subset_closedBall ((hrM _ (hisB k)).trans (hMo _ (hisB k))).le hu
    rw [← C''.disc.extMap_eq (u, v), show handleToEuc4 (u, v) = euc2ProdToEuc4 (u.1, v.1) from rfl,
      hWall_eq k u.1 hu_out v.1, show euc2ProdToEuc4 (u.1, v.1) = handleToEuc4 (u, v) from rfl,
      C'.disc.extMap_eq, halign' k u hu v]
    congr 1; ext idx; fin_cases idx
    · rfl
    · rfl
    · simp [euc2ProdToEuc4, (hn_spec k u.1 v).1]
    · simp [euc2ProdToEuc4, (hn_spec k u.1 v).2]
  have hPunc_clear : ∀ p : StandardHandle, p ∈ swP1LinkB03PuncDom u_p δ →
      C''.disc.framing p ∉ Z_obs ∧ C''.disc.framing p ∈ U_env ∧
      ((p.1 : Euc 2) ∈ OpenD2 → C''.disc.framing p ∉ S1_own) := by
    rintro ⟨u, v⟩ hp
    by_cases hbuf : ∃ j : Fin g, ‖u.1 - u_p j‖ < (1 + ε j) * δ j + η_buf
    · obtain ⟨v', hv'⟩ := hBuf_in_C u v hbuf
      rw [hv']
      exact ⟨Set.disjoint_left.mp hC_Zobs ⟨(u, v'), hp, rfl⟩,
        hC_U ⟨(u, v'), hp, rfl⟩,
        fun hu => Set.disjoint_left.mp hC_ownS1 ⟨(u, v'), ⟨hu, hp⟩, rfl⟩⟩
    · push Not at hbuf
      have hEqC' : C''.disc.framing (u, v) = C'.disc.framing (u, v) := by
        rw [← C''.disc.extMap_eq, ← C'.disc.extMap_eq]
        exact hOut_buf_eq _ fun j => by rw [swP1LinkB03_fst_handle]; exact hbuf j
      rw [hEqC']
      by_cases hmid : ∃ k : Fin mB, ‖u.1 - c (idxB k)‖ ≤ R_mid (idxB k)
      · rcases hmid with ⟨k, hk⟩
        by_cases hin : u.1 ∈ closedBall (c (idxB k)) (r_wall (idxB k))
        · rw [← hEqC', hAlign_C'' k u hin v]
          obtain ⟨h1, h2, h3, h4⟩ := hDock_clear (idxB k) (hisB k) u.1 hin (n_map k u.1 v)
          refine ⟨?_, h4, fun _ => h3⟩
          rintro (hPZ | hE)
          · exact h1 hPZ
          · rcases Set.mem_iUnion.mp hE with ⟨z, hz⟩; exact h2 z hz
        · have hcol_mem : u.1 ∈ closedBall (c (idxB k)) (R_mid (idxB k)) \ ball (c (idxB k)) (r_wall (idxB k)) :=
            ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hk,
             fun hb => hin (Metric.ball_subset_closedBall hb)⟩
          have hnw := hcol' k u hcol_mem v
          exact ⟨fun hZ => hnw (Or.inr (Or.inl (Or.inl hZ))),
            by_contra fun hU => hnw (Or.inr (Or.inr hU)),
            fun _ hS1 => hnw (Or.inr (Or.inl (Or.inr hS1)))⟩
      · push Not at hmid
        obtain ⟨v', hv'⟩ := hout' u (fun k => (hmid k).le) v
        rw [hv']
        exact ⟨Set.disjoint_left.mp hC_Zobs ⟨(u, v'), hp, rfl⟩,
          hC_U ⟨(u, v'), hp, rfl⟩,
          fun hu => Set.disjoint_left.mp hC_ownS1 ⟨(u, v'), ⟨hu, hp⟩, rfl⟩⟩
  have hSubU : swP1LinkB03PuncBase C'' u_p δ ⊆ U_env := by
    rintro _ ⟨p, hp, rfl⟩; exact (hPunc_clear p hp).2.1
  have hDisjZobs : Disjoint (swP1LinkB03PuncBase C'' u_p δ) Z_obs := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩; exact (hPunc_clear p hp).1
  have hP1 : Disjoint (swP1LinkB03PuncBase C'' u_p δ) (swBBPush06ParBranchP1Obs sep x) :=
    hDisjZobs.mono_right (subset_union_left.trans subset_union_left)
  refine ⟨C'', ρ_ext'', hρ''_cd, hρ''_bd, hρ''_bdy, hρ''_col, hcore'', hCol_eq,
    hSubU, hU_diam.mono hSubU,
    hDisjZobs.mono_right (subset_union_right.trans subset_union_left),
    fun z => ((hDisjZobs.mono_right subset_union_right).mono_right (Set.subset_iUnion _ z)).symm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hu, hp⟩, rfl⟩; exact (hPunc_clear p hp).2.2 hu
  · intro l hxl
    exact hP1.mono_right ((Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ x.1} =>
      (S1.T q.1).stage.toThickened.thickening) ⟨l, hxl.symm⟩).trans
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans subset_union_left)))))
  · exact hP1.mono_right (subset_union_right.trans (subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left))))
  · exact hP1.mono_right (subset_union_right.trans (subset_union_left.trans
      (subset_union_left.trans subset_union_left)))
  · intro l hxl
    exact hP1.mono_right ((Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ x.1} =>
      Set.range (Qv.Q.S.outerCollar q.1).collarMap) ⟨l, hxl.symm⟩).trans
      (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  · intro m'
    exact hP1.mono_right ((Set.subset_iUnion (fun q : Qv.Q.S.κ =>
      SwarmV5.swarmRound2ExactDualCore Qv q (sep.M_B1 q)) m').trans
      (subset_union_right.trans subset_union_left))
  · intro m'
    exact hP1.mono_right ((Set.subset_iUnion (fun q : Qv.Q.S.κ =>
      (Qv.Q.cornerChart q).chart.scaledEmbed '' v0ModelArchedCrescent) m').trans subset_union_right)
  · intro i hiB u' hu' v
    let k := eB ⟨i, hiB⟩
    have hik : idxB k = i := by simp [idxB, k]
    have hu'_lt1 : ‖u'‖ < 1 := by
      have h1 : ‖u' - c i‖ ≤ r_wall i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu'
      have htri := norm_add_le (u' - c i) (c i); rw [sub_add_cancel] at htri
      linarith [hrM i hiB, hMo i hiB, hoW i hiB, hc_in i hiB]
    let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'_lt1.le⟩
    refine ⟨n_map k u' v, ?_⟩
    have hfr := hAlign_C'' k uD (by simpa [hik] using hu') v
    rw [← C''.disc.extMap_eq (uD, v)] at hfr
    change C''.disc.extMap (handleToEuc4 (uD, v)) = _
    rw [hfr]; simp only [hik, swBBPush06GenAffineWall, euc2ProdToEuc4]; rfl
  · intro i hiB
    let k := eB ⟨i, hiB⟩
    have hik : idxB k = i := by simp [idxB, k]
    have hSet : {u' : Euc 2 | u' ∈ closedBall (c i) (r_wall i) ∧
        1 + A_of i 0 0 * (u' 0 - c i 0) + A_of i 0 1 * (u' 1 - c i 1) = 1 ∧
        (A_of i 1 0 * (u' 0 - c i 0) + A_of i 1 1 * (u' 1 - c i 1)) ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1} =
        closedBall (c i) (r_wall i) ∩ swBBPush06GenContactSet (A_of i) (c i) (θ_of i) := by
      ext u'; simp [swBBPush06GenContactSet, add_assoc]
    rw [hSet]
    exact (convex_closedBall (c i) (r_wall i)).inter (by simpa [hik] using (hcon k).1)
  · intro u' hu'1 hu'p hu'out v
    let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'1.le⟩
    by_cases hbuf : ∃ j : Fin g, ‖u' - u_p j‖ < (1 + ε j) * δ j + η_buf
    · obtain ⟨v', hv'⟩ := hBuf_in_C uD v hbuf
      rw [← C''.disc.extMap_eq (uD, v), ← C.disc.extMap_eq (uD, v')] at hv'
      change C''.disc.extMap (handleToEuc4 (uD, v)) ∉ v6StepDKbB Qv
      rw [hv']
      refine hOutside_C u' hu'1 hu'p (fun i hiB => ?_) v'
      rcases hbuf with ⟨j, hj⟩
      have htri := norm_add_le (c i - u') (u' - u_p j)
      rw [sub_add_sub_cancel, norm_sub_rev (c i) u'] at htri
      have hgap := hη_wall (eB ⟨i, hiB⟩) j
      simp only [idxB, Equiv.symm_apply_apply] at hgap
      linarith [hMo i hiB]
    · push Not at hbuf
      have hEqC' : C''.disc.extMap (euc2ProdToEuc4 (u', v.1)) =
          C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) :=
        hOut_buf_eq _ fun j => by rw [swP1LinkB03_fst]; exact hbuf j
      rw [hEqC']
      by_cases hmid : ∃ k : Fin mB, ‖u' - c (idxB k)‖ ≤ R_mid (idxB k)
      · rcases hmid with ⟨k, hk⟩
        have hcol_mem : uD.1 ∈ closedBall (c (idxB k)) (R_mid (idxB k)) \ ball (c (idxB k)) (r_wall (idxB k)) :=
          ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hk,
           fun hb => hu'out (idxB k) (hisB k) (Metric.ball_subset_closedBall hb)⟩
        have hnw := hcol' k uD hcol_mem v
        rw [← C'.disc.extMap_eq (uD, v)] at hnw
        exact fun hv6 => hnw (Or.inl hv6)
      · push Not at hmid
        have hge : ∀ k : Fin mB, R_mid (idxB k) ≤ ‖u' - c (idxB k)‖ := fun k => (hmid k).le
        obtain ⟨v', hv'⟩ := hout' uD hge v
        rw [← C'.disc.extMap_eq (uD, v), ← C.disc.extMap_eq (uD, v')] at hv'
        change C'.disc.extMap (handleToEuc4 (uD, v)) ∉ v6StepDKbB Qv
        rw [hv']
        exact hOutside_C u' hu'1 hu'p (fun i hiB => by simpa [idxB] using hge (eB ⟨i, hiB⟩)) v'

/-- **Simultaneous All-Positive-Branches (`∀ x : Ipos`) Punctured-Exterior Mixed A+B Upgrade**:
Runs `swP1LinkB03_puncturedBase_singleBranch_mixedAB` simultaneously across all `x : {x // Sel.P x ≠ ∅}`
in pairwise-disjoint open rooms `U_env x`, certifying pairwise-disjoint punctured bases
`swP1LinkB03PuncBase (C'' x) (u_p x) (δ x)`, zero-puncture core avoidance, verbatim puncture-collar
preservation (`#416` #2), and all `Sub24_08D` wall-patch predicates! -/
theorem swP1LinkB03_allPosBranches_puncturedBase_mixedAB
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {B : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C0 : ∀ x, SmoothCap4D (B x)} {Zopen : Set M}
    {Zcore : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set M}
    (G : Extra05EGenericCapFamily B C0 P.orient Zopen Zcore)
    (Sel : Extra05EPunctureSelection G)
    (U_env : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hU_open : ∀ x, IsOpen (U_env x))
    (hU_pw : Pairwise (Disjoint on U_env))
    (hU_diam : ∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (U_env x))
    (Z_extra : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hZ_cl : ∀ x, IsClosed (Z_extra x))
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    (g m : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ)
    (isB : ∀ x, Fin (m x) → Bool)
    (R_src R_bdy : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℝ)
    (hRsrc_lt : ∀ x, R_src x < R_bdy x) (hRb1 : ∀ x, R_bdy x < 1)
    (u_p : ∀ x, Fin (g x) → Euc 2) (δ ε : ∀ x, Fin (g x) → ℝ)
    (hδ0 : ∀ x j, 0 < δ x j) (hε0 : ∀ x j, 0 < ε x j)
    (hu_col_in : ∀ x j, ‖u_p x j‖ + (1 + ε x j) * δ x j < R_src x)
    (hu_col_disj : ∀ x, Pairwise fun j₁ j₂ : Fin (g x) =>
      (1 + ε x j₁) * δ x j₁ + (1 + ε x j₂) * δ x j₂ < ‖u_p x j₁ - u_p x j₂‖)
    (hC_P1 : ∀ x, Disjoint (swP1LinkB03PuncBase (C x) (u_p x) (δ x))
      (swBBPush06ParBranchP1Obs sep x.1 ∪ Z_extra x))
    (hC_emp : ∀ x (z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅}),
      Disjoint (Set.range (G.C z.1).disc.core) (swP1LinkB03PuncBase (C x) (u_p x) (δ x)))
    (hC_U : ∀ x, swP1LinkB03PuncBase (C x) (u_p x) (δ x) ⊆ U_env x)
    (hC_ownS1 : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u_p x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (c : ∀ x, Fin (m x) → Euc 2) (r_wall R_mid R_out R_wall : ∀ x, Fin (m x) → ℝ)
    (hr0 : ∀ x i, isB x i = true → 0 < r_wall x i)
    (hrM : ∀ x i, isB x i = true → r_wall x i < R_mid x i)
    (hMo : ∀ x i, isB x i = true → R_mid x i < R_out x i)
    (hoW : ∀ x i, isB x i = true → R_out x i ≤ R_wall x i)
    (hc_in : ∀ x i, isB x i = true → ‖c x i‖ + R_wall x i < R_src x)
    (hc_disj : ∀ x, Pairwise fun i₁ i₂ : Fin (m x) =>
      isB x i₁ = true → isB x i₂ = true → R_wall x i₁ + R_wall x i₂ < ‖c x i₁ - c x i₂‖)
    (hc_avoid_col : ∀ x (i : Fin (m x)) (j : Fin (g x)), isB x i = true →
      R_wall x i + (1 + ε x j) * δ x j < ‖c x i - u_p x j‖)
    (l_of : ∀ x, Fin (m x) → Qv.Q.S.κ) (θ_of θ₀_of e_of : ∀ x, Fin (m x) → ℝ)
    (A_of : ∀ x, Fin (m x) → Fin 2 → Fin 2 → ℝ)
    (hθ_of : ∀ x i, isB x i = true → |θ_of x i| ≤ 3 / 4)
    (he0_of : ∀ x i, isB x i = true → e_of x i ≠ 0)
    (he_of : ∀ x i, isB x i = true → |e_of x i| ≤ 1 / 4)
    (hdet_of : ∀ x i, isB x i = true → swBBPush03Det2 (A_of x i) ≠ 0)
    (hbox_in : ∀ x i, isB x i = true → ∀ u' : Euc 2, ‖u' - c x i‖ < R_out x i →
      euc2ProdToEuc4 (u', 0) ∈ swBBPush06GenAffineBox (A_of x i) (c x i))
    (hseg_strict : ∀ x i, isB x i = true →
      Real.sqrt ((1 - Real.sin (θ_of x i) ^ 2) * (A_of x i 0 0 ^ 2 + A_of x i 0 1 ^ 2)) /
        |swBBPush03Det2 (A_of x i)| < r_wall x i)
    (hcore_eq : ∀ x i, isB x i = true → ∀ u' : Euc 2, ‖u' - c x i‖ < R_out x i →
      swBBPush06GenAffineWall Qv (l_of x i) (θ_of x i) (θ₀_of x i) (e_of x i) (A_of x i) (c x i)
        (euc2ProdToEuc4 (u', 0)) = (C x).disc.extMap (euc2ProdToEuc4 (u', 0)))
    (hDock_clear : ∀ x i, isB x i = true → ∀ u' : Euc 2, u' ∈ closedBall (c x i) (r_wall x i) →
      ∀ n : ClosedD2,
        let pt := swBBPush06GenAffineWall Qv (l_of x i) (θ_of x i) (θ₀_of x i) (e_of x i)
          (A_of x i) (c x i) (euc2ProdToEuc4 (u', n.1))
        pt ∉ (swBBPush06ParBranchP1Obs sep x.1 ∪ Z_extra x) ∧
        (∀ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
          pt ∉ Set.range (G.C z.1).disc.core) ∧
        pt ∉ (S1.T x.1.1).stage.toThickened.thickening ∧
        pt ∈ U_env x)
    (hOutside_C : ∀ x (u' : Euc 2), ‖u'‖ < 1 →
      (∀ j : Fin (g x), δ x j ≤ ‖u' - u_p x j‖) →
      (∀ i : Fin (m x), isB x i = true → R_mid x i ≤ ‖u' - c x i‖) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    ∃ (C'' : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
        SmoothCap4D (extra05E_sub25_parBdry x.1))
      (ρ_ext'' : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Euc 2 → ℝ),
      Pairwise (Disjoint on fun x => swP1LinkB03PuncBase (C'' x) (u_p x) (δ x)) ∧
      (∀ (z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅})
        (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
        Disjoint (Set.range (G.C z.1).disc.core) (swP1LinkB03PuncBase (C'' x) (u_p x) (δ x))) ∧
      (∀ x, ContDiff ℝ ∞ (ρ_ext'' x) ∧
        (∀ u, 0 < ρ_ext'' x u ∧ ρ_ext'' x u ≤ 1) ∧
        (∀ u, R_bdy x ≤ ‖u‖ → ρ_ext'' x u = 1) ∧
        (∀ j (u : Euc 2), u ∈ closedBall (u_p x j) ((1 + ε x j) * δ x j) → ρ_ext'' x u = 1) ∧
        (∀ u : ClosedD2, (C'' x).disc.core u = (C x).disc.core u) ∧
        (∀ j (u : Euc 2), u ∈ closedBall (u_p x j) ((1 + ε x j) * δ x j) → ∀ v : Euc 2,
          (C'' x).disc.extMap (euc2ProdToEuc4 (u, v)) = (C x).disc.extMap (euc2ProdToEuc4 (u, v))) ∧
        swP1LinkB03PuncBase (C'' x) (u_p x) (δ x) ⊆ U_env x ∧
        HasControlDiameter r (extra05E_r1BodyRadius η_fill) (swP1LinkB03PuncBase (C'' x) (u_p x) (δ x)) ∧
        Disjoint (swP1LinkB03PuncBase (C'' x) (u_p x) (δ x)) (Z_extra x) ∧
        Disjoint
          ((C'' x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u_p x j‖})
          (S1.T x.1.1).stage.toThickened.thickening ∧
        (∀ l : Qv.Q.S.κ, x.1.1 ≠ l →
          Disjoint (swP1LinkB03PuncBase (C'' x) (u_p x) (δ x)) (S1.T l).stage.toThickened.thickening) ∧
        Disjoint (swP1LinkB03PuncBase (C'' x) (u_p x) (δ x)) (s2bLocalFillGropeUnion S1) ∧
        Disjoint (swP1LinkB03PuncBase (C'' x) (u_p x) (δ x)) ((Qv.Q.S.outerCollar x.1.1).collarMap '' outerCollarClosedHalf) ∧
        (∀ l : Qv.Q.S.κ, x.1.1 ≠ l →
          Disjoint (swP1LinkB03PuncBase (C'' x) (u_p x) (δ x)) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
        (∀ m' : Qv.Q.S.κ,
          Disjoint (swP1LinkB03PuncBase (C'' x) (u_p x) (δ x)) (SwarmV5.swarmRound2ExactDualCore Qv m' (sep.M_B1 m'))) ∧
        (∀ m' : Qv.Q.S.κ,
          Disjoint (swP1LinkB03PuncBase (C'' x) (u_p x) (δ x)) ((Qv.Q.cornerChart m').chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
        (∀ i, isB x i = true → ∀ u' : Euc 2, u' ∈ closedBall (c x i) (r_wall x i) → ∀ v : ClosedD2,
          ∃ n : ClosedD2, (C'' x).disc.extMap (euc2ProdToEuc4 (u', v.1)) =
            swCaseAAltRealWallChart Qv (l_of x i) (θ_of x i) (θ₀_of x i) (e_of x i)
              (WithLp.toLp 2 ![1 + A_of x i 0 0 * (u' 0 - c x i 0) + A_of x i 0 1 * (u' 1 - c x i 1),
                               A_of x i 1 0 * (u' 0 - c x i 0) + A_of x i 1 1 * (u' 1 - c x i 1),
                               n.1 0, n.1 1])) ∧
        (∀ i, isB x i = true → Convex ℝ
          {u' : Euc 2 | u' ∈ closedBall (c x i) (r_wall x i) ∧
            1 + A_of x i 0 0 * (u' 0 - c x i 0) + A_of x i 0 1 * (u' 1 - c x i 1) = 1 ∧
            (A_of x i 1 0 * (u' 0 - c x i 0) + A_of x i 1 1 * (u' 1 - c x i 1)) ^ 2 + Real.sin (θ_of x i) ^ 2 ≤ 1}) ∧
        (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin (g x), δ x j ≤ ‖u' - u_p x j‖) →
          (∀ i : Fin (m x), isB x i = true → u' ∉ closedBall (c x i) (r_wall x i)) →
          ∀ v : ClosedD2, (C'' x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)) := by
  classical
  have hEach (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) :=
    swP1LinkB03_puncturedBase_singleBranch_mixedAB hFull sep G Sel x.1 (C x)
      (hZ_cl x) (hU_open x) (hU_diam x) (isB x) (hRsrc_lt x) (hRb1 x)
      (u_p x) (δ x) (ε x) (hδ0 x) (hε0 x) (hu_col_in x) (hu_col_disj x)
      (hC_P1 x) (hC_emp x) (hC_U x) (hC_ownS1 x)
      (c x) (r_wall x) (R_mid x) (R_out x) (R_wall x)
      (hr0 x) (hrM x) (hMo x) (hoW x) (hc_in x) (hc_disj x) (hc_avoid_col x)
      (l_of x) (θ_of x) (θ₀_of x) (e_of x) (A_of x)
      (hθ_of x) (he0_of x) (he_of x) (hdet_of x) (hbox_in x) (hseg_strict x)
      (hcore_eq x) (hDock_clear x) (hOutside_C x)
  choose C'' ρ_ext'' hSpec using hEach
  refine ⟨C'', ρ_ext'',
    fun x₁ x₂ hne => (hU_pw hne).mono (hSpec x₁).2.2.2.2.2.2.1 (hSpec x₂).2.2.2.2.2.2.1,
    fun z x => (hSpec x).2.2.2.2.2.2.2.2.2.1 z,
    fun x => ?_⟩
  rcases hSpec x with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

end PuncturedBaseMixedAB

/-! ## Section 3: Direct `#432` Zero-Wall Unified A+B Bridge into `Sub24_08D` & Canonical Fixed-Instance Closure -/

section Sub24_08DAndCanonicalBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **Direct Unified Zero-Wall A+B Positive-Branch Closure → `CdxSolUltraHalfBranch (sep := sep) x`**:
For the `#432` unified A+B route (zero `v6StepDKbB Qv` hits on the punctured exterior!), runs
`SwP1LinkB_02`'s `P_keep`-preserving native exterior gate (automatically preserving `hC_inj`,
`hC_punc_lower`, punctured-base containment `swP1LinkB03PuncBase C' u δ ⊆ swP1LinkB03PuncBase C u δ`,
and **verbatim `hRim_in` against ORIGINAL `C`**!) and pipes directly into
`Sub24_08D.sub24_08D_positiveBranch_halfBranch_of_tubeArms` (`m = 0`) → `CdxSolUltraHalfBranch`! -/
theorem swP1LinkB03_positiveBranch_halfBranch_of_zeroWallPuncturedBase_and_arms
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (C : SmoothCap4D (extra05E_sub25_parBdry x)) {g : ℕ} (hg : 1 ≤ g)
    {R_src r_c : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1) (hr_c1 : r_c < 1)
    (u : Fin g → Euc 2) (δ ε : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hε0 : ∀ j, 0 < ε j) (hε_le : ∀ j, ε j ≤ 1 / 2)
    (hu_col_in : ∀ j, ‖u j‖ + (1 + ε j) * δ j < R_src)
    (hu_col_disj : Pairwise fun j₁ j₂ => (1 + ε j₁) * δ j₁ + (1 + ε j₂) * δ j₂ < ‖u j₁ - u j₂‖)
    (hC_inj : Set.InjOn C.disc.extMap (handleToEuc4 '' swP1LinkB03PuncDom u δ))
    (hC_punc_lower : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})
      (S1.T x.1).stage.toThickened.thickening)
    -- Only 2D-core + puncture-collar + native outer-collar `v6StepDKbB Qv` clearance (`SwP1LinkB_02`!)
    (hC_core_v6 : ∀ w : ClosedD2, (∀ j : Fin g, δ j ≤ ‖w.1 - u j‖) → ‖w.1‖ ≤ r_c →
      C.disc.core w ∉ v6StepDKbB Qv)
    (hC_keep_v6 : ∀ p : StandardHandle, (∃ j : Fin g, p.1.1 ∈ closedBall (u j) ((1 + ε j) * δ j)) →
      (∀ j : Fin g, δ j ≤ ‖p.1.1 - u j‖) → ‖p.1.1‖ ≤ r_c → C.disc.framing p ∉ v6StepDKbB Qv)
    (hC_collar_v6 : ∀ p : StandardHandle, r_c ≤ ‖p.1.1‖ → ‖p.1.1‖ < 1 →
      C.disc.framing p ∉ v6StepDKbB Qv)
    -- `g` full Link-B arms + donor tori + top caps (`hRim_in` checked directly against ORIGINAL `C`!)
    (A : Fin g → Cdx25B2RegularAnnulus M)
    (T_map : Fin g → Euc4 → M) (U_T : Fin g → Set Euc4)
    (hUT_open : ∀ j, IsOpen (U_T j))
    (hT_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T_map j) (U_T j))
    (hT_bij : ∀ j, ∀ z ∈ U_T j, Function.Bijective (fderiv ℝ (chartAt Euc4 (T_map j z) ∘ T_map j) z))
    (hT_dom : ∀ j, modelPuncturedTorus4D ⊆ U_T j)
    (hT_inj : ∀ j, Set.InjOn (T_map j) modelPuncturedTorus4D)
    (hRim_in : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (handleToEuc4 q.1) = C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T_map j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))))
    (V_in V_out : Fin g → Set M)
    (hVin_open : ∀ j, IsOpen (V_in j))
    (hVin_rim : ∀ (j : Fin g) (q : attachingRegion),
      C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) ∈ V_in j)
    (hVout_open : ∀ j, IsOpen (V_out j))
    (hVout_rim : ∀ (j : Fin g) (q : attachingRegion),
      T_map j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ V_out j)
    (hDisj_A_T : ∀ j, Disjoint ((A j).F '' cdx25B_openAnnulus ∪ V_in j) (T_map j '' modelPuncturedTorus4D))
    (hDisj_tube_base : ∀ j,
      Disjoint ((A j).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_out j ∪
        T_map j '' modelPuncturedTorus4D)
        (swP1LinkB03PuncBase C u δ))
    (hArm_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint ((A j₁).F '' cdx25B_annulus ∪ V_in j₁ ∪ V_out j₁ ∪ T_map j₁ '' modelPuncturedTorus4D)
        ((A j₂).F '' cdx25B_annulus ∪ V_in j₂ ∪ V_out j₂ ∪ T_map j₂ '' modelPuncturedTorus4D))
    (hArm_K : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hArm_wall : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)
      (v6StepDKbB Qv))
    (hArm_ownS1 : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)
      (S1.T x.1).stage.toThickened.thickening)
    (bA bB : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = T_map j (torusBasisAMap p))
    (hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = T_map j (torusBasisBMap p))
    (CA : ∀ j, SmoothCap4D (bA j)) (CB : ∀ j, SmoothCap4D (bB j))
    (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (swP1LinkB03PuncBase C u δ ∪
        ⋃ l : Fin g, ((A l).F '' cdx25B_annulus ∪ V_in l ∪ V_out l ∪ T_map l '' modelPuncturedTorus4D)))
    (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (swP1LinkB03PuncBase C u δ ∪
        ⋃ l : Fin g, ((A l).F '' cdx25B_annulus ∪ V_in l ∪ V_out l ∪ T_map l '' modelPuncturedTorus4D)))
    (hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite)
    (hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite)
    (hCA_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CA j))
    (hCB_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CB j))
    (hBody_small : HasControlDiameter r (extra05E_r1BodyRadius η_fill)
      (swP1LinkB03PuncBase C u δ ∪
       ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)))
    (hBody_forS1 : ∀ l : Qv.Q.S.κ, x.1 ≠ l →
      Disjoint (swP1LinkB03PuncBase C u δ ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D))
        (S1.T l).stage.toThickened.thickening)
    (hBody_locFill : Disjoint
      (swP1LinkB03PuncBase C u δ ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D))
      (s2bLocalFillGropeUnion S1))
    (hBody_ownCol : Disjoint
      (swP1LinkB03PuncBase C u δ ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D))
      ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf))
    (hBody_forCol : ∀ l : Qv.Q.S.κ, x.1 ≠ l →
      Disjoint (swP1LinkB03PuncBase C u δ ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D))
        (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hBody_exact : ∀ m' : Qv.Q.S.κ,
      Disjoint (swP1LinkB03PuncBase C u δ ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D))
        (SwarmV5.swarmRound2ExactDualCore Qv m' (sep.M_B1 m')))
    (hBody_cres : ∀ m' : Qv.Q.S.κ,
      Disjoint (swP1LinkB03PuncBase C u δ ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D))
        ((Qv.Q.cornerChart m').chart.scaledEmbed '' v0ModelArchedCrescent))
    (hOpen_S1 : ∀ l : Qv.Q.S.κ,
      Disjoint ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
        (S1.T l).stage.toThickened.thickening)
    (hOpen_locFill : Disjoint
      ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
      (s2bLocalFillGropeUnion S1))
    (hOpen_ownCol : Disjoint
      ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
      ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf))
    (hOpen_forCol : ∀ l : Qv.Q.S.κ, x.1 ≠ l →
      Disjoint ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
        (Set.range (Qv.Q.S.outerCollar l).collarMap)) :
    ∃ B : CdxSolUltraHalfBranch (sep := sep) x,
      CdxAstraV3BStagePaths B.1.stage (v6StepDKbB Qv) ∧
      B.1.bodyCarrier ⊆
        (swP1LinkB03PuncBase C u δ ∪
         ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)) ∧
      B.1.openCapsCarrier =
        ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
         (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) := by
  let E : Set (Euc 2) := ⋂ j : Fin g, {w : Euc 2 | δ j ≤ ‖w - u j‖}
  have hE_cl : IsClosed E := isClosed_iInter fun j =>
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  let P_keep : Set (Euc 2) := ⋃ j : Fin g, closedBall (u j) ((1 + ε j) * δ j)
  have hPkeep_cl : IsClosed P_keep := isClosed_iUnion_of_finite fun j => isClosed_closedBall
  obtain ⟨C', σ, _, hσ_bd, hσ_keep, hC'_ext, _, _, _, hC'_v6⟩ :=
    swP1LinkB02_selective_exterior_same_native_collar_gen C (bdyV2_v6StepDKbB_isClosed Qv)
      hE_cl hPkeep_cl hr_c1
      (fun w hw => hC_core_v6 w (fun j => Set.mem_iInter.mp hw j))
      (fun p hpE hE' hrc => hC_keep_v6 p (Set.mem_iUnion.mp hpE) (fun j => Set.mem_iInter.mp hE' j) hrc)
      hC_collar_v6
  have hMap_punc : ∀ p : StandardHandle, p ∈ swP1LinkB03PuncDom u δ →
      ∃ q : StandardHandle, q.1 = p.1 ∧ q ∈ swP1LinkB03PuncDom u δ ∧
        swP1LinkB02Scale4 σ (handleToEuc4 p) = handleToEuc4 q := fun p hp => by
    let q : StandardHandle := (p.1, ⟨σ p.1.1 • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hσ_bd p.1.1).1.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, (hσ_bd p.1.1).2]⟩)
    exact ⟨q, rfl, hp, by simp [swP1LinkB02Scale4, handleToEuc4, swP1LinkB03_fst, swP1LinkB03_snd, q]⟩
  have hPunc_sub : swP1LinkB03PuncBase C' u δ ⊆ swP1LinkB03PuncBase C u δ := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, _, hq, hSq⟩ := hMap_punc p hp
    refine ⟨q, hq, ?_⟩
    rw [← C'.disc.extMap_eq, hC'_ext, hSq, C.disc.extMap_eq]
  have hUnion_sub : swP1LinkB03PuncBase C' u δ ∪
      ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D) ⊆
      swP1LinkB03PuncBase C u δ ∪
      ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D) :=
    union_subset_union_left _ hPunc_sub
  have hRim_C'_eq : ∀ (j : Fin g) (q : attachingRegion),
      C'.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) =
      C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) := fun j q => by
    rw [hC'_ext]
    have hw_mem : u j + δ j • q.1.1.1 ∈ P_keep := by
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      nlinarith [hδ0 j, hε0 j]
    dsimp only [swP1LinkB02Scale4]
    rw [swP1LinkB03_fst, swP1LinkB03_snd, hσ_keep _ (Or.inl hw_mem), one_smul]
  have hC'_inj : Set.InjOn C'.disc.extMap (handleToEuc4 '' swP1LinkB03PuncDom u δ) := by
    rintro z₁ ⟨p₁, hp₁, rfl⟩ z₂ ⟨p₂, hp₂, rfl⟩ hEq
    obtain ⟨q₁, _, hq₁, hSq₁⟩ := hMap_punc p₁ hp₁
    obtain ⟨q₂, _, hq₂, hSq₂⟩ := hMap_punc p₂ hp₂
    rw [hC'_ext, hC'_ext] at hEq
    exact swP1LinkB03Scale4_inj (fun w => (hσ_bd w).1)
      (hC_inj ⟨q₁, hq₁, hSq₁.symm⟩ ⟨q₂, hq₂, hSq₂.symm⟩ hEq)
  have hC'_lower : Disjoint
      (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})
      (S1.T x.1).stage.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hu', hp⟩, rfl⟩ hS1
    obtain ⟨q, hq1, hqp, hSq⟩ := hMap_punc p hp
    rw [← C'.disc.extMap_eq, hC'_ext, hSq, C.disc.extMap_eq] at hS1
    exact Set.disjoint_left.mp hC_punc_lower ⟨q, ⟨hq1.symm ▸ hu', hqp⟩, rfl⟩ hS1
  have hExt_eq_base : C'.disc.extMap '' (handleToEuc4 '' swP1LinkB03PuncDom u δ) =
      swP1LinkB03PuncBase C' u δ := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C'.disc.extMap_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C'.disc.extMap_eq p⟩
  obtain ⟨B, hPaths, hBodySub, hOpenEq⟩ :=
    sub24_08D_positiveBranch_halfBranch_of_tubeArms (sep := sep) hCorner_pw x C' hg hRsrc0 hRsrc1
      u δ ε hδ0 hε0 hε_le hu_col_in hu_col_disj hC'_inj hC'_lower
      (m := 0) Fin.elim0 Fin.elim0 Fin.elim0
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0)
      Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
      Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0)
      (fun u' hu'1 hu'p _ v => hC'_v6 u' (Set.mem_iInter.mpr hu'p) hu'1 v)
      A T_map U_T hUT_open hT_cd hT_bij hT_dom hT_inj
      (fun j q => (hRim_in j q).trans (hRim_C'_eq j q).symm) hRim_out
      V_in V_out hVin_open (fun j q => (hRim_C'_eq j q).symm ▸ hVin_rim j q) hVout_open hVout_rim
      hDisj_A_T
      (fun j => hExt_eq_base.symm ▸ (hDisj_tube_base j).mono_right hPunc_sub)
      hArm_pw hArm_K hArm_wall hArm_ownS1
      bA bB hbA_eq hbB_eq CA CB
      (fun j => (hCA_disj j).mono_right hUnion_sub)
      (fun j => (hCB_disj j).mono_right hUnion_sub)
      hCA_fin hCB_fin hCA_good hCB_good
      (hBody_small.mono hUnion_sub)
      (fun l hl => (hBody_forS1 l hl).mono_left hUnion_sub)
      (hBody_locFill.mono_left hUnion_sub)
      (hBody_ownCol.mono_left hUnion_sub)
      (fun l hl => (hBody_forCol l hl).mono_left hUnion_sub)
      (fun m' => (hBody_exact m').mono_left hUnion_sub)
      (fun m' => (hBody_cres m').mono_left hUnion_sub)
      hOpen_S1 hOpen_locFill hOpen_ownCol hOpen_forCol
  exact ⟨B, hPaths, hBodySub.trans hUnion_sub, hOpenEq⟩

/-- **Single Fixed Canonical Instance (`#417`, NO `∀ G, Sel`) Closure into `SwV3BSub32P1Good`,
`SwV3BSub32P2Good`, and `CdxAstraV3BControlledInvariant` from Open-Top-Cap Core Clearance Only**:
Upgrades `Bpos : ∀ x : Ipos, CdxSolUltraHalfBranch (sep := sep) x.1` automatically via
`CdxSolUltra_04B` + `CdxSolUltra_03H` + `Sub24_08D` with ZERO extra closed-envelope `Z` witness and
ZERO full-fiber top-cap clearance hypothesis! -/
theorem swP1LinkB03_canonical_P1P2_and_controlledInvariant_of_positiveOpenCore
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (Bpos : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      CdxSolUltraHalfBranch (sep := sep) x.1)
    (hPosPW : Pairwise (Disjoint on fun x => (Bpos x).1.bodyCarrier))
    (hEmpBody : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x = ∅},
      ∀ y : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
        Disjoint (Set.range (G.C x.1).disc.core) (Bpos y).1.bodyCarrier)
    (hA : ∀ x j, Disjoint (((Bpos x).1.childA j).disc.core ''
      {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x))
    (hB : ∀ x j, Disjoint (((Bpos x).1.childB j).disc.core ''
      {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x)) :
    (∃ (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x))
      (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
      (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂)),
      SwV3BSub32P1Good sep st ∧ SwV3BSub32P2Good sep st CA CB) ∧
    (∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2) := by
  obtain ⟨Dpos, _, _, _, hDPW, hDOpen, hDCore⟩ :=
    cdxSolUltra_positiveBranches_topCapCoreClear_upgrade Sel Bpos hPosPW hEmpBody hA hB
  obtain ⟨Z, hZ, hPosZ, hZCore, hZBdy⟩ :=
    (cdxSolUltra_positiveEnvelope_exists_iff_coreAvoid Sel Dpos).mpr hDCore
  exact sub24_08D_P1P2_and_controlledInvariant_of_positiveBranches hFull probe hClear Sel Dpos
    hDPW hDOpen Z hZ hPosZ hZCore hZBdy

end Sub24_08DAndCanonicalBridge

#print axioms swP1LinkB03_restore_puncture_collars
#print axioms swP1LinkB03_puncturedBase_singleBranch_mixedAB
#print axioms swP1LinkB03_allPosBranches_puncturedBase_mixedAB
#print axioms swP1LinkB03_positiveBranch_halfBranch_of_zeroWallPuncturedBase_and_arms
#print axioms swP1LinkB03_canonical_P1P2_and_controlledInvariant_of_positiveOpenCore

end Poincare4DModern.Core
