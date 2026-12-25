import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_A9_IntrinsicStageGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 1A-0 (Part 1): Stage-1 Core Atlas Construction (`OAI_SwarmP1BDirect_Step2_Stage1CoreAtlas_Part1`)

Specializes `exists_intrinsic_oai_stage_embedding_A9` (`scale = 1 / 8`, `reflBase = false`,
`G_outer = id`, `R_v = 1 / 2`) through Step 7 (construction of `Ψ`, `O_base`, `O_tor`, `R_fin`,
and `C^∞` regularity / bijective `fderiv`), exporting the explicit far/near base formulas
(`hΨbase_far`, `hΨbase_near`, `hFj_out_base`) so Part 2 can certify literal `v = 0` Stage-1
zero-section uniqueness across the entire dual patch `D.Q.patch k` without editing any frozen file.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy
`OAI_SwarmTower_BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology Manifold ContDiff Real

section Stage1CoreRaw

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma sphereInversion_contDiffAt_s1 {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ sphereInversion z := by
  have hsq : ContDiff ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) := by
    have heq : (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => w.re * w.re + w.im * w.im := funext fun w => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [heq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (hsq.contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).smul contDiffAt_id

private lemma prod_euc4_bij_s1 {L1 : Euc4 →L[ℝ] Euc2} {L2 : ℂ →L[ℝ] Euc2}
    (h1 : ∀ u v : Euc4, L1 u = L1 v → (euc4ToEuc2Prod u).1 = (euc4ToEuc2Prod v).1)
    (h2 : Injective L2) :
    Function.Bijective (euc2ProdToEuc4CLM.comp
      (L1.prod (L2.comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM)))) := by
  have hi : Function.Injective (euc2ProdToEuc4CLM.comp
      (L1.prod (L2.comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM)))) := by
    intro a b hab
    have hp := congrArg euc4ToEuc2Prod hab
    change euc4ToEuc2Prod (euc2ProdToEuc4 (L1 a, L2 (oaiEuc2Iso (euc4ToEuc2Prod a).2))) =
      euc4ToEuc2Prod (euc2ProdToEuc4 (L1 b, L2 (oaiEuc2Iso (euc4ToEuc2Prod b).2))) at hp
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
    exact euc4HomeoEuc2Prod.injective (Prod.ext (h1 a b hp.1) (oaiEuc2Iso.injective (h2 hp.2)))
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

/-- Intermediate Step-7 package for the specialized Stage-1 intrinsic atlas
(`scale = 1/8, reflBase = false, G_outer = id, R_v = 1/2`), carrying both the
`C^∞` regularity data and the explicit near/far base evaluations for Part 2. -/
structure Stage1CoreRaw_Step2
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (N_norm : ℝ → ℂ → Euc2) (N_in : ℂ → Euc2) where
  ψ : SmoothEucDiffeo 2
  hψ_fix : ∀ u : Euc2, 7 / 8 ≤ ‖u‖ → ψ.toEquiv u = u
  hψ_map : ∀ j : Fin S.toThickened.genus, ∀ w : Euc2, ‖w‖ ≤ 15 / 8 →
    ψ.toEquiv (punctureCenter S.toThickened.genus j +
      ((1 / 8 : ℝ) * punctureRadius S.toThickened.genus) • w) =
      punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus • w
  hψ_unit : ∀ u : Euc2, ‖ψ.toEquiv u‖ ≤ 1 ↔ ‖u‖ ≤ 1
  hψ_punc : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
    punctureRadius S.toThickened.genus ≤ ‖ψ.toEquiv u - punctureCenter S.toThickened.genus j‖ ↔
      (1 / 8 : ℝ) * punctureRadius S.toThickened.genus ≤ ‖u - punctureCenter S.toThickened.genus j‖
  hψ_158 : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
    ‖ψ.toEquiv u - punctureCenter S.toThickened.genus j‖ ≤ (15 / 8 : ℝ) * punctureRadius S.toThickened.genus ↔
      ‖u - punctureCenter S.toThickened.genus j‖ ≤ (15 / 8 : ℝ) * ((1 / 8 : ℝ) * punctureRadius S.toThickened.genus)
  oriPos : Fin S.toThickened.genus → Bool
  H_pos : Fin S.toThickened.genus → ℝ → ℝ
  δ_seam : Fin S.toThickened.genus → ℝ
  ε_hi : Fin S.toThickened.genus → ℝ
  W_j : Fin S.toThickened.genus → Set Euc4
  F_j : Fin S.toThickened.genus → Euc4 → M
  hδ0 : ∀ j, 0 < δ_seam j
  hδlo : ∀ j, δ_seam j < 1 / 4
  hεhi : ∀ j, 1 + ε_hi j < 15 / 8
  hK_Wj : ∀ j, {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 15 / 8 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ W_j j
  hFj_inj : ∀ j, InjOn (F_j j) (W_j j)
  hFj_in : ∀ j, ∀ z ∈ W_j j, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 2 * δ_seam j →
    F_j j z = S.torusMap j (torusThickMap
      (torusBridgeSigned_A9 (oriPos j) (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)))).1.1
      (torusBridgeSigned_A9 (oriPos j) (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)))).2.1
      (euc4ToEuc2Prod z).2)
  hFj_out : ∀ j, ∀ z ∈ W_j j, 1 + ε_hi j ≤ ‖(euc4ToEuc2Prod z).1‖ →
    F_j j z = S.baseMap (euc2ProdToEuc4
      (punctureCenter S.toThickened.genus j +
        punctureRadius S.toThickened.genus • oaiEuc2Iso.symm (circleCollarIso_A9 (H_pos j) (oaiEuc2Iso (euc4ToEuc2Prod z).1)),
       (euc4ToEuc2Prod z).2))
  hFj_core : ∀ j, ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 →
    (euc4ToEuc2Prod z).2 = 0 →
    ∃ w : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ < 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1 ∧
      F_j j z = S.torusMap j (torusThickMap
        (torusBridgeSigned_A9 (oriPos j) (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod w).1)))).1.1
        (torusBridgeSigned_A9 (oriPos j) (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod w).1)))).2.1
        (euc4ToEuc2Prod w).2)
  hFj_out_base : ∀ j, ∀ z : Euc4, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 15 / 8 →
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
    ∃ w : Euc4, 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 15 / 8 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1 ∧
      euc2ProdToEuc4
        (punctureCenter S.toThickened.genus j +
          punctureRadius S.toThickened.genus • oaiEuc2Iso.symm (circleCollarIso_A9 (H_pos j) (oaiEuc2Iso (euc4ToEuc2Prod w).1)),
         (euc4ToEuc2Prod w).2) ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos ∧
      F_j j z = S.baseMap (euc2ProdToEuc4
        (punctureCenter S.toThickened.genus j +
          punctureRadius S.toThickened.genus • oaiEuc2Iso.symm (circleCollarIso_A9 (H_pos j) (oaiEuc2Iso (euc4ToEuc2Prod w).1)),
         (euc4ToEuc2Prod w).2))
  O_base : Set ℂ
  O_tor : Set twoTorus
  R_fin : ℝ
  hRfin_pos : 0 < R_fin
  hRfin_le_half : R_fin ≤ 1 / 2
  hOb_open : IsOpen O_base
  hOtor_open : IsOpen O_tor
  hK_Ob : (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).puncturedDisk ⊆ O_base
  hOb_sub : O_base ⊆ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).planeChartSource
  hPtor_Otor : puncturedTorus ⊆ O_tor
  hOtor_chart : O_tor ⊆ torusChartSource
  hOtor_diskInTorus : ∀ {y : ℂ}, ‖y‖ ≤ 2 → (diskInTorus y ∈ O_tor ↔ 8 / 15 < ‖y‖)
  Ψ : (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).ambientSurface × ℂ → M
  Ψ_base : ℂ × ℂ → M
  Ψ_tor : Fin S.toThickened.genus → twoTorus × ℂ → M
  hΨ_on_base : ∀ z ∈ O_base, ∀ w : ℂ,
    Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).planeInclusion z, w) = Ψ_base (z, w)
  hΨ_on_tor : ∀ j : Fin S.toThickened.genus, ∀ q ∈ O_tor, ∀ w : ℂ,
    Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).torusInclusion
      (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) j) q, w) = Ψ_tor j (q, w)
  hΨbase_near : ∀ (j : Fin S.toThickened.genus) (z w : ℂ),
    ‖(oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) j).inverse.parametrize z‖ < 15 / 8 →
    Ψ_base (z, w) = F_j j (euc2ProdToEuc4
      (oaiEuc2Iso.symm ((oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) j).inverse.parametrize z), N_in w))
  hΨbase_far : ∀ (z w : ℂ),
    (∀ j : Fin S.toThickened.genus,
      15 / 8 ≤ ‖(oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) j).inverse.parametrize z‖) →
    Ψ_base (z, w) = S.baseMap (euc2ProdToEuc4 (ψ.toEquiv (oaiEuc2Iso.symm z), N_norm ‖z‖ w))
  hΨtor_near : ∀ (j : Fin S.toThickened.genus) (y w : ℂ), 8 / 15 < ‖y‖ → ‖y‖ < 2 →
    Ψ_tor j (diskInTorus y, w) = F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y), N_in w))
  hΨtor_far : ∀ (j : Fin S.toThickened.genus) (q : twoTorus) (w : ℂ), q ∈ O_tor →
    q ∉ diskInTorus '' ball 0 2 →
    Ψ_tor j (q, w) = S.torusMap j (torusThickMap
      (torusBridgeSigned_A9 (oriPos j) q).1.1 (torusBridgeSigned_A9 (oriPos j) q).2.1 (N_in w))
  hΨtor_overlap : ∀ (j : Fin S.toThickened.genus) (y w : ℂ), w ∈ ball 0 (1 / 2 : ℝ) →
    1 / (1 - 2 * δ_seam j) ≤ ‖y‖ → ‖y‖ ≤ 2 →
    F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y), N_in w)) =
      S.torusMap j (torusThickMap
        (torusBridgeSigned_A9 (oriPos j) (diskInTorus y)).1.1
        (torusBridgeSigned_A9 (oriPos j) (diskInTorus y)).2.1 (N_in w))
  hKbase_mem : ∀ z ∈ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).puncturedDisk,
    euc2ProdToEuc4 (ψ.toEquiv (oaiEuc2Iso.symm z), N_norm ‖z‖ 0) ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos
  hbase_reg : ∀ p ∈ O_base ×ˢ ball (0 : ℂ) R_fin,
    ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      ((Ψ ∘ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).thickenedBase) ∘ oaiEuc4ToComplex_A9)
      (oaiComplexToEuc4_A9 p) ∧
    Function.Bijective (fderiv ℝ (chartAt Euc4
      (Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).thickenedBase p)) ∘
      ((Ψ ∘ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).thickenedBase) ∘ oaiEuc4ToComplex_A9))
      (oaiComplexToEuc4_A9 p))
  htor_reg : ∀ (j : Fin S.toThickened.genus), ∀ p ∈ (torusParam ⁻¹' O_tor) ×ˢ ball (0 : ℂ) R_fin,
    ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      ((Ψ ∘ Prod.map ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).torusInclusion
        (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
      (oaiComplexToEuc4_A9 p) ∧
    Function.Bijective (fderiv ℝ (chartAt Euc4
      (Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).torusInclusion
        (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) j) (torusParam p.1), p.2)) ∘
      ((Ψ ∘ Prod.map ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)).torusInclusion
        (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9))
      (oaiComplexToEuc4_A9 p))

set_option maxHeartbeats 2800000 in
/-- Constructs `Stage1CoreRaw_Step2 S N_norm N_in` (`scale = 1/8, reflBase = false, G_outer = id, R_v = 1/2`). -/
theorem exists_stage1CoreRaw_step2
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {N_norm : ℝ → ℂ → Euc2} {N_in : ℂ → Euc2}
    (hN_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => N_norm p.1 p.2) (Set.univ ×ˢ ball 0 (1 / 2 : ℝ)))
    (hN_zero : ∀ r : ℝ, N_norm r 0 = 0)
    (hN_in : ∀ r : ℝ, r ≤ 1 / 2 → ∀ w ∈ ball (0 : ℂ) (1 / 2 : ℝ), N_norm r w = N_in w)
    (hN_le1 : ∀ r : ℝ, ∀ w ∈ ball (0 : ℂ) (1 / 2 : ℝ), ‖N_norm r w‖ ≤ 1)
    (hN_bij : ∀ r : ℝ, ∀ w ∈ ball (0 : ℂ) (1 / 2 : ℝ), Function.Bijective (fderiv ℝ (N_norm r) w)) :
    Nonempty (Stage1CoreRaw_Step2 S N_norm N_in) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have hr : 0 < punctureRadius g := punctureRadius_pos hg
  have hsr : 0 < (1 / 8 : ℝ) * punctureRadius g := mul_pos (by norm_num) hr
  let C := oaiHandleSites_scaled_A9 g hg (1 / 8) (by norm_num) (by norm_num)
  let p_site : Fin g → ScaledDisk := oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num)
  have hRv_pos : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨ψ, hψ_fix, hψ_map, hψ_unit, hψ_punc, _, hψ_158⟩ :=
    exists_oaiHandleSites_scaledReparam_A9 g hg (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)
  choose oriPos H_pos δ_seam ε_hi W_j F_j _ _ _
    hδ0 _ hδlo _ hεhi hWj_o hK_Wj hFj_cd hFj_bij hFj_inj hFj_in hFj_out hFj_core hFj_out_base using
    fun j : Fin g => exists_stage_seam_glued_A9 S false j
  have hδlt4 : ∀ j : Fin g, δ_seam j < 1 / 4 := fun j => by linarith [hδlo j]
  have hNin_cd : ContDiffOn ℝ ∞ N_in (ball 0 (1 / 2 : ℝ)) := by
    intro w hw
    have h1 : ContDiffAt ℝ ∞ (fun q : ℂ => N_norm 0 q) w :=
      (hN_cd.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, hw⟩)).comp w
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw)
      fun q hq => (hN_in 0 (by norm_num) q hq).symm)).contDiffWithinAt
  have hNin_le1 : ∀ w ∈ ball (0 : ℂ) (1 / 2 : ℝ), ‖N_in w‖ ≤ 1 := fun w hw => by
    rw [← hN_in 0 (by norm_num) w hw]; exact hN_le1 0 w hw
  have hNin_bij : ∀ w ∈ ball (0 : ℂ) (1 / 2 : ℝ), Function.Bijective (fderiv ℝ N_in w) := fun w hw => by
    have hev : N_in =ᶠ[𝓝 w] N_norm 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun q hq => (hN_in 0 (by norm_num) q hq).symm
    rw [hev.fderiv_eq]; exact hN_bij 0 w hw
  let Φ_base_out : ℂ × ℂ → Euc4 := fun p => euc2ProdToEuc4 (ψ.toEquiv (oaiEuc2Iso.symm p.1), N_norm ‖p.1‖ p.2)
  have hΦbo_cd : ContDiffOn ℝ ∞ Φ_base_out (Set.univ ×ˢ ball 0 (1 / 2 : ℝ)) := by
    intro ⟨z, w⟩ ⟨_, hw⟩
    have hfst : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ψ.toEquiv (oaiEuc2Iso.symm p.1)) (z, w) :=
      ψ.contDiff_toFun.contDiffAt.comp (z, w)
        (oaiEuc2Iso.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp (z, w) contDiffAt_fst)
    have hsnd : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => N_norm ‖p.1‖ p.2) (z, w) := by
      by_cases hz : ‖z‖ < 1 / 2
      · have hev : (fun p : ℂ × ℂ => N_norm ‖p.1‖ p.2) =ᶠ[𝓝 (z, w)] (fun p : ℂ × ℂ => N_in p.2) := by
          filter_upwards [((isOpen_lt continuous_norm continuous_const).prod isOpen_ball).mem_nhds ⟨hz, hw⟩] with q ⟨hq1, hq2⟩
          exact hN_in ‖q.1‖ hq1.le q.2 hq2
        exact ((hNin_cd.contDiffAt (isOpen_ball.mem_nhds hw)).comp (z, w) contDiffAt_snd).congr_of_eventuallyEq hev
      · have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        exact (hN_cd.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, hw⟩)).comp (z, w)
          (((contDiffAt_norm ℝ hz0).comp (z, w) contDiffAt_fst).prodMk contDiffAt_snd)
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (z, w) (hfst.prodMk hsnd)).contDiffWithinAt
  have hΦbo_bij : ∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) (1 / 2 : ℝ),
      Function.Bijective (fderiv ℝ (Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 p)) := by
    rintro ⟨z, w⟩ ⟨_, hw⟩
    let F1 : ℂ → Euc2 := fun u => ψ.toEquiv (oaiEuc2Iso.symm u)
    have hF1_cd : ContDiff ℝ ∞ F1 := ψ.contDiff_toFun.comp oaiEuc2Iso.symm.toContinuousLinearEquiv.contDiff
    have hF1_bij : Function.Bijective (fderiv ℝ F1 z) := by
      have h2 : DifferentiableAt ℝ (⇑oaiEuc2Iso.symm) z := oaiEuc2Iso.symm.toContinuousLinearEquiv.differentiableAt
      have h3 : DifferentiableAt ℝ ψ.toEquiv (oaiEuc2Iso.symm z) := ψ.contDiff_toFun.differentiable (by decide) _
      have hψ_bij : Function.Bijective (fderiv ℝ ψ.toEquiv (oaiEuc2Iso.symm z)) := by
        have hcomp : (ψ.toEquiv.symm ∘ ψ.toEquiv) =ᶠ[𝓝 (oaiEuc2Iso.symm z)] id :=
          Eventually.of_forall fun u => ψ.toEquiv.symm_apply_apply u
        have hfd := hcomp.fderiv_eq (𝕜 := ℝ)
        rw [fderiv_comp _ (ψ.contDiff_invFun.differentiable (by decide) _) h3, fderiv_id] at hfd
        have hi : Function.Injective (fderiv ℝ ψ.toEquiv (oaiEuc2Iso.symm z)) := fun u v huv => by
          have ha (x : Euc2) : fderiv ℝ ψ.toEquiv.symm _ (fderiv ℝ ψ.toEquiv _ x) = x :=
            congrArg (fun L : Euc2 →L[ℝ] Euc2 => L x) hfd
          rw [← ha u, ← ha v, huv]
        exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
      have hoai_bij : Function.Bijective (fderiv ℝ (⇑oaiEuc2Iso.symm) z) := by
        have hfd : fderiv ℝ (⇑oaiEuc2Iso.symm) z = oaiEuc2Iso.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
          oaiEuc2Iso.symm.toContinuousLinearEquiv.hasFDerivAt.fderiv
        rw [hfd]; exact oaiEuc2Iso.symm.toContinuousLinearEquiv.bijective
      change Function.Bijective (fderiv ℝ (ψ.toEquiv ∘ (⇑oaiEuc2Iso.symm)) z)
      rw [fderiv_comp z h3 h2]
      exact hψ_bij.comp hoai_bij
    have hΦ_diff : DifferentiableAt ℝ Φ_base_out (z, w) :=
      (hΦbo_cd.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, hw⟩)).differentiableAt (by simp)
    have hΦ_bij : Function.Bijective (fderiv ℝ Φ_base_out (z, w)) := by
      have hi : Function.Injective (fderiv ℝ Φ_base_out (z, w)) := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨dz, dw⟩ h0
        have hfst_eq : euc4FstCLM (fderiv ℝ Φ_base_out (z, w) (dz, dw)) = fderiv ℝ F1 z dz := by
          have h1 : (euc4FstCLM ∘ Φ_base_out) = F1 ∘ ⇑(ContinuousLinearMap.fst ℝ ℂ ℂ) := funext fun q => by
            simp [Φ_base_out, F1, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hd1 := (euc4FstCLM.hasFDerivAt.comp (z, w) hΦ_diff.hasFDerivAt).fderiv
          have hd2 := ((hF1_cd.differentiable (by decide) z).hasFDerivAt.comp (z, w)
            (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).fderiv
          have heq : fderiv ℝ (euc4FstCLM ∘ Φ_base_out) (z, w) =
              fderiv ℝ (F1 ∘ ⇑(ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, w) := by rw [h1]
          rw [hd1, hd2] at heq
          exact congrArg (fun L : complexTwoSpace →L[ℝ] Euc2 => L (dz, dw)) heq
        have hdz0 : dz = 0 := hF1_bij.1 (by rw [← hfst_eq, h0, map_zero, map_zero])
        have hsnd_eq : euc4SndCLM (fderiv ℝ Φ_base_out (z, w) (0, dw)) = fderiv ℝ (N_norm ‖z‖) w dw := by
          let incl : ℂ → complexTwoSpace := fun q => (z, q)
          have hincl_d : HasFDerivAt incl (ContinuousLinearMap.inr ℝ ℂ ℂ) w :=
            (hasFDerivAt_const z w).prodMk (hasFDerivAt_id w)
          have hcomp : euc4SndCLM ∘ Φ_base_out ∘ incl = N_norm ‖z‖ := funext fun q => by
            simp [Φ_base_out, incl, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hd := (euc4SndCLM.hasFDerivAt.comp w (hΦ_diff.hasFDerivAt.comp w hincl_d)).fderiv
          rw [hcomp] at hd
          simpa using congrArg (fun L : ℂ →L[ℝ] Euc2 => L dw) hd.symm
        rw [hdz0] at h0
        have hdw0 : dw = 0 := (hN_bij ‖z‖ w hw).1 (by rw [← hsnd_eq, h0, map_zero, map_zero])
        exact Prod.ext hdz0 hdw0
      have hfr : Module.finrank ℝ complexTwoSpace = Module.finrank ℝ Euc4 := by
        rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hi⟩
    have hd_euc := oaiEuc4ToComplex_A9.differentiableAt (x := oaiComplexToEuc4_A9 (z, w))
    have hd_Φ : DifferentiableAt ℝ Φ_base_out (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))) := by simpa using hΦ_diff
    rw [fderiv_comp _ hd_Φ hd_euc, oaiEuc4ToComplex_A9.fderiv]
    exact (by simpa using hΦ_bij : Function.Bijective (fderiv ℝ Φ_base_out (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))))).comp
      oaiEuc4ToComplex_A9.bijective
  have hKbase_mem : ∀ z ∈ C.puncturedDisk, Φ_base_out (z, 0) ∈ handleToEuc4 '' puncturedDiscBase g hg := by
    intro z hz
    have hz_u : oaiEuc2Iso (oaiEuc2Iso.symm z) = z := oaiEuc2Iso.apply_symm_apply z
    rw [← hz_u, oaiHandleSites_scaled_A9_mem_puncturedDisk_iff] at hz
    have hψ_le1 : ‖ψ.toEquiv (oaiEuc2Iso.symm z)‖ ≤ 1 := (hψ_unit _).mpr hz.1
    refine ⟨(⟨ψ.toEquiv (oaiEuc2Iso.symm z), mem_closedBall_zero_iff.mpr hψ_le1⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), ?_, by simp [Φ_base_out, hN_zero, handleToEuc4]⟩
    intro j
    change punctureRadius g ≤ ‖ψ.toEquiv (oaiEuc2Iso.symm z) - punctureCenter g j‖
    rw [hψ_punc j]; exact hz.2 j
  let U_bo : Set (ℂ × ℂ) := (C.planeChartSource ×ˢ ball 0 (1 / 2 : ℝ)) ∩ Φ_base_out ⁻¹' S.baseOpenDom
  have hUbo_open : IsOpen U_bo :=
    (hΦbo_cd.continuousOn.mono (by exact fun _ h => ⟨trivial, h.2⟩)).isOpen_inter_preimage
      (C.open_planeChartSource.prod isOpen_ball) S.isOpen_baseOpenDom
  have hK_Ubo : C.puncturedDisk ×ˢ ({0} : Set ℂ) ⊆ U_bo := by
    rintro ⟨z, w⟩ ⟨hz, rfl⟩
    exact ⟨⟨C.puncturedDisk_subset_chart hz, mem_ball_self hRv_pos⟩, S.base_subset_dom (hKbase_mem z hz)⟩
  obtain ⟨O_base0, O_w0, hOb0_o, hOw0_o, hK_Ob0, h0_Ow0, hprod_Ubo⟩ :=
    generalized_tube_lemma C.isCompact_puncturedDisk isCompact_singleton hUbo_open hK_Ubo
  obtain ⟨R_dom, hRdom_pos, hBall_Ow0⟩ := Metric.isOpen_iff.mp hOw0_o 0 (h0_Ow0 rfl)
  let R_fin : ℝ := min R_dom (1 / 2 : ℝ)
  have hRfin_pos : 0 < R_fin := lt_min hRdom_pos hRv_pos
  have hRfin_le_half : R_fin ≤ 1 / 2 := min_le_right _ _
  have hBall_Rfin_sub_Ow0 : ball (0 : ℂ) R_fin ⊆ O_w0 :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hBall_Ow0
  let O_base : Set ℂ := O_base0 ∩ C.planeChartSource
  have hOb_open : IsOpen O_base := hOb0_o.inter C.open_planeChartSource
  have hK_Ob : C.puncturedDisk ⊆ O_base := fun z hz => ⟨hK_Ob0 hz, C.puncturedDisk_subset_chart hz⟩
  have hOb_sub : O_base ⊆ C.planeChartSource := inter_subset_right
  have hOb_Ubo : O_base ×ˢ ball (0 : ℂ) R_fin ⊆ U_bo :=
    fun p hp => hprod_Ubo ⟨hp.1.1, hBall_Rfin_sub_Ow0 hp.2⟩
  let O_tor : Set twoTorus := (diskInTorus '' closedDisk (8 / 15 : ℝ))ᶜ
  have hOtor_open : IsOpen O_tor :=
    ((isCompact_closedDisk (8 / 15 : ℝ)).image continuous_diskInTorus).isClosed.isOpen_compl
  have hPtor_Otor : puncturedTorus ⊆ O_tor := compl_subset_compl.mpr
    (image_mono (closedBall_subset_ball (by norm_num : (8 / 15 : ℝ) < 1)))
  have hOtor_chart : O_tor ⊆ torusChartSource := compl_subset_compl.mpr
    (image_mono (closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 8 / 15)))
  have hOtor_diskInTorus : ∀ {y : ℂ}, ‖y‖ ≤ 2 → (diskInTorus y ∈ O_tor ↔ 8 / 15 < ‖y‖) := fun {y} hy => by
    refine ⟨fun h => lt_of_not_ge fun hle => h ⟨y, closedDisk_mem.mpr hle, rfl⟩, fun hlt ⟨z, hz, hEq⟩ => ?_⟩
    have hz2 : ‖z‖ ≤ 2 := (closedDisk_mem.mp hz).trans (by norm_num)
    cases diffeoOn_diskInTorus.injOn (closedDisk_mem.mpr hz2) (closedDisk_mem.mpr hy) hEq
    exact hlt.not_ge (closedDisk_mem.mp hz)
  have hsite_uniq : ∀ {z : ℂ} {j₁ j₂ : Fin g},
      ‖(p_site j₁).inverse.parametrize z‖ ≤ 2 → ‖(p_site j₂).inverse.parametrize z‖ ≤ 2 → j₁ = j₂ := by
    intro z j₁ j₂ h1 h2
    have hm1 : z ∈ (p_site j₁).doubleDisk := ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr h1)
    have hm2 : z ∈ (p_site j₂).doubleDisk := ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr h2)
    exact oaiHandleSite_scaled_A9_injective g hg (1 / 8) (by norm_num) (C.doubleDisk_eq ⟨j₁, rfl⟩ ⟨j₂, rfl⟩ hm1 hm2)
  let Ψ_base : ℂ × ℂ → M := fun p =>
    if h : ∃ j : Fin g, ‖(p_site j).inverse.parametrize p.1‖ < 15 / 8 then
      let j := Classical.choose h
      F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize p.1), N_in p.2))
    else
      S.baseMap (Φ_base_out p)
  let Ψ_tor : Fin g → twoTorus × ℂ → M := fun j p =>
    if h : ∃ y : ℂ, 8 / 15 < ‖y‖ ∧ ‖y‖ < 2 ∧ diskInTorus y = p.1 then
      let y := Classical.choose h
      F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y), N_in p.2))
    else
      S.torusMap j (torusThickMap
        (torusBridgeSigned_A9 (oriPos j) p.1).1.1
        (torusBridgeSigned_A9 (oriPos j) p.1).2.1 (N_in p.2))
  have hΨbase_near : ∀ (j : Fin g) (z w : ℂ), ‖(p_site j).inverse.parametrize z‖ < 15 / 8 →
      Ψ_base (z, w) = F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize z), N_in w)) := by
    intro j z w hj
    have hex : ∃ k : Fin g, ‖(p_site k).inverse.parametrize z‖ < 15 / 8 := ⟨j, hj⟩
    simp only [Ψ_base, hex, ↓reduceDIte]
    have hjeq : Classical.choose hex = j :=
      hsite_uniq ((Classical.choose_spec hex).le.trans (by norm_num)) (hj.le.trans (by norm_num))
    rw [hjeq]
  have hΨbase_far : ∀ (z w : ℂ), (∀ j : Fin g, 15 / 8 ≤ ‖(p_site j).inverse.parametrize z‖) →
      Ψ_base (z, w) = S.baseMap (Φ_base_out (z, w)) := by
    intro z w hfar
    have hnot : ¬ ∃ j : Fin g, ‖(p_site j).inverse.parametrize z‖ < 15 / 8 := by
      rintro ⟨j, hj⟩; exact (hfar j).not_gt hj
    simp only [Ψ_base, hnot, ↓reduceDIte]
  have hΨbase_overlap : ∀ (j : Fin g) (z w : ℂ), w ∈ ball 0 (1 / 2 : ℝ) →
      max (7 / 4 : ℝ) (1 + ε_hi j) ≤ ‖(p_site j).inverse.parametrize z‖ →
      ‖(p_site j).inverse.parametrize z‖ ≤ 15 / 8 →
      F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize z), N_in w)) =
        S.baseMap (Φ_base_out (z, w)) := by
    intro j z w hw hlo hhi
    let x : Euc2 := oaiEuc2Iso.symm ((p_site j).inverse.parametrize z)
    have hx_norm : ‖x‖ = ‖(p_site j).inverse.parametrize z‖ := LinearIsometryEquiv.norm_map _ _
    have hmem_W : euc2ProdToEuc4 (x, N_in w) ∈ W_j j :=
      hK_Wj j ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hx_norm]; linarith [le_max_left (7 / 4 : ℝ) (1 + ε_hi j)],
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hx_norm]; exact hhi,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hNin_le1 w hw⟩
    rw [hFj_out j _ hmem_W (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hx_norm]; exact (le_max_right _ _).trans hlo)]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Bool.false_eq_true, ↓reduceIte, id_eq]
    rw [circleCollarIso_A9_eq_id (by rw [LinearIsometryEquiv.norm_map, hx_norm]; exact (le_max_left _ _).trans hlo),
      LinearIsometryEquiv.symm_apply_apply]
    have hz_eq : oaiEuc2Iso.symm z = punctureCenter g j + ((1 / 8 : ℝ) * punctureRadius g) • x := by
      have h1 : (p_site j).parametrize (oaiEuc2Iso x) = z := by
        dsimp [x]; rw [LinearIsometryEquiv.apply_symm_apply, ScaledDisk.parametrize_op]
      rw [oaiHandleSite_scaled_A9_parametrize] at h1
      exact oaiEuc2Iso.injective (by rw [oaiEuc2Iso.apply_symm_apply, ← h1])
    have hz_norm_lt : ‖z‖ < 1 / 2 := by
      have hc := punctureCenter_norm_add_radius_lt_quarter hg j
      have htri : ‖oaiEuc2Iso.symm z‖ ≤ ‖punctureCenter g j‖ + ((1 / 8 : ℝ) * punctureRadius g) * ‖x‖ := by
        rw [hz_eq]
        calc ‖punctureCenter g j + ((1 / 8 : ℝ) * punctureRadius g) • x‖
            ≤ ‖punctureCenter g j‖ + ‖((1 / 8 : ℝ) * punctureRadius g) • x‖ := norm_add_le _ _
          _ = ‖punctureCenter g j‖ + ((1 / 8 : ℝ) * punctureRadius g) * ‖x‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsr]
      rw [LinearIsometryEquiv.norm_map] at htri
      have hx158 : ‖x‖ ≤ 15 / 8 := by linarith
      nlinarith
    dsimp only [Φ_base_out]
    rw [hN_in ‖z‖ hz_norm_lt.le w hw, hz_eq, hψ_map j x (by linarith)]
  have hΨtor_near : ∀ (j : Fin g) (y w : ℂ), 8 / 15 < ‖y‖ → ‖y‖ < 2 →
      Ψ_tor j (diskInTorus y, w) = F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y), N_in w)) := by
    intro j y w hlo hhi
    have hex : ∃ y' : ℂ, 8 / 15 < ‖y'‖ ∧ ‖y'‖ < 2 ∧ diskInTorus y' = diskInTorus y := ⟨y, hlo, hhi, rfl⟩
    simp only [Ψ_tor, hex, ↓reduceDIte]
    obtain ⟨_, h2, h3⟩ := Classical.choose_spec hex
    rw [diffeoOn_diskInTorus.injOn (closedDisk_mem.mpr h2.le) (closedDisk_mem.mpr hhi.le) h3]
  have hΨtor_far : ∀ (j : Fin g) (q : twoTorus) (w : ℂ), q ∈ O_tor →
      q ∉ diskInTorus '' ball 0 2 →
      Ψ_tor j (q, w) = S.torusMap j (torusThickMap
        (torusBridgeSigned_A9 (oriPos j) q).1.1 (torusBridgeSigned_A9 (oriPos j) q).2.1 (N_in w)) := by
    intro j q w _ hnot
    have hn : ¬ ∃ y : ℂ, 8 / 15 < ‖y‖ ∧ ‖y‖ < 2 ∧ diskInTorus y = q := by
      rintro ⟨y, _, hy2, hyEq⟩; exact hnot ⟨y, mem_ball_zero_iff.mpr hy2, hyEq⟩
    simp only [Ψ_tor, hn, ↓reduceDIte]
  have hΨtor_overlap : ∀ (j : Fin g) (y w : ℂ), w ∈ ball 0 (1 / 2 : ℝ) →
      1 / (1 - 2 * δ_seam j) ≤ ‖y‖ → ‖y‖ ≤ 2 →
      F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y), N_in w)) =
        S.torusMap j (torusThickMap
          (torusBridgeSigned_A9 (oriPos j) (diskInTorus y)).1.1
          (torusBridgeSigned_A9 (oriPos j) (diskInTorus y)).2.1 (N_in w)) := by
    intro j y w hw hlo hhi
    have hypos : 0 < ‖y‖ := by linarith [div_pos zero_lt_one (show 0 < 1 - 2 * δ_seam j by linarith [hδlo j])]
    have hinv_lo : 1 / 2 ≤ ‖sphereInversion y‖ := by
      rw [norm_inversion, le_inv_comm₀ (by norm_num) hypos]; linarith
    have hinv_hi : ‖sphereInversion y‖ ≤ 1 - 2 * δ_seam j := by
      rw [norm_inversion, inv_le_comm₀ hypos (by linarith [hδlo j])]; simpa [one_div] using hlo
    have hmem_W : euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y), N_in w) ∈ W_j j :=
      hK_Wj j ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lo,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; linarith [hδ0 j],
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hNin_le1 w hw⟩
    rw [hFj_in j _ hmem_W (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lo)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_hi)]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.apply_symm_apply, inversion_inversion]
  have hΨ_overlap : ∀ (j : Fin g) (z : ℂ) (q : twoTorus) (w : ℂ),
      z ∈ O_base → q ∈ O_tor → C.planeInclusion z = C.torusInclusion (p_site j) q →
      Ψ_base (z, w) = Ψ_tor j (q, w) := by
    intro j z q w hzO hqO hEq
    obtain ⟨x, hx_ann, rfl, rfl⟩ := C.exists_seam_coordinates ⟨j, rfl⟩ (hOb_sub hzO) (hOtor_chart hqO) hEq
    have hinv_norm_le : ‖sphereInversion x‖ ≤ 2 := (inversion_mem_openSeamAnnulus hx_ann).2.le
    have hinv_gt : 8 / 15 < ‖sphereInversion x‖ := (hOtor_diskInTorus hinv_norm_le).mp hqO
    have hx_lt : ‖x‖ < 15 / 8 := by
      have hxpos : 0 < ‖x‖ := by linarith [hx_ann.1]
      rw [norm_inversion, lt_inv_comm₀ (by norm_num) hxpos] at hinv_gt; linarith
    have hinv_lt : ‖sphereInversion x‖ < 2 := (inversion_mem_openSeamAnnulus hx_ann).2
    rw [hΨbase_near j ((p_site j).parametrize x) w (by rw [ScaledDisk.op_parametrize]; exact hx_lt),
      hΨtor_near j (sphereInversion x) w hinv_gt hinv_lt, ScaledDisk.op_parametrize, inversion_inversion]
  let Ψ : C.ambientSurface × ℂ → M := fun p =>
    if h1 : ∃ z ∈ O_base, C.planeInclusion z = p.1 then
      Ψ_base (Classical.choose h1, p.2)
    else if h2 : ∃ j : Fin g, ∃ q ∈ O_tor, C.torusInclusion (p_site j) q = p.1 then
      let j := Classical.choose h2
      Ψ_tor j (Classical.choose (Classical.choose_spec h2), p.2)
    else
      S.baseMap (euc2ProdToEuc4 (0, 0))
  have hΨ_on_base : ∀ z ∈ O_base, ∀ w : ℂ, Ψ (C.planeInclusion z, w) = Ψ_base (z, w) := by
    intro z hz w
    have h1 : ∃ z' ∈ O_base, C.planeInclusion z' = C.planeInclusion z := ⟨z, hz, rfl⟩
    simp only [Ψ, h1, ↓reduceDIte]
    obtain ⟨hz', hEq⟩ := Classical.choose_spec h1
    rw [C.diffeoOn_planeInclusion.injOn (hOb_sub hz') (hOb_sub hz) hEq]
  have hΨ_on_tor : ∀ (j : Fin g), ∀ q ∈ O_tor, ∀ w : ℂ, Ψ (C.torusInclusion (p_site j) q, w) = Ψ_tor j (q, w) := by
    intro j q hq w
    by_cases h1 : ∃ z ∈ O_base, C.planeInclusion z = C.torusInclusion (p_site j) q
    · simp only [Ψ, h1, ↓reduceDIte]
      obtain ⟨hzO, hEq⟩ := Classical.choose_spec h1
      exact hΨ_overlap j _ q w hzO hq hEq
    · have h2 : ∃ k : Fin g, ∃ q' ∈ O_tor, C.torusInclusion (p_site k) q' = C.torusInclusion (p_site j) q :=
        ⟨j, q, hq, rfl⟩
      simp only [Ψ, h1, h2, ↓reduceDIte]
      obtain ⟨hq', hEq⟩ := Classical.choose_spec (Classical.choose_spec h2)
      obtain ⟨hp_eq, hq_eq⟩ := C.torusInclusion_eq ⟨Classical.choose h2, rfl⟩ ⟨j, rfl⟩ (hOtor_chart hq') (hOtor_chart hq) hEq
      have hjeq : Classical.choose h2 = j := oaiHandleSite_scaled_A9_injective g hg (1 / 8) (by norm_num) hp_eq
      exact congrArg₂ Ψ_tor hjeq (Prod.ext hq_eq rfl)
  have hbase_reg : ∀ p ∈ O_base ×ˢ ball (0 : ℂ) R_fin,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 p) ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (C.thickenedBase p)) ∘
        ((Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 p)) := by
    rintro ⟨z, w⟩ ⟨hzO, hwR⟩
    have hwRv : w ∈ ball (0 : ℂ) (1 / 2 : ℝ) := Metric.ball_subset_ball hRfin_le_half hwR
    by_cases hnear : ∃ j : Fin g, ‖(p_site j).inverse.parametrize z‖ < 15 / 8
    · obtain ⟨j, hj⟩ := hnear
      have hgt12 : 1 / 2 < ‖(p_site j).inverse.parametrize z‖ :=
        (C.mem_planeChartSource_iff (show p_site j ∈ C.sites from ⟨j, rfl⟩)
          (hj.le.trans (by norm_num))).mp (by rw [ScaledDisk.parametrize_op]; exact hOb_sub hzO)
      let A_j : Euc4 → Euc4 := fun q =>
        euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize (oaiEuc4ToComplex_A9 q).1), N_in (oaiEuc4ToComplex_A9 q).2)
      let O_j : Set Euc4 := oaiEuc4ToComplex_A9 ⁻¹'
        ((O_base ∩ {u : ℂ | 1 / 2 < ‖(p_site j).inverse.parametrize u‖ ∧ ‖(p_site j).inverse.parametrize u‖ < 15 / 8}) ×ˢ
          ball 0 R_fin)
      have hOj_open : IsOpen O_j := oaiEuc4ToComplex_A9.continuous.isOpen_preimage _
        ((hOb_open.inter ((isOpen_lt continuous_const (continuous_norm.comp (p_site j).inverse.continuous_parametrize)).inter
          (isOpen_lt (continuous_norm.comp (p_site j).inverse.continuous_parametrize) continuous_const))).prod isOpen_ball)
      have hp_Oj : oaiComplexToEuc4_A9 (z, w) ∈ O_j := by
        simp only [O_j, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]; exact ⟨⟨hzO, hgt12, hj⟩, hwR⟩
      have hev : ((Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))] (F_j j ∘ A_j) := by
        filter_upwards [hOj_open.mem_nhds hp_Oj] with q hq
        change Ψ (C.planeInclusion (oaiEuc4ToComplex_A9 q).1, (oaiEuc4ToComplex_A9 q).2) = _
        rw [hΨ_on_base _ hq.1.1 _, hΨbase_near j _ _ hq.1.2.2]; rfl
      have hAj_mem : A_j (oaiComplexToEuc4_A9 (z, w)) ∈ W_j j := by
        refine hK_Wj j ?_; dsimp only [A_j]; rw [ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hgt12.le,
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj.le,
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hNin_le1 w hwRv⟩
      have hAj_cd : ContDiffAt ℝ ∞ A_j (oaiComplexToEuc4_A9 (z, w)) := by
        have hlin : ContDiff ℝ ∞ (fun q : Euc4 => oaiEuc2Iso.symm ((p_site j).inverse.parametrize (oaiEuc4ToComplex_A9 q).1)) := by
          have heq : (fun q : Euc4 => oaiEuc2Iso.symm ((p_site j).inverse.parametrize (oaiEuc4ToComplex_A9 q).1)) =
              fun q : Euc4 => oaiEuc2Iso.symm (-(p_site j).radius⁻¹ • (p_site j).center) +
                (p_site j).radius⁻¹ • (euc4ToEuc2Prod q).1 := funext fun q => by
            change oaiEuc2Iso.symm (-(p_site j).radius⁻¹ • (p_site j).center + (p_site j).radius⁻¹ • oaiEuc2Iso (euc4ToEuc2Prod q).1) = _
            rw [map_add, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply]
          rw [heq]; exact contDiff_const.add (euc4FstCLM.contDiff.const_smul _)
        have hN_at : ContDiffAt ℝ ∞ (fun q : Euc4 => N_in (oaiEuc4ToComplex_A9 q).2) (oaiComplexToEuc4_A9 (z, w)) := by
          have hN0 : ContDiffAt ℝ ∞ N_in (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))).2 := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hNin_cd.contDiffAt (isOpen_ball.mem_nhds hwRv)
          exact hN0.comp (oaiComplexToEuc4_A9 (z, w))
            ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp oaiEuc4ToComplex_A9.toContinuousLinearMap).contDiff.contDiffAt
        exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (hlin.contDiffAt.prodMk hN_at)
      have hAj_bij : Function.Bijective (fderiv ℝ A_j (oaiComplexToEuc4_A9 (z, w))) := by
        have hAj_form : A_j = fun q : Euc4 =>
            euc2ProdToEuc4 (oaiEuc2Iso.symm (-(p_site j).radius⁻¹ • (p_site j).center) + (p_site j).radius⁻¹ • euc4FstCLM q,
              N_in (oaiEuc2Iso (euc4ToEuc2Prod q).2)) := funext fun q => by
          dsimp only [A_j]; congr 1
          change (oaiEuc2Iso.symm (-(p_site j).radius⁻¹ • (p_site j).center + (p_site j).radius⁻¹ • oaiEuc2Iso (euc4ToEuc2Prod q).1), _) = _
          rw [map_add, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply]; rfl
        have h1_d : HasFDerivAt (fun q : Euc4 => oaiEuc2Iso.symm (-(p_site j).radius⁻¹ • (p_site j).center) + (p_site j).radius⁻¹ • euc4FstCLM q)
            ((p_site j).radius⁻¹ • euc4FstCLM) (oaiComplexToEuc4_A9 (z, w)) :=
          (euc4FstCLM.hasFDerivAt.const_smul (p_site j).radius⁻¹).const_add _
        have h2_d : HasFDerivAt (fun q : Euc4 => N_in (oaiEuc2Iso (euc4ToEuc2Prod q).2))
            ((fderiv ℝ N_in w).comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM))
            (oaiComplexToEuc4_A9 (z, w)) := by
          have ha : HasFDerivAt (fun q : Euc4 => oaiEuc2Iso (euc4ToEuc2Prod q).2)
              (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM) (oaiComplexToEuc4_A9 (z, w)) :=
            oaiEuc2Iso.toContinuousLinearEquiv.hasFDerivAt.comp _ euc4SndCLM.hasFDerivAt
          have hb : HasFDerivAt N_in (fderiv ℝ N_in w) (oaiEuc2Iso (euc4ToEuc2Prod (oaiComplexToEuc4_A9 (z, w))).2) := by
            simpa using ((hNin_cd.contDiffAt (isOpen_ball.mem_nhds hwRv)).differentiableAt (by simp)).hasFDerivAt
          exact hb.comp (oaiComplexToEuc4_A9 (z, w)) ha
        have hfd : fderiv ℝ A_j (oaiComplexToEuc4_A9 (z, w)) =
            euc2ProdToEuc4CLM.comp (((p_site j).radius⁻¹ • euc4FstCLM).prod
              ((fderiv ℝ N_in w).comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM))) := by
          rw [hAj_form]; exact (euc2ProdToEuc4CLM.hasFDerivAt.comp _ (h1_d.prodMk h2_d)).fderiv
        rw [hfd]
        exact prod_euc4_bij_s1
          (fun a b hab => smul_right_injective Euc2 (inv_ne_zero (p_site j).radius_pos.ne') hab)
          (hNin_bij w hwRv).1
      have hcd_res : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_j j ∘ A_j) (oaiComplexToEuc4_A9 (z, w)) :=
        ((hFj_cd j).contMDiffAt ((hWj_o j).mem_nhds hAj_mem)).comp _ hAj_cd.contMDiffAt
      refine ⟨hcd_res.congr_of_eventuallyEq hev, ?_⟩
      have hval_eq : Ψ (C.thickenedBase (z, w)) = F_j j (A_j (oaiComplexToEuc4_A9 (z, w))) := by
        simpa using hev.self_of_nhds
      have hev_c : (chartAt Euc4 (Ψ (C.thickenedBase (z, w))) ∘ ((Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
          ((chartAt Euc4 (F_j j (A_j (oaiComplexToEuc4_A9 (z, w)))) ∘ F_j j) ∘ A_j) := by
        rw [hval_eq]; exact hev.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]
      have hd1 := hAj_cd.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (chartAt Euc4 (F_j j (A_j (oaiComplexToEuc4_A9 (z, w)))) ∘ F_j j) (A_j (oaiComplexToEuc4_A9 (z, w))) :=
        ((((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_j j (A_j (oaiComplexToEuc4_A9 (z, w))))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _
          ((hFj_cd j).contMDiffAt ((hWj_o j).mem_nhds hAj_mem))).mdifferentiableAt (by simp)).differentiableAt
      rw [fderiv_comp _ hd2 hd1]
      exact (hFj_bij j _ hAj_mem).comp hAj_bij
    · have hfar : ∀ j : Fin g, 15 / 8 ≤ ‖(p_site j).inverse.parametrize z‖ := fun j => not_lt.mp fun h => hnear ⟨j, h⟩
      let O_far : Set Euc4 := oaiEuc4ToComplex_A9 ⁻¹'
        ((O_base ∩ ⋂ j : Fin g, {u : ℂ | max (7 / 4 : ℝ) (1 + ε_hi j) < ‖(p_site j).inverse.parametrize u‖}) ×ˢ ball 0 R_fin)
      have hOfar_open : IsOpen O_far := oaiEuc4ToComplex_A9.continuous.isOpen_preimage _
        ((hOb_open.inter (isOpen_iInter_of_finite fun j =>
          isOpen_lt continuous_const (continuous_norm.comp (p_site j).inverse.continuous_parametrize))).prod isOpen_ball)
      have hp_Ofar : oaiComplexToEuc4_A9 (z, w) ∈ O_far := by
        simp only [O_far, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨⟨hzO, mem_iInter.mpr fun j => (max_lt (by norm_num) (hεhi j)).trans_le (hfar j)⟩, hwR⟩
      have hev : ((Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
          (S.baseMap ∘ (Φ_base_out ∘ oaiEuc4ToComplex_A9)) := by
        filter_upwards [hOfar_open.mem_nhds hp_Ofar] with q hq
        change Ψ (C.planeInclusion (oaiEuc4ToComplex_A9 q).1, (oaiEuc4ToComplex_A9 q).2) = _
        rw [hΨ_on_base _ hq.1.1 _]
        by_cases h1 : ∃ j : Fin g, ‖(p_site j).inverse.parametrize (oaiEuc4ToComplex_A9 q).1‖ < 15 / 8
        · obtain ⟨j, hj⟩ := h1
          rw [hΨbase_near j _ _ hj]
          exact hΨbase_overlap j _ _ (Metric.ball_subset_ball hRfin_le_half hq.2) (le_of_lt (mem_iInter.mp hq.1.2 j)) hj.le
        · exact hΨbase_far _ _ fun j => not_lt.mp fun h => h1 ⟨j, h⟩
      have hmem_dom : Φ_base_out (z, w) ∈ S.baseOpenDom := (hOb_Ubo ⟨hzO, hwR⟩).2
      have hΦbo_at : ContDiffAt ℝ ∞ (Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, w)) := by
        have hΦ0 : ContDiffAt ℝ ∞ Φ_base_out (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))) := by
          rw [ContinuousLinearEquiv.apply_symm_apply]
          exact hΦbo_cd.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, hwRv⟩)
        exact hΦ0.comp (oaiComplexToEuc4_A9 (z, w)) oaiEuc4ToComplex_A9.contDiff.contDiffAt
      have hcd_res : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (S.baseMap ∘ (Φ_base_out ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 (z, w)) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ S.baseMap ((Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, w))) := by
          simpa using S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hmem_dom)
        exact h1.comp _ hΦbo_at.contMDiffAt
      refine ⟨hcd_res.congr_of_eventuallyEq hev, ?_⟩
      have hval_eq : Ψ (C.thickenedBase (z, w)) = S.baseMap (Φ_base_out (z, w)) := by simpa using hev.self_of_nhds
      have hev_c : (chartAt Euc4 (Ψ (C.thickenedBase (z, w))) ∘ ((Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
          ((chartAt Euc4 (S.baseMap (Φ_base_out (z, w))) ∘ S.baseMap) ∘ (Φ_base_out ∘ oaiEuc4ToComplex_A9)) := by
        rw [hval_eq]; exact hev.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]
      have hd1 := hΦbo_at.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (Φ_base_out (z, w))) ∘ S.baseMap)
          ((Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, w))) := by
        have hbase_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ S.baseMap ((Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, w))) := by
          simpa using S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hmem_dom)
        have hchart_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S.baseMap (Φ_base_out (z, w))))
            (S.baseMap ((Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, w)))) := by
          simpa using (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S.baseMap (Φ_base_out (z, w)))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
        exact ((hchart_at.comp _ hbase_at).mdifferentiableAt (by simp)).differentiableAt
      rw [fderiv_comp (oaiComplexToEuc4_A9 (z, w)) hd2 hd1]
      have hb : Function.Bijective (fderiv ℝ (chartAt Euc4 (S.baseMap (Φ_base_out (z, w))) ∘ S.baseMap)
          ((Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, w)))) := by
        simpa using S.bij_fderiv_baseMap (Φ_base_out (z, w)) hmem_dom
      exact hb.comp (hΦbo_bij (z, w) ⟨trivial, hwRv⟩)
  have htor_reg : ∀ (j : Fin g), ∀ p ∈ (torusParam ⁻¹' O_tor) ×ˢ ball (0 : ℂ) R_fin,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        ((Ψ ∘ Prod.map (C.torusInclusion (p_site j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 p) ∧
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Ψ (C.torusInclusion (p_site j) (torusParam p.1), p.2)) ∘
          ((Ψ ∘ Prod.map (C.torusInclusion (p_site j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 p)) := by
    intro j ⟨u, w⟩ ⟨huO, hwR⟩
    have hwRv : w ∈ ball (0 : ℂ) (1 / 2 : ℝ) := Metric.ball_subset_ball hRfin_le_half hwR
    have hqO : torusParam u ∈ O_tor := huO
    by_cases hnear : ∃ y : ℂ, 8 / 15 < ‖y‖ ∧ ‖y‖ < 2 ∧ diskInTorus y = torusParam u
    · obtain ⟨y, hy1, hy2, hyEq⟩ := hnear
      obtain ⟨h_inv, hh_inv⟩ := (localDiffeoAt_diskInTorus y).inverseGerms
      have hld_g : LocalDiffeoAt (h_inv ∘ torusParam) u :=
        (localDiffeoAt_torusParam u).join (hyEq ▸ hh_inv.flip.localDiffeoAt)
      obtain ⟨hg_cd, hg_bij⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 hld_g
      have hg_u : (h_inv ∘ torusParam) u = y := by
        change h_inv (torusParam u) = y; rw [← hyEq]; exact hh_inv.toLeftInverseGerm.leftInverse_apply
      have hdisk_g : ∀ᶠ u' in 𝓝 u, diskInTorus ((h_inv ∘ torusParam) u') = torusParam u' ∧
          8 / 15 < ‖(h_inv ∘ torusParam) u'‖ ∧ ‖(h_inv ∘ torusParam) u'‖ < 2 := by
        have h1 : ∀ᶠ u' in 𝓝 u, diskInTorus (h_inv (torusParam u')) = torusParam u' :=
          (continuous_torusParam.continuousAt).eventually (hyEq ▸ hh_inv.rightInverseNear)
        have h2 : ∀ᶠ u' in 𝓝 u, 8 / 15 < ‖(h_inv ∘ torusParam) u'‖ ∧ ‖(h_inv ∘ torusParam) u'‖ < 2 :=
          ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
            (by rw [hg_u]; exact ⟨hy1, hy2⟩) |> (hg_cd.continuousAt).eventually
        filter_upwards [h1, h2] with u' ha hb; exact ⟨ha, hb.1, hb.2⟩
      let B_j : Euc4 → Euc4 := fun q =>
        euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion ((h_inv ∘ torusParam) (oaiEuc4ToComplex_A9 q).1)),
          N_in (oaiEuc4ToComplex_A9 q).2)
      have hev : ((Ψ ∘ Prod.map (C.torusInclusion (p_site j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
          =ᶠ[𝓝 (oaiComplexToEuc4_A9 (u, w))] (F_j j ∘ B_j) := by
        have h_nhds : ∀ᶠ q in 𝓝 (oaiComplexToEuc4_A9 (u, w)),
            (diskInTorus ((h_inv ∘ torusParam) (oaiEuc4ToComplex_A9 q).1) = torusParam (oaiEuc4ToComplex_A9 q).1 ∧
              8 / 15 < ‖(h_inv ∘ torusParam) (oaiEuc4ToComplex_A9 q).1‖ ∧
              ‖(h_inv ∘ torusParam) (oaiEuc4ToComplex_A9 q).1‖ < 2) ∧
            torusParam (oaiEuc4ToComplex_A9 q).1 ∈ O_tor := by
          have hc1 : ContinuousAt (fun q : Euc4 => (oaiEuc4ToComplex_A9 q).1) (oaiComplexToEuc4_A9 (u, w)) :=
            continuous_fst.continuousAt.comp oaiEuc4ToComplex_A9.continuous.continuousAt
          have hc2 : ContinuousAt (fun q : Euc4 => torusParam (oaiEuc4ToComplex_A9 q).1) (oaiComplexToEuc4_A9 (u, w)) :=
            continuous_torusParam.continuousAt.comp hc1
          have hdg_ev : ∀ᶠ u' in 𝓝 (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (u, w))).1,
              diskInTorus ((h_inv ∘ torusParam) u') = torusParam u' ∧
                8 / 15 < ‖(h_inv ∘ torusParam) u'‖ ∧ ‖(h_inv ∘ torusParam) u'‖ < 2 := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hdisk_g
          have hqO_ev : torusParam (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (u, w))).1 ∈ O_tor := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hqO
          filter_upwards [hc1.eventually hdg_ev, hc2.eventually (hOtor_open.mem_nhds hqO_ev)] with q h1 h2
          exact ⟨h1, h2⟩
        filter_upwards [h_nhds] with q ⟨⟨hdq, h1, h2⟩, hqO'⟩
        change Ψ (C.torusInclusion (p_site j) (torusParam (oaiEuc4ToComplex_A9 q).1), (oaiEuc4ToComplex_A9 q).2) = _
        rw [hΨ_on_tor j _ hqO' _, ← hdq, hΨtor_near j _ _ h1 h2]; rfl
      have hBj_mem : B_j (oaiComplexToEuc4_A9 (u, w)) ∈ W_j j := by
        refine hK_Wj j ?_; dsimp only [B_j]; rw [ContinuousLinearEquiv.apply_symm_apply, hg_u]
        have hypos : 0 < ‖y‖ := by linarith
        exact ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion, le_inv_comm₀ (by norm_num) hypos]; linarith,
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion, inv_le_comm₀ hypos (by norm_num)]; linarith,
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hNin_le1 w hwRv⟩
      have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      let f1_loc : Euc2 → Euc2 := fun v => oaiEuc2Iso.symm (sphereInversion ((h_inv ∘ torusParam) (oaiEuc2Iso v)))
      have hf1_cd : ContDiffAt ℝ ∞ f1_loc (oaiEuc2Iso.symm u) := by
        have h1 : ContDiffAt ℝ ∞ (h_inv ∘ torusParam) (oaiEuc2Iso.toContinuousLinearEquiv (oaiEuc2Iso.symm u)) := by
          change ContDiffAt ℝ ∞ (h_inv ∘ torusParam) (oaiEuc2Iso (oaiEuc2Iso.symm u))
          rw [LinearIsometryEquiv.apply_symm_apply]; exact hg_cd
        have h12 : ContDiffAt ℝ ∞ ((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv) (oaiEuc2Iso.symm u) :=
          h1.comp (oaiEuc2Iso.symm u) oaiEuc2Iso.toContinuousLinearEquiv.contDiff.contDiffAt
        have h2 : ContDiffAt ℝ ∞ sphereInversion (((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv) (oaiEuc2Iso.symm u)) := by
          change ContDiffAt ℝ ∞ sphereInversion ((h_inv ∘ torusParam) (oaiEuc2Iso (oaiEuc2Iso.symm u)))
          rw [LinearIsometryEquiv.apply_symm_apply, hg_u]; exact sphereInversion_contDiffAt_s1 hy_ne
        exact oaiEuc2Iso.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp (oaiEuc2Iso.symm u)
          (ContDiffAt.comp (g := sphereInversion) (oaiEuc2Iso.symm u) h2 h12)
      have hf1_bij : Function.Bijective (fderiv ℝ f1_loc (oaiEuc2Iso.symm u)) := by
        have hinv_bij : Function.Bijective (fderiv ℝ sphereInversion y) := by
          have hinv_y : sphereInversion y ≠ 0 := by
            rw [← norm_ne_zero_iff, norm_inversion]; exact inv_ne_zero (norm_ne_zero_iff.mpr hy_ne)
          have hd1 := (sphereInversion_contDiffAt_s1 hy_ne).differentiableAt (by simp)
          have hd2 := (sphereInversion_contDiffAt_s1 hinv_y).differentiableAt (by simp)
          have hinv_eq : (sphereInversion ∘ sphereInversion) =ᶠ[𝓝 y] id :=
            Eventually.of_forall fun q => inversion_inversion q
          have hfd := hinv_eq.fderiv_eq (𝕜 := ℝ)
          rw [fderiv_comp y hd2 hd1, fderiv_id] at hfd
          have hi : Function.Injective (fderiv ℝ sphereInversion y) := fun a b hab => by
            have ha (x : ℂ) : fderiv ℝ sphereInversion (sphereInversion y) (fderiv ℝ sphereInversion y x) = x :=
              congrArg (fun L : ℂ →L[ℝ] ℂ => L x) hfd
            rw [← ha a, ← ha b, hab]
          exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
        have hd1 := oaiEuc2Iso.toContinuousLinearEquiv.differentiableAt (x := oaiEuc2Iso.symm u)
        have hd2 : DifferentiableAt ℝ (h_inv ∘ torusParam) (oaiEuc2Iso.toContinuousLinearEquiv (oaiEuc2Iso.symm u)) := by
          change DifferentiableAt ℝ (h_inv ∘ torusParam) (oaiEuc2Iso (oaiEuc2Iso.symm u))
          rw [LinearIsometryEquiv.apply_symm_apply]; exact hg_cd.differentiableAt (by simp)
        have h12 : DifferentiableAt ℝ ((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv) (oaiEuc2Iso.symm u) :=
          hd2.comp (oaiEuc2Iso.symm u) hd1
        have hd3 : DifferentiableAt ℝ sphereInversion (((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv) (oaiEuc2Iso.symm u)) := by
          change DifferentiableAt ℝ sphereInversion ((h_inv ∘ torusParam) (oaiEuc2Iso (oaiEuc2Iso.symm u)))
          rw [LinearIsometryEquiv.apply_symm_apply, hg_u]; exact (sphereInversion_contDiffAt_s1 hy_ne).differentiableAt (by simp)
        have h123 := DifferentiableAt.comp (g := sphereInversion) (oaiEuc2Iso.symm u) hd3 h12
        have hd4 := oaiEuc2Iso.symm.toContinuousLinearEquiv.differentiableAt
          (x := (sphereInversion ∘ ((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv)) (oaiEuc2Iso.symm u))
        change Function.Bijective (fderiv ℝ ((⇑oaiEuc2Iso.symm.toContinuousLinearEquiv) ∘
          (sphereInversion ∘ ((h_inv ∘ torusParam) ∘ (⇑oaiEuc2Iso.toContinuousLinearEquiv)))) (oaiEuc2Iso.symm u))
        rw [fderiv_comp (oaiEuc2Iso.symm u) hd4 h123,
          fderiv_comp (g := sphereInversion) (oaiEuc2Iso.symm u) hd3 h12,
          fderiv_comp (oaiEuc2Iso.symm u) hd2 hd1,
          oaiEuc2Iso.toContinuousLinearEquiv.hasFDerivAt.fderiv,
          oaiEuc2Iso.symm.toContinuousLinearEquiv.hasFDerivAt.fderiv]
        have hb2 : Function.Bijective (fderiv ℝ (h_inv ∘ torusParam) (oaiEuc2Iso.toContinuousLinearEquiv (oaiEuc2Iso.symm u))) := by
          change Function.Bijective (fderiv ℝ (h_inv ∘ torusParam) (oaiEuc2Iso (oaiEuc2Iso.symm u)))
          rw [LinearIsometryEquiv.apply_symm_apply]; exact hg_bij
        have hb3 : Function.Bijective (fderiv ℝ sphereInversion (((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv) (oaiEuc2Iso.symm u))) := by
          change Function.Bijective (fderiv ℝ sphereInversion ((h_inv ∘ torusParam) (oaiEuc2Iso (oaiEuc2Iso.symm u))))
          rw [LinearIsometryEquiv.apply_symm_apply, hg_u]; exact hinv_bij
        exact ((oaiEuc2Iso.symm.toContinuousLinearEquiv.bijective.comp hb3).comp hb2).comp
          oaiEuc2Iso.toContinuousLinearEquiv.bijective
      have hfst_pt : euc4FstCLM (oaiComplexToEuc4_A9 (u, w)) = oaiEuc2Iso.symm u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (oaiEuc2Iso.symm u, oaiEuc2Iso.symm w))).1 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hBj_cd : ContDiffAt ℝ ∞ B_j (oaiComplexToEuc4_A9 (u, w)) := by
        have h1 : ContDiffAt ℝ ∞ (fun q : Euc4 => f1_loc (euc4ToEuc2Prod q).1) (oaiComplexToEuc4_A9 (u, w)) := by
          have ha : ContDiffAt ℝ ∞ f1_loc (euc4FstCLM (oaiComplexToEuc4_A9 (u, w))) := by rw [hfst_pt]; exact hf1_cd
          exact ha.comp (oaiComplexToEuc4_A9 (u, w)) euc4FstCLM.contDiff.contDiffAt
        have h2 : ContDiffAt ℝ ∞ (fun q : Euc4 => N_in (oaiEuc4ToComplex_A9 q).2) (oaiComplexToEuc4_A9 (u, w)) := by
          have hN0 : ContDiffAt ℝ ∞ N_in (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (u, w))).2 := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hNin_cd.contDiffAt (isOpen_ball.mem_nhds hwRv)
          exact hN0.comp (oaiComplexToEuc4_A9 (u, w))
            ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp oaiEuc4ToComplex_A9.toContinuousLinearMap).contDiff.contDiffAt
        exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (oaiComplexToEuc4_A9 (u, w)) (h1.prodMk h2)
      have hBj_bij : Function.Bijective (fderiv ℝ B_j (oaiComplexToEuc4_A9 (u, w))) := by
        have h1_d : HasFDerivAt (fun q : Euc4 => f1_loc (euc4ToEuc2Prod q).1)
            ((fderiv ℝ f1_loc (oaiEuc2Iso.symm u)).comp euc4FstCLM) (oaiComplexToEuc4_A9 (u, w)) := by
          have ha : HasFDerivAt f1_loc (fderiv ℝ f1_loc (oaiEuc2Iso.symm u)) (euc4FstCLM (oaiComplexToEuc4_A9 (u, w))) := by
            rw [hfst_pt]; exact (hf1_cd.differentiableAt (by simp)).hasFDerivAt
          exact ha.comp (oaiComplexToEuc4_A9 (u, w)) euc4FstCLM.hasFDerivAt
        have h2_d : HasFDerivAt (fun q : Euc4 => N_in (oaiEuc2Iso (euc4ToEuc2Prod q).2))
            ((fderiv ℝ N_in w).comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM))
            (oaiComplexToEuc4_A9 (u, w)) := by
          have ha := oaiEuc2Iso.toContinuousLinearEquiv.hasFDerivAt.comp (oaiComplexToEuc4_A9 (u, w)) euc4SndCLM.hasFDerivAt
          have hb : HasFDerivAt N_in (fderiv ℝ N_in w) (oaiEuc2Iso (euc4ToEuc2Prod (oaiComplexToEuc4_A9 (u, w))).2) := by
            simpa using ((hNin_cd.contDiffAt (isOpen_ball.mem_nhds hwRv)).differentiableAt (by simp)).hasFDerivAt
          exact hb.comp (oaiComplexToEuc4_A9 (u, w)) ha
        have hfd : fderiv ℝ B_j (oaiComplexToEuc4_A9 (u, w)) =
            euc2ProdToEuc4CLM.comp (((fderiv ℝ f1_loc (oaiEuc2Iso.symm u)).comp euc4FstCLM).prod
              ((fderiv ℝ N_in w).comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM))) :=
          (euc2ProdToEuc4CLM.hasFDerivAt.comp _ (h1_d.prodMk h2_d)).fderiv
        rw [hfd]
        exact prod_euc4_bij_s1 (fun a b hab => hf1_bij.1 hab) (hNin_bij w hwRv).1
      have hcd_res : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_j j ∘ B_j) (oaiComplexToEuc4_A9 (u, w)) :=
        ((hFj_cd j).contMDiffAt ((hWj_o j).mem_nhds hBj_mem)).comp _ hBj_cd.contMDiffAt
      refine ⟨hcd_res.congr_of_eventuallyEq hev, ?_⟩
      have hval_eq : Ψ (C.torusInclusion (p_site j) (torusParam u), w) = F_j j (B_j (oaiComplexToEuc4_A9 (u, w))) := by
        simpa using hev.self_of_nhds
      have hev_c : (chartAt Euc4 (Ψ (C.torusInclusion (p_site j) (torusParam u), w)) ∘
          ((Ψ ∘ Prod.map (C.torusInclusion (p_site j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9))
          =ᶠ[𝓝 (oaiComplexToEuc4_A9 (u, w))]
          ((chartAt Euc4 (F_j j (B_j (oaiComplexToEuc4_A9 (u, w)))) ∘ F_j j) ∘ B_j) := by
        rw [hval_eq]; exact hev.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]
      have hd1 := hBj_cd.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (chartAt Euc4 (F_j j (B_j (oaiComplexToEuc4_A9 (u, w)))) ∘ F_j j) (B_j (oaiComplexToEuc4_A9 (u, w))) :=
        ((((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_j j (B_j (oaiComplexToEuc4_A9 (u, w))))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _
          ((hFj_cd j).contMDiffAt ((hWj_o j).mem_nhds hBj_mem))).mdifferentiableAt (by simp)).differentiableAt
      rw [fderiv_comp _ hd2 hd1]
      exact (hFj_bij j _ hBj_mem).comp hBj_bij
    · have hnot_ball2 : torusParam u ∉ diskInTorus '' ball 0 2 := by
        rintro ⟨y, hy2, hyEq⟩
        exact hnear ⟨y, (hOtor_diskInTorus ((mem_ball_zero_iff.mp hy2).le)).mp (hyEq.symm ▸ hqO), mem_ball_zero_iff.mp hy2, hyEq⟩
      have hnot_closed : torusParam u ∉ diskInTorus '' closedDisk (1 / (1 - 2 * δ_seam j)) := by
        rintro ⟨y, hy, hyEq⟩
        have hlt2 : 1 / (1 - 2 * δ_seam j) < 2 := by rw [div_lt_iff₀ (by linarith [hδlo j])]; linarith [hδlo j]
        exact hnot_ball2 ⟨y, mem_ball_zero_iff.mpr ((closedDisk_mem.mp hy).trans_lt hlt2), hyEq⟩
      have hO_away_open : IsOpen (O_tor ∩ (diskInTorus '' closedDisk (1 / (1 - 2 * δ_seam j)))ᶜ) :=
        hOtor_open.inter ((isCompact_closedDisk _).image continuous_diskInTorus).isClosed.isOpen_compl
      let T_std : Euc4 → Euc4 := fun q =>
        let p := torusBridgeSigned_A9 (oriPos j) (torusParam (euc2ToComplex_A9 (euc4ToEuc2Prod q).1))
        torusThickMap p.1.1 p.2.1 (euc4ToEuc2Prod q).2
      let M_in : Euc4 → Euc4 := fun q =>
        euc2ProdToEuc4 (euc2ToComplex_A9.symm (oaiEuc4ToComplex_A9 q).1, N_in (oaiEuc4ToComplex_A9 q).2)
      have hev : ((Ψ ∘ Prod.map (C.torusInclusion (p_site j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
          =ᶠ[𝓝 (oaiComplexToEuc4_A9 (u, w))] (S.torusMap j ∘ (T_std ∘ M_in)) := by
        let O_q : Set Euc4 := oaiEuc4ToComplex_A9 ⁻¹'
          ((torusParam ⁻¹' (O_tor ∩ (diskInTorus '' closedDisk (1 / (1 - 2 * δ_seam j)))ᶜ)) ×ˢ ball 0 R_fin)
        have hOq_open : IsOpen O_q := oaiEuc4ToComplex_A9.continuous.isOpen_preimage _
          ((continuous_torusParam.isOpen_preimage _ hO_away_open).prod isOpen_ball)
        have hp_Oq : oaiComplexToEuc4_A9 (u, w) ∈ O_q := by
          simp only [O_q, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]; exact ⟨⟨hqO, hnot_closed⟩, hwR⟩
        filter_upwards [hOq_open.mem_nhds hp_Oq] with q ⟨⟨hqO', hqNot⟩, hqwR⟩
        change Ψ (C.torusInclusion (p_site j) (torusParam (oaiEuc4ToComplex_A9 q).1), (oaiEuc4ToComplex_A9 q).2) = _
        rw [hΨ_on_tor j _ hqO' _]
        by_cases h1 : ∃ y : ℂ, 8 / 15 < ‖y‖ ∧ ‖y‖ < 2 ∧ diskInTorus y = torusParam (oaiEuc4ToComplex_A9 q).1
        · obtain ⟨y, hy1, hy2, hyEq⟩ := h1
          have hy_ge : 1 / (1 - 2 * δ_seam j) ≤ ‖y‖ := by
            by_contra hlt; push Not at hlt; exact hqNot ⟨y, closedDisk_mem.mpr hlt.le, hyEq⟩
          rw [← hyEq, hΨtor_near j y _ hy1 hy2, hΨtor_overlap j y _ (Metric.ball_subset_ball hRfin_le_half hqwR) hy_ge hy2.le]
          simp [T_std, M_in, euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.apply_symm_apply, hyEq]
        · have hnot2 : torusParam (oaiEuc4ToComplex_A9 q).1 ∉ diskInTorus '' ball 0 2 := by
            rintro ⟨y, hy2, hyEq⟩
            exact h1 ⟨y, (hOtor_diskInTorus (mem_ball_zero_iff.mp hy2).le).mp (hyEq.symm ▸ hqO'), mem_ball_zero_iff.mp hy2, hyEq⟩
          rw [hΨtor_far j _ _ hqO' hnot2]
          simp [T_std, M_in, euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.apply_symm_apply]
      have hMin_norm : ‖(euc4ToEuc2Prod (M_in (oaiComplexToEuc4_A9 (u, w)))).2‖ < 3 / 2 := by
        simp only [M_in, ContinuousLinearEquiv.apply_symm_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        linarith [hNin_le1 w hwRv]
      have hT_mem : T_std (M_in (oaiComplexToEuc4_A9 (u, w))) ∈ modelPuncturedTorus4D := by
        have hp_tor : torusParam u ∈ puncturedTorus := by
          rintro ⟨y, hy1, hyEq⟩; exact hnot_ball2 ⟨y, Metric.ball_subset_ball one_le_two hy1, hyEq⟩
        refine ⟨(torusBridgeSigned_A9 (oriPos j) (torusParam u), ⟨N_in w, mem_closedBall_zero_iff.mpr (hNin_le1 w hwRv)⟩),
          ⟨(torusBridgeSigned_A9_mem_puncturedTorus_iff (oriPos j) _).mp hp_tor, mem_univ _⟩, ?_⟩
        simp [T_std, M_in, euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.apply_symm_apply]
      obtain ⟨hT_cd, hT_bij⟩ := torusBridgeSigned_torusThickMap_regular_A9 (oriPos j)
      have hMin_cd : ContDiffAt ℝ ∞ M_in (oaiComplexToEuc4_A9 (u, w)) := by
        have h1 : ContDiff ℝ ∞ (fun q : Euc4 => euc2ToComplex_A9.symm (oaiEuc4ToComplex_A9 q).1) :=
          euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.comp
            ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp oaiEuc4ToComplex_A9.toContinuousLinearMap).contDiff
        have h2 : ContDiffAt ℝ ∞ (fun q : Euc4 => N_in (oaiEuc4ToComplex_A9 q).2) (oaiComplexToEuc4_A9 (u, w)) := by
          have hN0 : ContDiffAt ℝ ∞ N_in (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (u, w))).2 := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hNin_cd.contDiffAt (isOpen_ball.mem_nhds hwRv)
          exact hN0.comp (oaiComplexToEuc4_A9 (u, w))
            ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp oaiEuc4ToComplex_A9.toContinuousLinearMap).contDiff.contDiffAt
        exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (oaiComplexToEuc4_A9 (u, w)) (h1.contDiffAt.prodMk h2)
      have hMin_bij : Function.Bijective (fderiv ℝ M_in (oaiComplexToEuc4_A9 (u, w))) := by
        let L1 : Euc4 →L[ℝ] Euc2 :=
          euc2ToComplex_A9.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4FstCLM)
        have h2_d : HasFDerivAt (fun q : Euc4 => N_in (oaiEuc4ToComplex_A9 q).2)
            ((fderiv ℝ N_in w).comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM))
            (oaiComplexToEuc4_A9 (u, w)) := by
          have ha := oaiEuc2Iso.toContinuousLinearEquiv.hasFDerivAt.comp (oaiComplexToEuc4_A9 (u, w)) euc4SndCLM.hasFDerivAt
          have hb : HasFDerivAt N_in (fderiv ℝ N_in w) (oaiEuc2Iso (euc4ToEuc2Prod (oaiComplexToEuc4_A9 (u, w))).2) := by
            simpa using ((hNin_cd.contDiffAt (isOpen_ball.mem_nhds hwRv)).differentiableAt (by simp)).hasFDerivAt
          exact hb.comp (oaiComplexToEuc4_A9 (u, w)) ha
        have hfd : fderiv ℝ M_in (oaiComplexToEuc4_A9 (u, w)) =
            euc2ProdToEuc4CLM.comp (L1.prod ((fderiv ℝ N_in w).comp
              (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM))) :=
          (euc2ProdToEuc4CLM.hasFDerivAt.comp _ (L1.hasFDerivAt.prodMk h2_d)).fderiv
        rw [hfd]
        exact prod_euc4_bij_s1
          (fun a b hab => oaiEuc2Iso.injective (euc2ToComplex_A9.symm.injective hab))
          (hNin_bij w hwRv).1
      have hTM_cd : ContDiffAt ℝ ∞ (T_std ∘ M_in) (oaiComplexToEuc4_A9 (u, w)) :=
        (hT_cd.contDiffAt ((isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const).mem_nhds hMin_norm)).comp
          (oaiComplexToEuc4_A9 (u, w)) hMin_cd
      have hcd_res : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S.torusMap j ∘ (T_std ∘ M_in)) (oaiComplexToEuc4_A9 (u, w)) :=
        ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (S.torus_subset_dom j hT_mem))).comp
          (oaiComplexToEuc4_A9 (u, w)) hTM_cd.contMDiffAt
      refine ⟨hcd_res.congr_of_eventuallyEq hev, ?_⟩
      have hval_eq : Ψ (C.torusInclusion (p_site j) (torusParam u), w) = S.torusMap j (T_std (M_in (oaiComplexToEuc4_A9 (u, w)))) := by
        simpa using hev.self_of_nhds
      have hev_c : (chartAt Euc4 (Ψ (C.torusInclusion (p_site j) (torusParam u), w)) ∘
          ((Ψ ∘ Prod.map (C.torusInclusion (p_site j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9))
          =ᶠ[𝓝 (oaiComplexToEuc4_A9 (u, w))]
          ((chartAt Euc4 (S.torusMap j (T_std (M_in (oaiComplexToEuc4_A9 (u, w))))) ∘ S.torusMap j) ∘ (T_std ∘ M_in)) := by
        rw [hval_eq]; exact hev.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]
      have hd1 := hMin_cd.differentiableAt (by simp)
      have hd2 := (hT_cd.contDiffAt ((isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const).mem_nhds hMin_norm)).differentiableAt (by simp)
      have hd3 : DifferentiableAt ℝ (chartAt Euc4 (S.torusMap j (T_std (M_in (oaiComplexToEuc4_A9 (u, w))))) ∘ S.torusMap j)
          (T_std (M_in (oaiComplexToEuc4_A9 (u, w)))) :=
        ((((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S.torusMap j (T_std (M_in (oaiComplexToEuc4_A9 (u, w)))))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _
          ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (S.torus_subset_dom j hT_mem)))).mdifferentiableAt (by simp)).differentiableAt
      rw [fderiv_comp (oaiComplexToEuc4_A9 (u, w)) hd3 (hd2.comp (oaiComplexToEuc4_A9 (u, w)) hd1),
        fderiv_comp (oaiComplexToEuc4_A9 (u, w)) hd2 hd1]
      exact ((S.bij_fderiv_torusMap j _ (S.torus_subset_dom j hT_mem)).comp (hT_bij _ hMin_norm)).comp hMin_bij
  exact ⟨{
    ψ := ψ, hψ_fix := hψ_fix, hψ_map := hψ_map, hψ_unit := hψ_unit, hψ_punc := hψ_punc, hψ_158 := hψ_158,
    oriPos := oriPos, H_pos := H_pos, δ_seam := δ_seam, ε_hi := ε_hi, W_j := W_j, F_j := F_j,
    hδ0 := hδ0, hδlo := hδlt4, hεhi := hεhi, hK_Wj := hK_Wj, hFj_inj := hFj_inj,
    hFj_in := hFj_in, hFj_out := fun j z hz h1 => by simpa using hFj_out j z hz h1,
    hFj_core := hFj_core, hFj_out_base := fun j z h1 h2 h3 => by simpa using hFj_out_base j z h1 h2 h3,
    O_base := O_base, O_tor := O_tor, R_fin := R_fin, hRfin_pos := hRfin_pos, hRfin_le_half := hRfin_le_half,
    hOb_open := hOb_open, hOtor_open := hOtor_open, hK_Ob := hK_Ob, hOb_sub := hOb_sub,
    hPtor_Otor := hPtor_Otor, hOtor_chart := hOtor_chart, hOtor_diskInTorus := hOtor_diskInTorus,
    Ψ := Ψ, Ψ_base := Ψ_base, Ψ_tor := Ψ_tor,
    hΨ_on_base := hΨ_on_base, hΨ_on_tor := hΨ_on_tor,
    hΨbase_near := hΨbase_near, hΨbase_far := hΨbase_far,
    hΨtor_near := hΨtor_near, hΨtor_far := hΨtor_far, hΨtor_overlap := hΨtor_overlap,
    hKbase_mem := hKbase_mem, hbase_reg := hbase_reg, htor_reg := htor_reg }⟩

end Stage1CoreRaw

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_stage1CoreRaw_step2
