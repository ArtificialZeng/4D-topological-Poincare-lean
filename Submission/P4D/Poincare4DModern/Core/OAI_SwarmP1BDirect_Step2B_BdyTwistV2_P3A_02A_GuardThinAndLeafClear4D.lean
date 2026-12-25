import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C1_GropeThinToSkel4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_05A_LeafCapClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1b_SurfaceCoreClear4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Auto-Chain P3A-02A:
# Guard-Set-Preserving Leaf & Stage-1 Thinning + Guard-Only Leaf-Cap Clearing
(`OAI_SwarmP1BDirect_Step2B_BdyTwistV2_P3A_02A_GuardThinAndLeafClear4D`)

Provides the exact guard-set-preserving thinning & height-2 grope decomposition engines needed to
prove `P1BStep3P181S3_S2P1_ClearOneGuardSet` (closing Prop. 18.1 Step 2 Phase A):

1. **`p3a_leafCap_thinInterior_into_open`**: thins a leaf cap `L : SmoothCap4D b_L` inside an open
   neighborhood `U_open` of `range L.disc.core ∪ L.disc.framing '' {r_L ≤ ‖p.1‖}`, producing
   `(δ_L', L')` with `range L'.disc.framing ⊆ U_open`, `L'.disc.core = L.disc.core`, and
   `L'.disc.extMap = L.disc.extMap` on an open neighborhood of `{r_L - 2 * δ_L' ≤ ‖u‖}` (preserving
   all collar injectivity/regularity/disjointness hypotheses of `RouteB_05A`!).
2. **`p3a_clear_height2Grope_all_leafCaps_guardOnly`**: clears a generic cap `C : SmoothCap4D b_C`
   off ALL leaf-cap cores & outer collars of `G : P1BStep3OutletHeight2Grope` inside `Ω_G \ K_prot`
   assuming ONLY `p1bStep3_height2Grope_guardSet G r_L ⊆ Ω_G \ K_prot` (NO full-carrier assumption!).
3. **`p3a_surfaceStage_thinOuterCollar_into_open`**: contracts `S : SmoothModelSurfaceStage4D b`
   strictly on `{3/4 ≤ ‖u‖ ≤ 3/4 + δ_u}` so `S'.toThickened.thickening ⊆ U_open` while preserving
   `genus`, `torusMap`, `basisA`, `basisB`, `coreSurface`, and `baseMap` on `{‖u‖ ≤ 3/4}` **EXACTLY**!
4. **Height-2 grope structural disjointness lemmas** (`p3a_height2_leaf_inter_child`,
   `p3a_height2_children_pw_disjoint`, `p3a_height2_child_inter_stage1`,
   `p3a_height2_leaf_disj_stage1`, `p3a_stage_basis_disj_baseMap`) for Stage-2 & Stage-1 clearing!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D
open private isOpen_image_of_immersion_tb isCompact_modelPuncturedTorus4D_tb
  isOpen_modelPuncturedTorus4DInt_tb from Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ThinBodyModel4D
open private ft03c1_euc2_norm_sq ft03c1_euc2_coord_le ft03c1_euc4_sub_norm_sq
  from Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C1_GropeThinToSkel4D
open private ft03c2b1b_basis_disj_coreSurface ft03c2b1b_basis_disj_torusInt
  from Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1b_SurfaceCoreClear4D
open private ft03c2_norm_torusAntiE0 ft03c2_norm_torusBaseE0
  from Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2a_RadialExpelAndOpenEmb4D

section GuardThinAndLeafClear

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Leaf-Cap Interior Normal Thinning Preserving `(r_L, δ_L')` -/

set_option maxHeartbeats 1600000 in
/-- **Collar-Preserving Leaf-Cap Interior Thinning (`p3a_leafCap_thinInterior_into_open`)**:
Given `L : SmoothCap4D b_L`, embedded collar radii `(r_L, δ_L)` from `p1bStep3_gropeLeafCollarRadius`,
and any open `U_open` containing `range L.disc.core ∪ L.disc.framing '' {r_L ≤ ‖p.1‖}`, produces
`δ_L' ∈ (0, δ_L / 4]` and `L' : SmoothCap4D b_L` such that:
- `range L'.disc.framing ⊆ U_open` and `range L'.disc.framing ⊆ range L.disc.framing`,
- `discCoreMap4D L'.disc = discCoreMap4D L.disc` and `L'.disc.core = L.disc.core`,
- `L'.disc.framing '' {r_L ≤ ‖p.1‖} = L.disc.framing '' {r_L ≤ ‖p.1‖}`,
- ALL collar hypotheses (`hCol_bij`, `hCol_inj`, `hCol_disj_in`) hold for `(L', r_L, δ_L')`! -/
theorem p3a_leafCap_thinInterior_into_open
    {K_obs : Set M} {b_L : FramedDiskBoundary M K_obs}
    (L : SmoothCap4D b_L)
    {r_L δ_L : ℝ}
    (hrL_lo : 1 / 2 < r_L) (hrL_lt1 : r_L < 1)
    (hδL_pos : 0 < δ_L) (hδL_small : 2 * δ_L < r_L - 1 / 2)
    (hCol_bij : ∀ z : Euc4, r_L - 2 * δ_L ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (L.disc.extMap z) ∘ L.disc.extMap) z))
    (hCol_inj : InjOn L.disc.extMap
      {z : Euc4 | r_L - 2 * δ_L ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L})
    (hCol_disj_in : Disjoint
      (L.disc.extMap '' {z : Euc4 | r_L - δ_L ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L})
      (L.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L - δ_L}))
    {U_open : Set M} (hU_open : IsOpen U_open)
    (hCore_U : range L.disc.core ⊆ U_open)
    (hCol_U : L.disc.framing '' {p : StandardHandle | r_L ≤ ‖(p.1 : Euc2)‖} ⊆ U_open) :
    ∃ (δ_L' : ℝ) (L' : SmoothCap4D b_L),
      0 < δ_L' ∧ δ_L' ≤ δ_L / 4 ∧ 2 * δ_L' < r_L - 1 / 2 ∧
      range L'.disc.framing ⊆ U_open ∧
      range L'.disc.framing ⊆ range L.disc.framing ∧
      discCoreMap4D L'.disc = discCoreMap4D L.disc ∧
      (∀ u : ClosedD2, L'.disc.core u = L.disc.core u) ∧
      L'.disc.framing '' {p : StandardHandle | r_L ≤ ‖(p.1 : Euc2)‖} =
        L.disc.framing '' {p : StandardHandle | r_L ≤ ‖(p.1 : Euc2)‖} ∧
      (∀ z : Euc4, r_L - 2 * δ_L' ≤ ‖(euc4ToEuc2Prod z).1‖ →
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L' → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L' →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (L'.disc.extMap z) ∘ L'.disc.extMap) z)) ∧
      InjOn L'.disc.extMap
        {z : Euc4 | r_L - 2 * δ_L' ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L' ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L'} ∧
      Disjoint
        (L'.disc.extMap '' {z : Euc4 | r_L - δ_L' ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L' ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L'})
        (L'.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L - δ_L'}) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  -- Step 1: Compactness around `{r_L ≤ ‖p.1‖}` gives `η_col > 0` with `thickening η_col K_col ⊆ L⁻¹(U_open)`.
  let K_col : Set Euc4 := handleToEuc4 '' {p : StandardHandle | r_L ≤ ‖(p.1 : Euc2)‖}
  have hKcol_cpt : IsCompact K_col :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
      isEmbedding_handleToEuc4.continuous
  have hKcol_pre : K_col ⊆ L.disc.extMap ⁻¹' U_open := by
    rintro _ ⟨p, hp, rfl⟩
    change L.disc.extMap (handleToEuc4 p) ∈ U_open
    rw [L.disc.extMap_eq]; exact hCol_U ⟨p, hp, rfl⟩
  obtain ⟨η_col, hηcol0, hηcol_sub⟩ :=
    hKcol_cpt.exists_thickening_subset_open (hU_open.preimage L.disc.contMDiff_extMap.continuous) hKcol_pre
  -- Step 2: Compactness around `{v = 0}` gives `r₀ > 0` with `thickening r₀ K₀ ⊆ L⁻¹(U_open)`.
  let K₀ : Set Euc4 := handleToEuc4 '' {p : StandardHandle | (p.2 : Euc2) = 0}
  have hK₀_cpt : IsCompact K₀ :=
    (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact.image
      isEmbedding_handleToEuc4.continuous
  have hK₀_pre : K₀ ⊆ L.disc.extMap ⁻¹' U_open := by
    rintro _ ⟨p, hp0, rfl⟩
    change L.disc.extMap (handleToEuc4 p) ∈ U_open
    rw [L.disc.extMap_eq]
    exact hCore_U ⟨p.1, congrArg L.disc.framing (Prod.ext rfl (Subtype.ext hp0.symm))⟩
  obtain ⟨r₀, hr₀0, hr₀_sub⟩ :=
    hK₀_cpt.exists_thickening_subset_open (hU_open.preimage L.disc.contMDiff_extMap.continuous) hK₀_pre
  -- Step 3: Set `δ_L' := min (δ_L / 4) (η_col / 16)`, transition window `[r_lo, r_hi] = [r_L - 8*δ_L', r_L - 4*δ_L']`.
  let δ_L' : ℝ := min (δ_L / 4) (η_col / 16)
  have hδ'0 : 0 < δ_L' := lt_min (by positivity) (by positivity)
  have hδ'_le : δ_L' ≤ δ_L / 4 := min_le_left _ _
  have hδ'_η : 8 * δ_L' ≤ η_col / 2 := by have := min_le_right (δ_L / 4) (η_col / 16); linarith
  have hδ'_small : 2 * δ_L' < r_L - 1 / 2 := by linarith
  let r_lo : ℝ := r_L - 8 * δ_L'
  let r_hi : ℝ := r_L - 4 * δ_L'
  have hrlo_gt_half : 1 / 2 < r_lo := by dsimp [r_lo]; linarith
  have hrlo_lt_rhi : r_lo < r_hi := by dsimp [r_lo, r_hi]; linarith
  have hden : 0 < r_hi ^ 2 - r_lo ^ 2 := by nlinarith
  let ρ : ℝ := min 1 (r₀ / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (half_pos hr₀0)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let lam : Euc2 → ℝ := fun u =>
    ρ + (1 - ρ) * Real.smoothTransition (((u 0) ^ 2 + (u 1) ^ 2 - r_lo ^ 2) / (r_hi ^ 2 - r_lo ^ 2))
  have hlam_cd : ContDiff ℝ ∞ lam :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).sub contDiff_const).div_const _)))
  have hlam_bnd (u : Euc2) : ρ ≤ lam u ∧ lam u ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg (((u 0) ^ 2 + (u 1) ^ 2 - r_lo ^ 2) / (r_hi ^ 2 - r_lo ^ 2))
    have h1 := Real.smoothTransition.le_one (((u 0) ^ 2 + (u 1) ^ 2 - r_lo ^ 2) / (r_hi ^ 2 - r_lo ^ 2))
    dsimp only [lam]; constructor <;> nlinarith
  have hlam_pos (u : Euc2) : 0 < lam u := lt_of_lt_of_le hρ0 (hlam_bnd u).1
  have hlam_rho {u : Euc2} (hu : ‖u‖ ≤ r_lo) : lam u = ρ := by
    dsimp only [lam]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by rw [← ft03c1_euc2_norm_sq u]; nlinarith [norm_nonneg u, hrlo_gt_half]) hden.le)]; ring
  have hlam_one {u : Euc2} (hu : r_hi ≤ ‖u‖) : lam u = 1 := by
    dsimp only [lam]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr
      (by rw [← ft03c1_euc2_norm_sq u]; nlinarith [norm_nonneg u, hrlo_gt_half, hrlo_lt_rhi]))]; ring
  let E : Euc4 → M := L.disc.extMap ∘ baseNormalScale4D lam
  have hE_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E :=
    L.disc.contMDiff_extMap.comp (contDiff_baseNormalScale4D hlam_cd).contMDiff
  have hE_eq_L {z : Euc4} (hz : r_hi ≤ ‖(euc4ToEuc2Prod z).1‖) : E z = L.disc.extMap z := by
    have h1 : baseNormalScale4D lam z = z := by
      rw [baseNormalScale4D, hlam_one hz, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    exact congrArg L.disc.extMap h1
  let scH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨lam p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hlam_pos _).le]
      nlinarith [(hlam_bnd p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1])⟩)
  have hE_eq (p : StandardHandle) : E (handleToEuc4 p) = L.disc.framing (scH p) := by
    rw [← L.disc.extMap_eq (scH p)]; rfl
  have hE_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p)) := by
    let q := scH p
    have hq_eq : baseNormalScale4D lam (handleToEuc4 p) = handleToEuc4 q := by
      simp [baseNormalScale4D, handleToEuc4, q, scH]
    have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (L.disc.extMap (handleToEuc4 q)) ∘ L.disc.extMap) (handleToEuc4 q) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          L.disc.contMDiff_extMap.contMDiffAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (E (handleToEuc4 p)) ∘ L.disc.extMap) ∘
      baseNormalScale4D lam) (handleToEuc4 p))
    have hEp : E (handleToEuc4 p) = L.disc.extMap (handleToEuc4 q) := congrArg L.disc.extMap hq_eq
    rw [hEp, fderiv_comp (handleToEuc4 p) (by rw [hq_eq]; exact hcd.differentiableAt (by simp))
      ((contDiff_baseNormalScale4D hlam_cd).differentiable (by simp) _), hq_eq]
    exact (L.bij_fderiv q).comp (baseNormalScale4D_bijective_fderiv hlam_cd hlam_pos _)
  let D' : CInfFramedDisc b_L := cinfFramedDisc_of_global_smooth_l4 b_L E hE_cd
    (fun p => by
      have h1 : r_hi ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ := by
        simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; dsimp [r_hi]; linarith
      rw [hE_eq_L h1, L.disc.extMap_eq, L.disc.agrees_boundary p])
    (by
      rw [disjoint_left]; rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hK
      rw [hE_eq] at hK
      exact disjoint_left.mp L.disc.disjoint_K (mem_range_self _) hK)
    hE_bij
  have hD'_open_sub : D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      L.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨scH p, hp, (hE_eq p).symm⟩
  let L' : SmoothCap4D b_L :=
    { disc := D'
      bij_fderiv := hE_bij
      open_disj_bdy := L.open_disj_bdy.mono_left hD'_open_sub }
  have hcore_map : discCoreMap4D L'.disc = discCoreMap4D L.disc := by
    funext u; change L.disc.extMap (baseNormalScale4D lam (euc2ProdToEuc4 (u, 0))) = _
    simp [baseNormalScale4D, euc4ToEuc2Prod_euc2ProdToEuc4, discCoreMap4D]
  have hcore_eq : ∀ u : ClosedD2, L'.disc.core u = L.disc.core u := fun u => by
    rw [← discCoreMap4D_eq_core L'.disc u, hcore_map, discCoreMap4D_eq_core L.disc u]
  have hFraming_U : range L'.disc.framing ⊆ U_open := by
    rintro _ ⟨p, rfl⟩
    change E (handleToEuc4 p) ∈ U_open
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ r_lo
    · let q0 : StandardHandle := (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hdist : dist (baseNormalScale4D lam (handleToEuc4 p)) (handleToEuc4 q0) < r₀ := by
        rw [dist_eq_norm]
        have hsq : ‖baseNormalScale4D lam (handleToEuc4 p) - handleToEuc4 q0‖ ^ 2 = ‖ρ • p.2.1‖ ^ 2 := by
          rw [ft03c1_euc4_sub_norm_sq]; simp [baseNormalScale4D, handleToEuc4, q0, hlam_rho hle]
        have hle_ρ : ‖ρ • p.2.1‖ ≤ r₀ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le]
          nlinarith [min_le_right (1 : ℝ) (r₀ / 2), mem_closedBall_zero_iff.mp p.2.2, hρ0]
        nlinarith [norm_nonneg (baseNormalScale4D lam (handleToEuc4 p) - handleToEuc4 q0),
          norm_nonneg (ρ • p.2.1), hr₀0]
      exact hr₀_sub (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 q0, ⟨q0, rfl, rfl⟩, hdist⟩)
    · push Not at hle
      rw [hE_eq]
      by_cases hge : r_L ≤ ‖(p.1 : Euc2)‖
      · exact hCol_U ⟨scH p, hge, rfl⟩
      · push Not at hge
        have hpu_pos : 0 < ‖(p.1 : Euc2)‖ := lt_trans (by linarith) hle
        let u' : Euc2 := (r_L / ‖(p.1 : Euc2)‖) • p.1.1
        have hu'_norm : ‖u'‖ = r_L := by
          dsimp only [u']
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hpu_pos.le),
            div_mul_cancel₀ _ hpu_pos.ne']
        let q : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr (hu'_norm.le.trans hrL_lt1.le)⟩, (scH p).2)
        have hq_mem : handleToEuc4 q ∈ K_col := ⟨q, hu'_norm.ge, rfl⟩
        have hdist : dist (handleToEuc4 (scH p)) (handleToEuc4 q) < η_col := by
          rw [dist_eq_norm]
          have hsq : ‖handleToEuc4 (scH p) - handleToEuc4 q‖ ^ 2 = ‖p.1.1 - u'‖ ^ 2 := by
            rw [ft03c1_euc4_sub_norm_sq]; simp [handleToEuc4, q, scH]
          have hsub : p.1.1 - u' = (1 - r_L / ‖(p.1 : Euc2)‖) • p.1.1 := by
            dsimp only [u']; rw [sub_smul, one_smul]
          have hnorm : ‖p.1.1 - u'‖ = r_L - ‖(p.1 : Euc2)‖ := by
            rw [hsub, norm_smul, Real.norm_eq_abs,
              abs_of_nonpos (sub_nonpos.mpr ((one_le_div hpu_pos).mpr hge.le))]
            have : -(1 - r_L / ‖(p.1 : Euc2)‖) * ‖(p.1 : Euc2)‖ = r_L - ‖(p.1 : Euc2)‖ := by
              field_simp [hpu_pos.ne']; ring
            exact this
          have hlt : ‖p.1.1 - u'‖ < η_col := by rw [hnorm]; dsimp [r_lo] at hle; linarith
          nlinarith [norm_nonneg (handleToEuc4 (scH p) - handleToEuc4 q), norm_nonneg (p.1.1 - u'), hηcol0]
        rw [← L.disc.extMap_eq]
        exact hηcol_sub (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 q, hq_mem, hdist⟩)
  have hCol_eq_set : L'.disc.framing '' {p : StandardHandle | r_L ≤ ‖(p.1 : Euc2)‖} =
      L.disc.framing '' {p : StandardHandle | r_L ≤ ‖(p.1 : Euc2)‖} := by
    ext y; constructor <;> rintro ⟨p, hp, rfl⟩
    · have h1 : r_hi ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp [r_hi]; linarith [show r_L ≤ ‖(p.1 : Euc2)‖ from hp]
      refine ⟨p, hp, ?_⟩
      change L.disc.framing p = E (handleToEuc4 p)
      rw [hE_eq_L h1, L.disc.extMap_eq]
    · have h1 : r_hi ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp [r_hi]; linarith [show r_L ≤ ‖(p.1 : Euc2)‖ from hp]
      refine ⟨p, hp, ?_⟩
      change E (handleToEuc4 p) = L.disc.framing p
      rw [hE_eq_L h1, L.disc.extMap_eq]
  refine ⟨δ_L', L', hδ'0, hδ'_le, hδ'_small, hFraming_U,
    by rintro _ ⟨p, rfl⟩; exact ⟨scH p, (hE_eq p).symm⟩,
    hcore_map, hcore_eq, hCol_eq_set, ?_, ?_, ?_⟩
  · -- `hCol_bij` on `{r_L - 2 * δ_L' ≤ ‖z₁‖ ≤ 1 + 2 * δ_L', ‖z₂‖ ≤ 1 + 2 * δ_L'}` via open neighborhood `{r_hi < ‖z₁‖}`!
    intro z h1 h2 h3
    have hz_gt : r_hi < ‖(euc4ToEuc2Prod z).1‖ := by dsimp [r_hi]; linarith
    have hE_z : E z = L.disc.extMap z := hE_eq_L hz_gt.le
    have hU_o : IsOpen {w : Euc4 | r_hi < ‖(euc4ToEuc2Prod w).1‖} :=
      isOpen_lt continuous_const euc4FstCLM.continuous.norm
    have hev : (chartAt Euc4 (E z) ∘ E) =ᶠ[𝓝 z] (chartAt Euc4 (L.disc.extMap z) ∘ L.disc.extMap) := by
      filter_upwards [hU_o.mem_nhds hz_gt] with w hw
      simp only [Function.comp_apply, hE_z, hE_eq_L hw.le]
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z)
    rw [hev.fderiv_eq]
    exact hCol_bij z (by linarith) (by linarith) (by linarith)
  · -- `hCol_inj` on `{r_L - 2 * δ_L' ≤ ‖z₁‖ ≤ 1 + 2 * δ_L', ‖z₂‖ ≤ 1 + 2 * δ_L'}`
    intro z₁ hz₁ z₂ hz₂ hEq
    have h1 : r_hi ≤ ‖(euc4ToEuc2Prod z₁).1‖ := by dsimp [r_hi]; linarith [hz₁.1]
    have h2 : r_hi ≤ ‖(euc4ToEuc2Prod z₂).1‖ := by dsimp [r_hi]; linarith [hz₂.1]
    change E z₁ = E z₂ at hEq
    rw [hE_eq_L h1, hE_eq_L h2] at hEq
    exact hCol_inj ⟨by linarith [hz₁.1], by linarith [hz₁.2.1], by linarith [hz₁.2.2]⟩
      ⟨by linarith [hz₂.1], by linarith [hz₂.2.1], by linarith [hz₂.2.2]⟩ hEq
  · -- `hCol_disj_in` on `(r_L, δ_L')` using `hCol_disj_in` (`< r_L - δ_L`) + `hCol_inj` (`r_L - δ_L ≤ ‖u‖ < r_L - δ_L'`)!
    rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨u, hu, huEq⟩
    change L'.disc.core u = E z at huEq
    have hz_hi : r_hi ≤ ‖(euc4ToEuc2Prod z).1‖ := by dsimp [r_hi]; linarith [hz.1]
    rw [hcore_eq u, hE_eq_L hz_hi] at huEq
    by_cases hlt : ‖(u : Euc2)‖ < r_L - δ_L
    · exact disjoint_left.mp hCol_disj_in
        ⟨z, ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩, rfl⟩
        ⟨u, hlt, huEq⟩
    · push Not at hlt
      let zu : Euc4 := euc2ProdToEuc4 (u.1, 0)
      have hzu_eq : L.disc.extMap zu = L.disc.extMap z :=
        (discCoreMap4D_eq_core L.disc u).trans huEq
      have hzeq := hCol_inj
        ⟨by simp [zu, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
         by simp [zu, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp u.2],
         by simp [zu, euc4ToEuc2Prod_euc2ProdToEuc4]; positivity⟩
        ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩ hzu_eq
      have hnorm : ‖(u : Euc2)‖ = ‖(euc4ToEuc2Prod z).1‖ := by
        rw [← hzeq]; simp [zu, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [show ‖(u : Euc2)‖ < r_L - δ_L' from hu, hz.1]

/-! ## Section 2 — Guard-Only Leaf-Cap Clearing for a Height-2 Grope -/

set_option maxHeartbeats 2400000 in
/-- **Guard-Only Leaf-Cap Clearing (`p3a_clear_height2Grope_all_leafCaps_guardOnly`)**:
Clears ANY generic `C : SmoothCap4D b_C` off ALL leaf-cap cores and embedded outer collars of
`G : P1BStep3OutletHeight2Grope` via a compactly supported ambient diffeomorphism inside `Ω_G \ K_prot`,
requiring ONLY that the leaf guard pieces lie inside `Ω_G \ K_prot` (NOT all of `G.grope.carrier`)! -/
theorem p3a_clear_height2Grope_all_leafCaps_guardOnly
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {g : FramedCircle} {ψ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g ψ)
    (r_L δ_L : GropeLeafCapIndex G.grope → ℝ)
    (hrL_lo : ∀ i, 1 / 2 < r_L i) (hrL_lt1 : ∀ i, r_L i < 1)
    (hδL_pos : ∀ i, 0 < δ_L i) (hδL_small : ∀ i, 2 * δ_L i < r_L i - 1 / 2)
    (hCol_bij : ∀ i (z : Euc4), r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i →
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((gropeLeafCap G.grope i).disc.extMap z) ∘
        (gropeLeafCap G.grope i).disc.extMap) z))
    (hCol_inj : ∀ i, InjOn (gropeLeafCap G.grope i).disc.extMap
      {z : Euc4 | r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i})
    (hCol_disj_in : ∀ i, Disjoint
      ((gropeLeafCap G.grope i).disc.extMap '' {z : Euc4 | r_L i - δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L i})
      ((gropeLeafCap G.grope i).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L i - δ_L i}))
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_G K_prot : Set M}
    (hΩ_open : IsOpen Ω_G) (hΩ_obs : Disjoint Ω_G K_obs) (hΩ_bdy : Disjoint Ω_G (range b_C.map))
    (hKp_cl : IsClosed K_prot)
    (hLeaves_sub : ((⋃ i : GropeLeafCapIndex G.grope, range (gropeLeafCap G.grope i).disc.core) ∪
      (⋃ i : GropeLeafCapIndex G.grope,
        (gropeLeafCap G.grope i).disc.framing '' {p : StandardHandle | r_L i ≤ ‖(p.1 : Euc2)‖})) ⊆ Ω_G \ K_prot)
    (hC_disj_Kprot : Disjoint (range C.disc.core) K_prot) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_G \ K_prot ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) K_prot ∧
      Disjoint (range C'.disc.core)
        ((⋃ i : GropeLeafCapIndex G.grope, range (gropeLeafCap G.grope i).disc.core) ∪
         (⋃ i : GropeLeafCapIndex G.grope,
            (gropeLeafCap G.grope i).disc.framing '' {p : StandardHandle | r_L i ≤ ‖(p.1 : Euc2)‖})) := by
  classical
  let _ : Finite (GropeLeafCapIndex G.grope) := p1bStep3_gropeLeafCapIndex_finite G.grope
  let _ : Fintype (GropeLeafCapIndex G.grope) := Fintype.ofFinite _
  let U_work : Set M := Ω_G \ K_prot
  have hUw_open : IsOpen U_work := hΩ_open.sdiff hKp_cl
  let leafSet (i : GropeLeafCapIndex G.grope) : Set M :=
    range (gropeLeafCap G.grope i).disc.core ∪
      (gropeLeafCap G.grope i).disc.framing '' {p : StandardHandle | r_L i ≤ ‖(p.1 : Euc2)‖}
  have hLeaf_cpt (i : GropeLeafCapIndex G.grope) : IsCompact (leafSet i) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    have : CompactSpace StandardHandle := inferInstance
    exact (isCompact_range (gropeLeafCap G.grope i).disc.core.continuous).union
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (gropeLeafCap G.grope i).disc.framing.continuous)
  have hLeaf_sub_fr (i : GropeLeafCapIndex G.grope) : leafSet i ⊆ range (gropeLeafCap G.grope i).disc.framing :=
    union_subset (fun _ ⟨u, hu⟩ => ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu⟩) (image_subset_range _ _)
  -- Thin every leaf cap `i` into `U_work = Ω_G \ K_prot` while preserving its core & outer collar!
  have hThin_ex (i : GropeLeafCapIndex G.grope) :=
    p3a_leafCap_thinInterior_into_open (gropeLeafCap G.grope i)
      (hrL_lo i) (hrL_lt1 i) (hδL_pos i) (hδL_small i) (hCol_bij i) (hCol_inj i) (hCol_disj_in i)
      hUw_open
      ((subset_iUnion (fun j => range (gropeLeafCap G.grope j).disc.core) i).trans (subset_union_left.trans hLeaves_sub))
      ((subset_iUnion (fun j => (gropeLeafCap G.grope j).disc.framing '' {p : StandardHandle | r_L j ≤ ‖(p.1 : Euc2)‖}) i).trans
        (subset_union_right.trans hLeaves_sub))
  choose δ' L' hδ'0 _ hδ'sm hL'_Uw hL'_sub _ hL'_core hL'_col hL'_bij hL'_inj hL'_disj using hThin_ex
  have hInd : ∀ s : Finset (GropeLeafCapIndex G.grope),
      ∃ (K_s : Set M) (Φ_s : SmoothDiffeo4D M) (C_s : SmoothCap4D b_C),
        IsCompact K_s ∧ K_s ⊆ Ω_G \ K_prot ∧ (∀ x ∉ K_s, Φ_s x = x) ∧
        range C_s.disc.framing = Φ_s '' range C.disc.framing ∧
        range C_s.disc.core = Φ_s '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_s.disc u = Φ_s (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap orient C_s ∧
        discSelfInterSignSum orient C_s.disc = discSelfInterSignSum orient C.disc ∧
        ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_s.disc.core) (K_prot ∪ ⋃ i ∈ s, leafSet i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨∅, SmoothDiffeo4D.refl M, C, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hGen, rfl, EventuallyEq.rfl, ?_⟩
      simpa using hC_disj_Kprot
    | @insert i₀ s hi₀ ih =>
      obtain ⟨K_s, Φ_s, C_s, hKs_cpt, hKs_sub, hΦs_out, hFr_s, hCo_s, hCopt_s, hG_s, hsi_s, hgm_s, hDisj_s⟩ := ih
      let K_p : Set M := K_prot ∪ ⋃ i ∈ s, leafSet i
      have hKp_cl : IsClosed K_p :=
        hKp_cl.union (isClosed_biUnion_finset fun i _ => (hLeaf_cpt i).isClosed)
      have hKp_disj_L' : Disjoint K_p (range (L' i₀).disc.framing) := by
        refine Disjoint.union_left ?_ ?_
        · exact disjoint_left.mpr fun _ hxK hxL => (hL'_Uw i₀ hxL).2 hxK
        · refine disjoint_iUnion₂_left.mpr fun i hi => ?_
          have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
          exact (G.leaf_pw hne).mono (hLeaf_sub_fr i) (hL'_sub i₀)
      have hL'_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (L' i₀).disc.core p.1 = (L' i₀).disc.core p.2}.Finite := by
        simpa only [hL'_core i₀] using G.leaf_fin i₀
      obtain ⟨K_i, Φ_i, C_i, hKi_cpt, hKi_sub, hΦi_out, hFr_i, _, hCo_i, hCopt_i, hG_i, hsi_i, hgm_i, hKp_i, hLeaf_i⟩ :=
        routeB_clear_single_leafCap_core_and_collar orient (L' i₀) hL'_fin
          (hrL_lo i₀) (hrL_lt1 i₀) (hδ'0 i₀) (hδ'sm i₀)
          (hL'_bij i₀) (hL'_inj i₀) (hL'_disj i₀)
          C_s hG_s hΩ_open hΩ_obs hΩ_bdy ((hL'_Uw i₀).trans sdiff_subset) hKp_cl hKp_disj_L' hDisj_s
      have hLeaf_i' : Disjoint (range C_i.disc.core) (leafSet i₀) := by
        have hcore_rng : range (L' i₀).disc.core = range (gropeLeafCap G.grope i₀).disc.core := by
          ext y; simp [hL'_core i₀]
        simpa only [leafSet, hcore_rng, hL'_col i₀] using hLeaf_i
      let K_n : Set M := K_s ∪ K_i
      let Φ_n : SmoothDiffeo4D M := Φ_s.trans Φ_i
      have hKn_sub : K_n ⊆ Ω_G \ K_prot :=
        union_subset hKs_sub (hKi_sub.trans (sdiff_subset_sdiff_right subset_union_left))
      have hΦn_out : ∀ x ∉ K_n, Φ_n x = x := fun x hx => by
        change Φ_i (Φ_s x) = x
        rw [hΦs_out x fun h => hx (Or.inl h), hΦi_out x fun h => hx (Or.inr h)]
      refine ⟨K_n, Φ_n, C_i, hKs_cpt.union hKi_cpt, hKn_sub, hΦn_out,
        by rw [hFr_i, hFr_s]; ext y; simp [Φ_n, SmoothDiffeo4D.trans],
        by rw [hCo_i, hCo_s]; ext y; simp [Φ_n, SmoothDiffeo4D.trans],
        fun u => by rw [hCopt_i, hCopt_s]; rfl,
        hG_i, hsi_i.trans hsi_s, hgm_i.trans hgm_s, ?_⟩
      rw [disjoint_left]; intro y hyC hyU
      rcases hyU with hyK | hyS
      · exact disjoint_left.mp hKp_i hyC (Or.inl hyK)
      · rcases mem_iUnion₂.mp hyS with ⟨i, hi, hyi⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact disjoint_left.mp hLeaf_i' hyC hyi
        · exact disjoint_left.mp hKp_i hyC (Or.inr (mem_iUnion₂.mpr ⟨i, his, hyi⟩))
  obtain ⟨K_s, Φ_s, C_s, hKs_cpt, hKs_sub, hΦs_out, hFr_s, hCo_s, hCopt_s, hG_s, hsi_s, hgm_s, hDisj_s⟩ :=
    hInd Finset.univ
  refine ⟨K_s, Φ_s, C_s, hKs_cpt, hKs_sub, hΦs_out, hFr_s, hCo_s, hCopt_s, hG_s, hsi_s, hgm_s,
    hDisj_s.mono_right subset_union_left, ?_⟩
  refine hDisj_s.mono_right ?_
  rintro y (hyC | hyCol)
  · rcases mem_iUnion.mp hyC with ⟨i, hyi⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, Or.inl hyi⟩)
  · rcases mem_iUnion.mp hyCol with ⟨i, hyi⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, Or.inr hyi⟩)

/-! ## Section 3 — Guard-Preserving Stage-1 Outer-Collar Normal Contraction (`{3/4 ≤ ‖u‖}`) -/

private lemma p3a_exists_blendedNormalContraction_on
    {r₀ r₁ ρ : ℝ} (hr0 : 0 < r₀) (hr01 : r₀ < r₁) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (G : Euc4 → Euc4) (φ : Euc2 → Euc2) (a : ℝ),
      0 < a ∧
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ φ ∧
      Injective G ∧ Injective φ ∧
      (∀ z : Euc4, Function.Bijective (fderiv ℝ G z)) ∧
      (∀ z : Euc4, (euc4ToEuc2Prod (G z)).1 = (euc4ToEuc2Prod z).1) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ r₀ → G z = z) ∧
      (∀ z : Euc4, r₁ ≤ ‖(euc4ToEuc2Prod z).1‖ →
        G z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, φ (euc4ToEuc2Prod z).2)) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ < a → G z = z) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod (G z)).2‖ ≤ ‖(euc4ToEuc2Prod z).2‖) ∧
      (∀ v : Euc2, ‖v‖ ≤ 1 → ‖φ v‖ ≤ ρ) ∧
      (∀ v : Euc2, ‖φ v‖ ≤ ‖v‖) ∧
      φ 0 = 0 := by
  let a : ℝ := ρ / 8
  let b : ℝ := ρ / 4
  let lam : ℝ := ρ / 4
  have ha0 : 0 < a := by positivity
  have hab : a < b := by dsimp [a, b]; linarith
  have hb2_sub : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
  have hr2_sub : 0 < r₁ ^ 2 - r₀ ^ 2 := by nlinarith
  let η : ℝ → ℝ := fun t =>
    1 - (1 - lam) * Real.smoothTransition ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
  have hη_cd : ContDiff ℝ ∞ η :=
    contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _)))
  have hη_cont : Continuous η := hη_cd.continuous
  have hη_bnd (t : ℝ) : lam ≤ η t ∧ η t ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
    have h1 := Real.smoothTransition.le_one ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
    dsimp only [η]; constructor <;> nlinarith
  have hη_one {t : ℝ} (ht : |t| ≤ a) : η t = 1 := by
    simp [η, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by nlinarith [sq_abs t, abs_nonneg t] : t ^ 2 ≤ a ^ 2)) hb2_sub.le)]
  have hη_lam {t : ℝ} (ht : b ≤ |t|) : η t = lam := by
    simp [η, Real.smoothTransition.one_of_one_le ((one_le_div hb2_sub).mpr
      (by nlinarith [sq_abs t] : b ^ 2 - a ^ 2 ≤ t ^ 2 - a ^ 2))]
  have hη_even (t : ℝ) : η (-t) = η t := by simp [η]
  let ψ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, η t
  have hψ_deriv (x : ℝ) : HasDerivAt ψ (η x) x :=
    intervalIntegral.integral_hasDerivAt_right (hη_cont.intervalIntegrable 0 x)
      (hη_cont.stronglyMeasurableAtFilter _ _) hη_cont.continuousAt
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hψ_deriv x).differentiableAt,
      by rw [show deriv ψ = η from funext fun x => (hψ_deriv x).deriv]; exact hη_cd⟩
  have hψ_odd (x : ℝ) : ψ (-x) = -ψ x := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) η
    simp only [neg_zero, hη_even] at h
    change ∫ t in (0 : ℝ)..(-x), η t = -(∫ t in (0 : ℝ)..x, η t)
    rw [intervalIntegral.integral_symm, h]
  have hψ_id {x : ℝ} (hx : |x| ≤ a) : ψ x = x := by
    have hcon : EqOn η (fun _ => (1 : ℝ)) (uIcc 0 x) := fun t ht => hη_one <| by
      rcases le_total 0 x with h0 | h0
      · rw [uIcc_of_le h0] at ht; rw [abs_of_nonneg ht.1]; exact ht.2.trans ((le_abs_self x).trans hx)
      · rw [uIcc_of_ge h0] at ht; rw [abs_of_nonpos ht.2]; linarith [neg_le_abs x, ht.1]
    rw [show ψ x = ∫ t in (0 : ℝ)..x, (1 : ℝ) from intervalIntegral.integral_congr hcon]; simp
  have hψ_nn {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ψ y ∧ ψ y ≤ y :=
    ⟨by simpa using intervalIntegral.integral_mono_on (μ := volume) hy intervalIntegrable_const
          (hη_cont.intervalIntegrable 0 y) fun t _ => hlam0.le.trans (hη_bnd t).1,
     by simpa using intervalIntegral.integral_mono_on (μ := volume) hy
          (hη_cont.intervalIntegrable 0 y) intervalIntegrable_const fun t _ => (hη_bnd t).2⟩
  have hψ_le_abs (x : ℝ) : |ψ x| ≤ |x| := by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg (hψ_nn h0).1, abs_of_nonneg h0]; exact (hψ_nn h0).2
    · rw [show x = -(-x) by ring, hψ_odd, abs_neg, abs_neg]
      have h := hψ_nn (by linarith : 0 ≤ -x)
      rw [abs_of_nonneg h.1, abs_of_nonneg (by linarith)]; exact h.2
  have hψ_le_half {x : ℝ} (hx : |x| ≤ 1) : |ψ x| ≤ ρ / 2 := by
    suffices hpos : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ψ y ≤ ρ / 2 by
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg (hψ_nn h0).1]; exact hpos x h0 (abs_of_nonneg h0 ▸ hx)
      · rw [show x = -(-x) by ring, hψ_odd, abs_neg, abs_of_nonneg (hψ_nn (by linarith : 0 ≤ -x)).1]
        exact hpos (-x) (by linarith) (by linarith [neg_le_abs x])
    intro y hy0 hy1
    by_cases hyb : y ≤ b
    · linarith [(hψ_nn hy0).2, show b = ρ / 4 from rfl]
    · push Not at hyb
      have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hη_cont.intervalIntegrable 0 b) (hη_cont.intervalIntegrable b y)).symm
      have h1 : ∫ t in (0 : ℝ)..b, η t ≤ b := (hψ_nn (ha0.trans hab).le).2
      have h2 : ∫ t in b..y, η t ≤ lam * (y - b) := by
        have hcon : EqOn η (fun _ => lam) (uIcc b y) := fun t ht => by
          rw [uIcc_of_le hyb.le] at ht
          exact hη_lam (by rw [abs_of_nonneg ((ha0.trans hab).le.trans ht.1)]; exact ht.1)
        rw [intervalIntegral.integral_congr hcon]; simp [mul_comm]
      change ∫ t in (0 : ℝ)..y, η t ≤ ρ / 2; rw [hsp]; dsimp [b, lam] at h1 h2 ⊢; nlinarith
  have hblend_inj (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      Injective (fun x : ℝ => (1 - s) * x + s * ψ x) := by
    refine (strictMono_of_deriv_pos fun x => ?_).injective
    have h1 := (hasDerivAt_id x).const_mul (1 - s)
    have h2 := (hψ_deriv x).const_mul s
    have hder : deriv (fun t : ℝ => (1 - s) * t + s * ψ t) x = (1 - s) * 1 + s * η x :=
      (HasDerivAt.add h1 h2).deriv
    rw [hder]; nlinarith [(hη_bnd x).1, hlam0]
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let mkL : ℝ × ℝ →L[ℝ] Euc2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (euc2BasisFun 0) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (euc2BasisFun 1)
  have hmkL (x y : ℝ) : mkL (x, y) = mkEuc2 x y := by
    apply PiLp.ext; intro i; fin_cases i <;>
      simp [mkL, mkEuc2, euc2BasisFun, EuclideanSpace.basisFun_apply]
  let φ : Euc2 → Euc2 := fun v => mkEuc2 (ψ (v 0)) (ψ (v 1))
  have hφ_eq : φ = fun v => mkL (ψ (p0 v), ψ (p1 v)) := funext fun v => (hmkL _ _).symm
  have hφ_cd : ContDiff ℝ ∞ φ := by
    rw [hφ_eq]; exact mkL.contDiff.comp ((hψ_cd.comp p0.contDiff).prodMk (hψ_cd.comp p1.contDiff))
  have hφ_inj : Injective φ := fun u v huv => by
    apply PiLp.ext; intro i; fin_cases i
    · exact hblend_inj 1 zero_le_one le_rfl (by simpa [φ, mkEuc2] using congrArg (fun z : Euc2 => z 0) huv)
    · exact hblend_inj 1 zero_le_one le_rfl (by simpa [φ, mkEuc2] using congrArg (fun z : Euc2 => z 1) huv)
  have hφ_le_norm (v : Euc2) : ‖φ v‖ ≤ ‖v‖ := by
    have hsq : ‖φ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [ft03c1_euc2_norm_sq, ft03c1_euc2_norm_sq]
      simp only [φ, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : ψ (v 0) ^ 2 ≤ v 0 ^ 2 := by
        rw [← sq_abs (ψ _), ← sq_abs (v 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_le_abs _) 2
      have h1 : ψ (v 1) ^ 2 ≤ v 1 ^ 2 := by
        rw [← sq_abs (ψ _), ← sq_abs (v 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_le_abs _) 2
      linarith
    nlinarith [norm_nonneg (φ v), norm_nonneg v]
  have hφ_le_ρ (v : Euc2) (hv : ‖v‖ ≤ 1) : ‖φ v‖ ≤ ρ := by
    have hsq : ‖φ v‖ ^ 2 ≤ ρ ^ 2 := by
      rw [ft03c1_euc2_norm_sq]
      simp only [φ, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : |ψ (v 0)| ≤ ρ / 2 := hψ_le_half ((ft03c1_euc2_coord_le v 0).trans hv)
      have h1 : |ψ (v 1)| ≤ ρ / 2 := hψ_le_half ((ft03c1_euc2_coord_le v 1).trans hv)
      have h0sq : ψ (v 0) ^ 2 ≤ (ρ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have h1sq : ψ (v 1) ^ 2 ≤ (ρ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [hρ0]
    nlinarith [norm_nonneg (φ v), hρ0]
  have hφ_id {v : Euc2} (hv : ‖v‖ < a) : φ v = v := by
    apply PiLp.ext; intro i; fin_cases i
    · simp [φ, mkEuc2, hψ_id ((ft03c1_euc2_coord_le v 0).trans hv.le)]
    · simp [φ, mkEuc2, hψ_id ((ft03c1_euc2_coord_le v 1).trans hv.le)]
  have hφ0 : φ 0 = 0 := hφ_id (by simpa using ha0)
  let sw : Euc2 → ℝ := fun u =>
    Real.smoothTransition (((u 0) ^ 2 + (u 1) ^ 2 - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2))
  have hsw_cd : ContDiff ℝ ∞ sw :=
    Real.smoothTransition.contDiff.comp ((((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).sub contDiff_const).div_const _)
  have hsw_bnd (u : Euc2) : 0 ≤ sw u ∧ sw u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hsw_zero {u : Euc2} (hu : ‖u‖ ≤ r₀) : sw u = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by rw [← ft03c1_euc2_norm_sq u]; nlinarith [norm_nonneg u, hr0]) hr2_sub.le)
  have hsw_one {u : Euc2} (hu : r₁ ≤ ‖u‖) : sw u = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hr2_sub).mpr
      (by rw [← ft03c1_euc2_norm_sq u]; nlinarith [norm_nonneg u, hr0, hr01]))
  let B : Euc4 → Euc2 := fun z =>
    let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
    (1 - sw u) • v + sw u • φ v
  let G : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, B z)
  have hB_cd : ContDiff ℝ ∞ B :=
    ((contDiff_const.sub (hsw_cd.comp euc4FstCLM.contDiff)).smul euc4SndCLM.contDiff).add
      ((hsw_cd.comp euc4FstCLM.contDiff).smul (hφ_cd.comp euc4SndCLM.contDiff))
  have hG_cd : ContDiff ℝ ∞ G := euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk hB_cd)
  have hG_fst (z : Euc4) : (euc4ToEuc2Prod (G z)).1 = (euc4ToEuc2Prod z).1 := by
    simp [G, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hG_snd (z : Euc4) : (euc4ToEuc2Prod (G z)).2 = B z := by
    simp [G, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hG_inj : Injective G := fun z₁ z₂ hEq => by
    have hf : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq; rwa [hG_fst, hG_fst] at this
    have hs : B z₁ = B z₂ := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq; rwa [hG_snd, hG_snd] at this
    have hv : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      let s := sw (euc4ToEuc2Prod z₁).1
      have hsb := hsw_bnd (euc4ToEuc2Prod z₁).1
      apply PiLp.ext; intro i; fin_cases i
      · exact hblend_inj s hsb.1 hsb.2 (by
          have := congrArg (fun w : Euc2 => w 0) hs
          simpa [B, φ, mkEuc2, hf, s] using this)
      · exact hblend_inj s hsb.1 hsb.2 (by
          have := congrArg (fun w : Euc2 => w 1) hs
          simpa [B, φ, mkEuc2, hf, s] using this)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hf hv]
  have hG_bij (z : Euc4) : Function.Bijective (fderiv ℝ G z) := by
    have hinj : Injective (fderiv ℝ G z) := by
      intro w₁ w₂ hEq
      have hfst_eq : (euc4FstCLM ∘ G) = euc4FstCLM := funext fun x => hG_fst x
      have hfst_d : HasFDerivAt (euc4FstCLM ∘ G) euc4FstCLM z := by
        rw [hfst_eq]; exact euc4FstCLM.hasFDerivAt
      have hcomp_f := euc4FstCLM.hasFDerivAt.comp z (hG_cd.differentiable (by simp) z).hasFDerivAt
      have heq_f : euc4FstCLM.comp (fderiv ℝ G z) = euc4FstCLM := hcomp_f.unique hfst_d
      have hw1 : euc4FstCLM w₁ = euc4FstCLM w₂ := by
        have := congrArg euc4FstCLM hEq
        simpa [ContinuousLinearMap.comp_apply] using
          (congrArg (fun L : Euc4 →L[ℝ] Euc2 => L w₁) heq_f).symm.trans
            (this.trans (congrArg (fun L : Euc4 →L[ℝ] Euc2 => L w₂) heq_f))
      let dw : Euc4 := w₁ - w₂
      have hdw0 : fderiv ℝ G z dw = 0 := by simp [dw, map_sub, hEq]
      have hdw_fst : (euc4ToEuc2Prod dw).1 = 0 := by
        change euc4FstCLM (w₁ - w₂) = 0; rw [map_sub, hw1, sub_self]
      let u0 := (euc4ToEuc2Prod z).1
      let v0 := (euc4ToEuc2Prod z).2
      let dv := (euc4ToEuc2Prod dw).2
      let γ : ℝ → Euc4 := fun t => z + t • dw
      have hγ_fst (t : ℝ) : (euc4ToEuc2Prod (γ t)).1 = u0 := by
        change euc4FstCLM (z + t • dw) = euc4FstCLM z
        rw [map_add, map_smul, show euc4FstCLM dw = 0 from hdw_fst, smul_zero, add_zero]
      have hγ_snd (t : ℝ) : (euc4ToEuc2Prod (γ t)).2 = v0 + t • dv := by
        change euc4SndCLM (z + t • dw) = euc4SndCLM z + t • euc4SndCLM dw
        rw [map_add, map_smul]
      have hγ_d : HasDerivAt γ dw 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add z
      have hγ0 : γ 0 = z := by simp [γ]
      have hB_d0 : HasDerivAt (fun t => B (γ t)) 0 0 := by
        have hcomp : HasFDerivAt (euc4SndCLM ∘ G) (euc4SndCLM.comp (fderiv ℝ G (γ 0))) (γ 0) :=
          euc4SndCLM.hasFDerivAt.comp (γ 0) (hG_cd.differentiable (by simp) (γ 0)).hasFDerivAt
        have h1 := hcomp.comp_hasDerivAt 0 hγ_d
        rw [hγ0] at h1
        have h1' : HasDerivAt (fun t => B (γ t)) (euc4SndCLM (fderiv ℝ G z dw)) 0 := by
          simpa [Function.comp_def, euc4SndCLM, hG_snd] using h1
        rw [hdw0, map_zero] at h1'
        exact h1'
      have hdv_zero : dv = 0 := by
        let s := sw u0
        have hsb := hsw_bnd u0
        apply PiLp.ext; intro i; fin_cases i
        · have hco : HasDerivAt (fun t => p0 (B (γ t))) 0 0 := by
            simpa [Function.comp_def] using p0.hasFDerivAt.comp_hasDerivAt 0 hB_d0
          have hlin : HasDerivAt (fun t : ℝ => v0 0 + t * dv 0) (dv 0) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dv 0)).const_add (v0 0)
          have h2 : HasDerivAt (fun t : ℝ => ψ (v0 0 + t * dv 0)) (η (v0 0) * dv 0) 0 := by
            have hc := (hψ_deriv (v0 0 + 0 * dv 0)).comp 0 hlin
            simpa [Function.comp_def] using hc
          have hfun_eq : (fun t => p0 (B (γ t))) =
              fun t => (1 - s) * (v0 0 + t * dv 0) + s * ψ (v0 0 + t * dv 0) := by
            funext t; simp [B, p0, φ, mkEuc2, hγ_fst t, hγ_snd t, s]; ring
          have hd0 : deriv (fun t => (1 - s) * (v0 0 + t * dv 0) + s * ψ (v0 0 + t * dv 0)) 0 = 0 := by
            rw [← hfun_eq]; exact hco.deriv
          have hd1 : deriv (fun t => (1 - s) * (v0 0 + t * dv 0) + s * ψ (v0 0 + t * dv 0)) 0 =
              (1 - s) * dv 0 + s * (η (v0 0) * dv 0) :=
            ((hlin.const_mul (1 - s)).add (h2.const_mul s)).deriv
          have hmul0 : ((1 - s) + s * η (v0 0)) * dv 0 = 0 := by linarith
          have hpos : 0 < (1 - s) + s * η (v0 0) := by nlinarith [(hη_bnd (v0 0)).1, hlam0]
          exact (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
        · have hco : HasDerivAt (fun t => p1 (B (γ t))) 0 0 := by
            simpa [Function.comp_def] using p1.hasFDerivAt.comp_hasDerivAt 0 hB_d0
          have hlin : HasDerivAt (fun t : ℝ => v0 1 + t * dv 1) (dv 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dv 1)).const_add (v0 1)
          have h2 : HasDerivAt (fun t : ℝ => ψ (v0 1 + t * dv 1)) (η (v0 1) * dv 1) 0 := by
            have hc := (hψ_deriv (v0 1 + 0 * dv 1)).comp 0 hlin
            simpa [Function.comp_def] using hc
          have hfun_eq : (fun t => p1 (B (γ t))) =
              fun t => (1 - s) * (v0 1 + t * dv 1) + s * ψ (v0 1 + t * dv 1) := by
            funext t; simp [B, p1, φ, mkEuc2, hγ_fst t, hγ_snd t, s]; ring
          have hd0 : deriv (fun t => (1 - s) * (v0 1 + t * dv 1) + s * ψ (v0 1 + t * dv 1)) 0 = 0 := by
            rw [← hfun_eq]; exact hco.deriv
          have hd1 : deriv (fun t => (1 - s) * (v0 1 + t * dv 1) + s * ψ (v0 1 + t * dv 1)) 0 =
              (1 - s) * dv 1 + s * (η (v0 1) * dv 1) :=
            ((hlin.const_mul (1 - s)).add (h2.const_mul s)).deriv
          have hmul0 : ((1 - s) + s * η (v0 1)) * dv 1 = 0 := by linarith
          have hpos : 0 < (1 - s) + s * η (v0 1) := by nlinarith [(hη_bnd (v0 1)).1, hlam0]
          exact (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
      have hdw_eq0 : dw = 0 := by
        have hpair : euc4ToEuc2Prod dw = (0, 0) := Prod.ext hdw_fst hdv_zero
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod dw, hpair]
        exact map_zero euc2ProdToEuc4CLM
      exact sub_eq_zero.mp hdw_eq0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨G, φ, a, ha0, hG_cd, hφ_cd, hG_inj, hφ_inj, hG_bij, hG_fst, ?_, ?_, ?_, ?_, hφ_le_ρ, hφ_le_norm, hφ0⟩
  · intro z hz; simp [G, B, hsw_zero hz, euc2ProdToEuc4_euc4ToEuc2Prod]
  · intro z hz; simp [G, B, hsw_one hz]
  · intro z hz
    have heq : B z = (euc4ToEuc2Prod z).2 := by
      simp only [B, hφ_id hz]; rw [← add_smul]; simp
    simp [G, heq, euc2ProdToEuc4_euc4ToEuc2Prod]
  · intro z; rw [hG_snd]; dsimp only [B]
    have hsb := hsw_bnd (euc4ToEuc2Prod z).1
    calc ‖(1 - sw (euc4ToEuc2Prod z).1) • (euc4ToEuc2Prod z).2 +
            sw (euc4ToEuc2Prod z).1 • φ (euc4ToEuc2Prod z).2‖
        ≤ ‖(1 - sw (euc4ToEuc2Prod z).1) • (euc4ToEuc2Prod z).2‖ +
            ‖sw (euc4ToEuc2Prod z).1 • φ (euc4ToEuc2Prod z).2‖ := norm_add_le _ _
      _ = (1 - sw (euc4ToEuc2Prod z).1) * ‖(euc4ToEuc2Prod z).2‖ +
            sw (euc4ToEuc2Prod z).1 * ‖φ (euc4ToEuc2Prod z).2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hsb.2]), Real.norm_of_nonneg hsb.1]
      _ ≤ (1 - sw (euc4ToEuc2Prod z).1) * ‖(euc4ToEuc2Prod z).2‖ +
            sw (euc4ToEuc2Prod z).1 * ‖(euc4ToEuc2Prod z).2‖ := by
            nlinarith [hφ_le_norm (euc4ToEuc2Prod z).2, hsb.1]
      _ = ‖(euc4ToEuc2Prod z).2‖ := by ring

set_option maxHeartbeats 1800000 in
/-- **Guard-Preserving Stage-1 Outer-Collar Thinning (`p3a_surfaceStage_thinOuterCollar_into_open`)**:
Given `S : SmoothModelSurfaceStage4D b` and ANY open `U_open` containing all Stage-1 tori,
the inner base `{‖u‖ ≤ 3/4}`, and the outer core `{3/4 ≤ ‖u‖, v = 0}`, contracts `S.baseMap`
strictly on `{3/4 ≤ ‖u‖ ≤ 3/4 + δ_u}` into `U_open`, producing `(b', S')` with:
- `S'.toThickened.thickening ⊆ U_open` and `S'.toThickened.thickening ⊆ S.toThickened.thickening`,
- `S'.toThickened.genus = S.toThickened.genus`, IDENTICAL `torusMap`, `basisA`, `basisB`, `coreSurface`,
- `S'.baseMap (handleToEuc4 p) = S.baseMap (handleToEuc4 p)` **EXACTLY** for every `‖p.1‖ ≤ 3/4`! -/
theorem p3a_surfaceStage_thinOuterCollar_into_open
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (S : SmoothModelSurfaceStage4D b)
    {U_open : Set M} (hU_open : IsOpen U_open)
    (hTor_U : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ U_open)
    (hBase34_U : S.baseMap '' (handleToEuc4 ''
      (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
        {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 3 / 4})) ⊆ U_open)
    (hCoreOut_U : S.baseMap '' (handleToEuc4 ''
      {p : StandardHandle | 3 / 4 ≤ ‖(p.1 : Euc2)‖ ∧ (p.2 : Euc2) = 0}) ⊆ U_open) :
    ∃ (b' : FramedDiskBoundary M K_obs) (S' : SmoothModelSurfaceStage4D b'),
      S'.toThickened.genus = S.toThickened.genus ∧
      S'.toThickened.thickening ⊆ U_open ∧
      S'.toThickened.thickening ⊆ S.toThickened.thickening ∧
      S'.toThickened.coreSurface = S.toThickened.coreSurface ∧
      (∀ (heq : S'.toThickened.genus = S.toThickened.genus) (j : Fin S'.toThickened.genus),
        S'.torusMap j = S.torusMap ⟨j.1, heq ▸ j.2⟩ ∧
        S'.toThickened.basisA j = S.toThickened.basisA ⟨j.1, heq ▸ j.2⟩ ∧
        S'.toThickened.basisB j = S.toThickened.basisB ⟨j.1, heq ▸ j.2⟩) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 3 / 4 →
        S'.baseMap (handleToEuc4 p) = S.baseMap (handleToEuc4 p)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let g := S.toThickened.genus
  let hg := S.genus_pos
  -- Step 1: Open preimage `W_U := S.baseOpenDom ∩ S.baseMap ⁻¹' U_open`.
  let W_U : Set Euc4 := S.baseOpenDom ∩ S.baseMap ⁻¹' U_open
  have hWU_o : IsOpen W_U := S.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage S.isOpen_baseOpenDom hU_open
  -- Step 2: Compact `K_34 := handleToEuc4 '' (puncturedDiscBase ∩ {‖u‖ ≤ 3/4}) ⊆ W_U` gives `δ_u ∈ (0, 1/8]`.
  let K_34 : Set Euc4 :=
    handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 3 / 4})
  have hK34_cpt : IsCompact K_34 :=
    ((isCompact_puncturedDiscBase g hg).inter_right
      (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).image
        isEmbedding_handleToEuc4.continuous
  have hK34_WU : K_34 ⊆ W_U := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨S.base_subset_dom ⟨p, hp.1, rfl⟩, hBase34_U ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩⟩
  obtain ⟨η₁, hη₁0, hη₁_sub⟩ := hK34_cpt.exists_thickening_subset_open hWU_o hK34_WU
  let δ_u : ℝ := min (1 / 8) (η₁ / 2)
  have hδu0 : 0 < δ_u := lt_min (by norm_num) (half_pos hη₁0)
  have hδu_le : δ_u ≤ 1 / 8 := min_le_left _ _
  have hδu_lt_η₁ : δ_u < η₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₁0)
  -- Step 3: Compact `K_c := handleToEuc4 '' {3/4 ≤ ‖u‖, v = 0} ⊆ W_U` gives `ρ ∈ (0, 1]`.
  let K_c : Set Euc4 :=
    handleToEuc4 '' {p : StandardHandle | 3 / 4 ≤ ‖(p.1 : Euc2)‖ ∧ (p.2 : Euc2) = 0}
  have hKc_cpt : IsCompact K_c :=
    (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact).image
        isEmbedding_handleToEuc4.continuous
  have hKc_WU : K_c ⊆ W_U := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨S.base_subset_dom ⟨p, outerAnnulus_subset_puncturedDiscBase g hg
      (show (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ by linarith [hp.1]), rfl⟩,
      hCoreOut_U ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩⟩
  obtain ⟨η₂, hη₂0, hη₂_sub⟩ := hKc_cpt.exists_thickening_subset_open hWU_o hKc_WU
  let ρ : ℝ := min 1 (η₂ / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (half_pos hη₂0)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ_lt_η₂ : ρ < η₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₂0)
  -- Step 4: Blended contraction `G` transitioning on `[3/4, 3/4 + δ_u]`.
  obtain ⟨G, φ, a, ha0, hG_cd, hφ_cd, hG_inj, hφ_inj, hG_bij, hG_fst, hG_in, hG_out,
      hG_idv, hG_norm_v, hφ_le_ρ, hφ_le_norm, hφ0⟩ :=
    p3a_exists_blendedNormalContraction_on (r₀ := 3 / 4) (r₁ := 3 / 4 + δ_u) (by norm_num) (by linarith) hρ0 hρ1
  let mapAtt : attachingRegion → attachingRegion := fun p =>
    ⟨(p.1.1, ⟨φ p.1.2.1, mem_closedBall_zero_iff.mpr ((hφ_le_norm _).trans (mem_closedBall_zero_iff.mp p.1.2.2))⟩), p.2⟩
  have hmapAtt_cont : Continuous mapAtt := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_) _
    exact Continuous.subtype_mk (hφ_cd.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) _
  have hmapAtt_inj : Injective mapAtt := fun p q hEq => by
    have h1 := congrArg (fun r : attachingRegion => r.1.1) hEq
    have h2 := congrArg (fun r : attachingRegion => r.1.2.1) hEq
    exact Subtype.ext (Prod.ext h1 (Subtype.ext (hφ_inj h2)))
  let b' : FramedDiskBoundary M K_obs :=
    { map := b.map ∘ mapAtt
      isEmbedding := b.isEmbedding.comp (hmapAtt_cont.isClosedEmbedding hmapAtt_inj).isEmbedding
      disjoint_obstacle := by rw [range_comp]; exact b.disjoint_obstacle.mono_left (image_subset_range _ _) }
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨(euc4ToEuc2Prod (G (handleToEuc4 p))).2, mem_closedBall_zero_iff.mpr (by
      have h1 : ‖(euc4ToEuc2Prod (G (handleToEuc4 p))).2‖ ≤ ‖(p.2 : Euc2)‖ := by
        simpa [handleToEuc4] using hG_norm_v (handleToEuc4 p)
      exact h1.trans (mem_closedBall_zero_iff.mp p.2.2))⟩)
  have hG_H (p : StandardHandle) : G (handleToEuc4 p) = handleToEuc4 (mapH p) := by
    have h1 : (euc4ToEuc2Prod (G (handleToEuc4 p))).1 = p.1.1 := by
      rw [hG_fst]; simp [handleToEuc4]
    have hp : euc4ToEuc2Prod (G (handleToEuc4 p)) = (p.1.1, (mapH p).2.1) := Prod.ext h1 rfl
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (G (handleToEuc4 p)), hp]; rfl
  let baseMap' : Euc4 → M := S.baseMap ∘ G
  let baseOpenDom' : Set Euc4 := G ⁻¹' S.baseOpenDom
  have hdom'_o : IsOpen baseOpenDom' := S.isOpen_baseOpenDom.preimage hG_cd.continuous
  have hsub_dom' : handleToEuc4 '' puncturedDiscBase g hg ⊆ baseOpenDom' := by
    rintro _ ⟨p, hp, rfl⟩; change G (handleToEuc4 p) ∈ S.baseOpenDom
    rw [hG_H p]; exact S.base_subset_dom ⟨mapH p, hp, rfl⟩
  have hbase_cd' : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseMap' baseOpenDom' :=
    S.contMDiffOn_baseMap.comp hG_cd.contMDiff.contMDiffOn fun _ hz => hz
  have hbase_bij' (x : Euc4) (hx : x ∈ baseOpenDom') :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (baseMap' x) ∘ baseMap') x) := by
    have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (S.baseMap (G x)) ∘ S.baseMap) (G x) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (G x)
          (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hx))
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.baseMap (G x)) ∘ S.baseMap) ∘ G) x)
    rw [fderiv_comp x (hcd.differentiableAt (by simp)) (hG_cd.differentiable (by simp) x)]
    exact (S.bij_fderiv_baseMap (G x) hx).comp (hG_bij x)
  have hbase_inj' : InjOn baseMap' (handleToEuc4 '' puncturedDiscBase g hg) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    exact hG_inj (S.injOn_base (by rw [hG_H]; exact ⟨mapH p₁, hp₁, rfl⟩)
      (by rw [hG_H]; exact ⟨mapH p₂, hp₂, rfl⟩) hEq)
  have hbase_sub : baseMap' '' (handleToEuc4 '' puncturedDiscBase g hg) ⊆
      S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨handleToEuc4 (mapH p), ⟨mapH p, hp, rfl⟩, congrArg S.baseMap (hG_H p).symm⟩
  have hbase_U : baseMap' '' (handleToEuc4 '' puncturedDiscBase g hg) ⊆ U_open := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change S.baseMap (G (handleToEuc4 p)) ∈ U_open
    by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 3 / 4
    · rw [hG_in _ (by simpa [handleToEuc4] using h1)]
      exact hBase34_U ⟨handleToEuc4 p, ⟨p, ⟨hp, h1⟩, rfl⟩, rfl⟩
    · push Not at h1
      by_cases h2 : ‖(p.1 : Euc2)‖ ≤ 3 / 4 + δ_u
      · rw [hG_H p]
        have hpu_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith
        let u' : Euc2 := ((3 / 4 : ℝ) / ‖(p.1 : Euc2)‖) • p.1.1
        have hu'_norm : ‖u'‖ = 3 / 4 := by
          dsimp only [u']
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hpu_pos.le),
            div_mul_cancel₀ _ hpu_pos.ne']
        let q : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr (by rw [hu'_norm]; norm_num)⟩, (mapH p).2)
        have hq_mem : handleToEuc4 q ∈ K_34 :=
          ⟨q, ⟨outerAnnulus_subset_puncturedDiscBase g hg (by change (1 / 4 : ℝ) ≤ ‖u'‖; rw [hu'_norm]; norm_num),
            by change ‖u'‖ ≤ 3 / 4; rw [hu'_norm]⟩, rfl⟩
        have hdist : dist (handleToEuc4 (mapH p)) (handleToEuc4 q) < η₁ := by
          rw [dist_eq_norm]
          have hsq : ‖handleToEuc4 (mapH p) - handleToEuc4 q‖ ^ 2 = ‖p.1.1 - u'‖ ^ 2 := by
            rw [ft03c1_euc4_sub_norm_sq]; simp [handleToEuc4, q, mapH]
          have hsub : p.1.1 - u' = (1 - (3 / 4 : ℝ) / ‖(p.1 : Euc2)‖) • p.1.1 := by
            dsimp only [u']; rw [sub_smul, one_smul]
          have hnorm : ‖p.1.1 - u'‖ = ‖(p.1 : Euc2)‖ - 3 / 4 := by
            rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hpu_pos).mpr h1.le))]
            have : (1 - (3 / 4 : ℝ) / ‖(p.1 : Euc2)‖) * ‖(p.1 : Euc2)‖ = ‖(p.1 : Euc2)‖ - 3 / 4 := by
              field_simp [hpu_pos.ne']
            exact this
          have hlt : ‖p.1.1 - u'‖ < η₁ := by rw [hnorm]; linarith
          nlinarith [norm_nonneg (handleToEuc4 (mapH p) - handleToEuc4 q), norm_nonneg (p.1.1 - u'), hη₁0]
        exact (hη₁_sub (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 q, hq_mem, hdist⟩)).2
      · push Not at h2
        rw [hG_out _ (by simpa [handleToEuc4] using h2.le)]
        let q : StandardHandle := (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hq_mem : handleToEuc4 q ∈ K_c := ⟨q, ⟨h1.le, rfl⟩, rfl⟩
        have hdist : dist (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
            φ (euc4ToEuc2Prod (handleToEuc4 p)).2)) (handleToEuc4 q) < η₂ := by
          rw [dist_eq_norm]
          have hsq : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
              φ (euc4ToEuc2Prod (handleToEuc4 p)).2) - handleToEuc4 q‖ ^ 2 = ‖φ p.2.1‖ ^ 2 := by
            rw [ft03c1_euc4_sub_norm_sq]; simp [handleToEuc4, q]
          have hlt : ‖φ p.2.1‖ < η₂ := (hφ_le_ρ p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρ_lt_η₂
          nlinarith [norm_nonneg (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
            φ (euc4ToEuc2Prod (handleToEuc4 p)).2) - handleToEuc4 q), norm_nonneg (φ p.2.1), hη₂0]
        exact (hη₂_sub (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 q, hq_mem, hdist⟩)).2
  have hagrees_b' (p : attachingRegion) : baseMap' (handleToEuc4 p.1) = b'.map p := by
    change S.baseMap (G (handleToEuc4 p.1)) = b.map (mapAtt p)
    rw [hG_out (handleToEuc4 p.1) (by
      simpa [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2] using (by linarith : (3 / 4 : ℝ) + δ_u ≤ 1))]
    simpa [mapAtt, handleToEuc4] using S.agrees_b (mapAtt p)
  have hseam_id (j : Fin g) (p : StandardHandle) (hp : p ∈ punctureSeam g j) :
      G (handleToEuc4 p) = handleToEuc4 p :=
    hG_in _ (by simp [handleToEuc4]; linarith [punctureBall_norm_lt_quarter hg j (le_of_eq hp)])
  have hseam_glue' (j : Fin g) (p : attachingRegion) :
      baseMap' (handleToEuc4 (punctureSeamMap g hg j p)) =
        S.torusMap j (torusThickMap (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
          (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    have hps : punctureSeamMap g hg j p ∈ punctureSeam g j := by
      change ‖(punctureCenter g j + punctureRadius g • (p.1.1 : Euc2)) - punctureCenter g j‖ = punctureRadius g
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hg).le,
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    change S.baseMap (G (handleToEuc4 _)) = _; rw [hseam_id j _ hps]; exact S.seam_glue j p
  have hbase_inter_tor' (j : Fin g) :
      (baseMap' '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) =
        baseMap' '' (handleToEuc4 '' punctureSeam g j) := by
    apply Subset.antisymm
    · rintro x ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hxT⟩
      have hm : S.baseMap (handleToEuc4 (mapH p)) ∈
          (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨_, ⟨mapH p, hp, rfl⟩, rfl⟩, by rwa [← hG_H p]⟩
      rw [S.base_inter_torus j] at hm
      rcases hm with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
      have hqp := isEmbedding_handleToEuc4.injective
        (S.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase hg j hq, rfl⟩ ⟨mapH p, hp, rfl⟩ hEq)
      have hps : p ∈ punctureSeam g j := by
        have : (mapH p).1.1 = q.1.1 := congrArg (fun r : StandardHandle => r.1.1) hqp.symm
        change ‖p.1.1 - punctureCenter g j‖ = punctureRadius g; rw [show p.1.1 = (mapH p).1.1 from rfl, this]; exact hq
      exact ⟨handleToEuc4 p, ⟨p, hps, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨⟨_, ⟨p, punctureSeam_subset_puncturedDiscBase hg j hp, rfl⟩, rfl⟩, ?_⟩
      change S.baseMap (G (handleToEuc4 p)) ∈ _; rw [hseam_id j p hp]
      have hm : S.baseMap (handleToEuc4 p) ∈ S.baseMap '' (handleToEuc4 '' punctureSeam g j) :=
        ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [← S.base_inter_torus j] at hm; exact hm.2
  let thick' : Set M :=
    baseMap' '' (handleToEuc4 '' puncturedDiscBase g hg) ∪ ⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4D
  have hthick'_sub : thick' ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]; exact union_subset_union hbase_sub Subset.rfl
  have hthick'_U : thick' ⊆ U_open := union_subset hbase_U (iUnion_subset hTor_U)
  let int' : Set M :=
    baseMap' '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖})) ∪
    (⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4DInt) ∪
    (⋃ j : Fin g, baseMap' '' (handleToEuc4 ''
      (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})))
  have hint'_sub_S : int' ⊆ S.toThickened.intSet := by
    rw [S.intSet_eq]
    refine union_subset (union_subset ?_ (subset_union_right.trans subset_union_left)) ?_
    · rintro _ ⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hpp⟩, rfl⟩, rfl⟩
      left; left
      refine ⟨handleToEuc4 (mapH p), ⟨mapH p, ⟨⟨hp1, ?_⟩, hpp⟩, rfl⟩, congrArg S.baseMap (hG_H p).symm⟩
      rw [mem_ball_zero_iff]
      exact (show ‖(euc4ToEuc2Prod (G (handleToEuc4 p))).2‖ ≤ ‖(p.2 : Euc2)‖ by
        simpa [handleToEuc4] using hG_norm_v (handleToEuc4 p)).trans_lt (mem_ball_zero_iff.mp hp2)
    · refine (iUnion_mono fun j => ?_).trans subset_union_right
      rintro _ ⟨_, ⟨p, ⟨hps, hpv⟩, rfl⟩, rfl⟩
      exact ⟨handleToEuc4 p, ⟨p, ⟨hps, hpv⟩, rfl⟩, congrArg S.baseMap (hseam_id j p hps).symm⟩
  have hint'_open : IsOpen int' := by
    rw [isOpen_iff_mem_nhds]; rintro x ((hB | hT) | hS)
    · let A : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1} ∩
        ({z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1} ∩
          ⋂ j : Fin g, {z : Euc4 | punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖})
      have hAo : IsOpen A :=
        (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
            (isOpen_iInter_of_finite fun j =>
              isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm))
      have hAeq : A = handleToEuc4 '' (handleInterior ∩
          {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖}) := by
        ext z; constructor
        · intro hz
          have hj : ∀ j : Fin g, punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖ :=
            fun j => mem_iInter.mp hz.2.2 j
          exact ⟨(⟨_, mem_closedBall_zero_iff.mpr hz.1.le⟩, ⟨_, mem_closedBall_zero_iff.mpr hz.2.1.le⟩),
            ⟨⟨mem_ball_zero_iff.mpr hz.1, mem_ball_zero_iff.mpr hz.2.1⟩, hj⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod z⟩
        · rintro ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
          exact ⟨by simpa [handleToEuc4] using mem_ball_zero_iff.mp h1,
            by simpa [handleToEuc4] using mem_ball_zero_iff.mp h2,
            mem_iInter.mpr fun j => by simpa [handleToEuc4] using h3 j⟩
      rw [← hAeq] at hB
      exact Filter.mem_of_superset
        ((isOpen_image_of_immersion_tb hdom'_o hbase_cd' hbase_bij' hAo
          (hAeq ▸ (image_mono fun _ hp => fun j => (hp.2 j).le).trans hsub_dom')).mem_nhds hB)
        (hAeq ▸ subset_union_left.trans subset_union_left)
    · rcases mem_iUnion.mp hT with ⟨j, hj⟩
      have hTs : modelPuncturedTorus4DInt ⊆ S.torusOpenDom j := by
        rintro _ ⟨⟨q, v⟩, ⟨h1, _⟩, rfl⟩
        exact S.torus_subset_dom j ⟨(q, v), ⟨le_of_lt (show (1 / 16 : ℝ) < _ from h1), mem_univ _⟩, rfl⟩
      exact Filter.mem_of_superset
        ((isOpen_image_of_immersion_tb (S.isOpen_torusOpenDom j) (S.contMDiffOn_torusMap j)
          (S.bij_fderiv_torusMap j) isOpen_modelPuncturedTorus4DInt_tb hTs).mem_nhds hj)
        (fun _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy⟩)))
    · let K_out_dom : Set StandardHandle := {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖}
      have hKout_sub : K_out_dom ⊆ puncturedDiscBase g hg := fun p hp =>
        outerAnnulus_subset_puncturedDiscBase g hg
          (show (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ by have hp' : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := hp; linarith)
      let K_out : Set M := S.baseMap '' (handleToEuc4 '' K_out_dom)
      have hKout_cl : IsClosed K_out :=
        (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
          isEmbedding_handleToEuc4.continuous).image_of_continuousOn
            (S.contMDiffOn_baseMap.continuousOn.mono ((image_mono hKout_sub).trans S.base_subset_dom))).isClosed
      have hx_in : x ∈ S.toThickened.intSet \ K_out := by
        refine ⟨hint'_sub_S (Or.inr hS), ?_⟩
        rcases mem_iUnion.mp hS with ⟨j, _, ⟨p, ⟨hps, _⟩, rfl⟩, rfl⟩
        rintro ⟨_, ⟨q, hq, rfl⟩, hEq⟩
        change S.baseMap (handleToEuc4 q) = S.baseMap (G (handleToEuc4 p)) at hEq
        rw [hseam_id j p hps] at hEq
        have hqp := isEmbedding_handleToEuc4.injective
          (S.injOn_base ⟨q, hKout_sub hq, rfl⟩
            ⟨p, punctureSeam_subset_puncturedDiscBase hg j hps, rfl⟩ hEq)
        have hlt := punctureBall_norm_lt_quarter hg j (le_of_eq hps)
        rw [← hqp] at hlt; linarith [show 1 / 2 ≤ ‖(q.1 : Euc2)‖ from hq]
      refine Filter.mem_of_superset ((S.toThickened.isOpen_intSet.sdiff hKout_cl).mem_nhds hx_in) ?_
      rintro y ⟨hyS, hyN⟩
      rw [S.intSet_eq] at hyS
      rcases hyS with (⟨_, ⟨q, hq, rfl⟩, rfl⟩ | hT) | hSm
      · have hqlt : ‖(q.1 : Euc2)‖ ≤ 1 / 2 := (not_le.mp fun hge => hyN ⟨_, ⟨q, hge, rfl⟩, rfl⟩).le
        exact Or.inl (Or.inl ⟨handleToEuc4 q, ⟨q, hq, rfl⟩,
          congrArg S.baseMap (hG_in _ (by simpa [handleToEuc4] using hqlt.trans (by norm_num)))⟩)
      · exact Or.inl (Or.inr hT)
      · rcases mem_iUnion.mp hSm with ⟨j, _, ⟨q, ⟨hqs, hqv⟩, rfl⟩, rfl⟩
        exact Or.inr (mem_iUnion.mpr ⟨j, handleToEuc4 q, ⟨q, ⟨hqs, hqv⟩, rfl⟩,
          congrArg S.baseMap (hseam_id j q hqs)⟩)
  have hcore_eq :
      baseMap' '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) = 0})) ∪
        ⋃ j : Fin g, S.torusMap j '' modelPuncturedTorusCore = S.toThickened.coreSurface := by
    rw [S.coreSurface_eq]; congr 1; ext y; constructor
    · rintro ⟨_, ⟨p, ⟨hp, hp0⟩, rfl⟩, rfl⟩
      have hp0' : (p.2 : Euc2) = 0 := hp0
      exact ⟨handleToEuc4 p, ⟨p, ⟨hp, hp0⟩, rfl⟩,
        congrArg S.baseMap (hG_idv _ (by
          rw [show (euc4ToEuc2Prod (handleToEuc4 p)).2 = (p.2 : Euc2) by simp [handleToEuc4], hp0', norm_zero]; exact ha0)).symm⟩
    · rintro ⟨_, ⟨p, ⟨hp, hp0⟩, rfl⟩, rfl⟩
      have hp0' : (p.2 : Euc2) = 0 := hp0
      exact ⟨handleToEuc4 p, ⟨p, ⟨hp, hp0⟩, rfl⟩,
        congrArg S.baseMap (hG_idv _ (by
          rw [show (euc4ToEuc2Prod (handleToEuc4 p)).2 = (p.2 : Euc2) by simp [handleToEuc4], hp0', norm_zero]; exact ha0))⟩
  let T' : ThickenedSurface4D b' :=
    { genus := g
      thickening := thick'
      isCompact_thickening :=
        ((((isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
          (hbase_cd'.continuousOn.mono hsub_dom')).union
          (isCompact_iUnion fun j => isCompact_modelPuncturedTorus4D_tb.image_of_continuousOn
            ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))))
      disjoint_K := S.toThickened.disjoint_K.mono_left hthick'_sub
      bdry_subset := by
        rintro _ ⟨p, rfl⟩; left
        exact ⟨handleToEuc4 p.1, ⟨p.1, outerAnnulus_subset_puncturedDiscBase g hg (by
          change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩,
          hagrees_b' p⟩
      intSet := int'
      isOpen_intSet := hint'_open
      intSet_subset := by
        rintro y ((⟨_, ⟨p, ⟨_, hpp⟩, rfl⟩, rfl⟩ | hT) | hSm)
        · exact Or.inl ⟨handleToEuc4 p, ⟨p, fun j => (hpp j).le, rfl⟩, rfl⟩
        · rcases mem_iUnion.mp hT with ⟨j, _, ⟨⟨q, v⟩, ⟨h1, _⟩, rfl⟩, rfl⟩
          exact Or.inr (mem_iUnion.mpr ⟨j, _, ⟨(q, v),
            ⟨le_of_lt (show (1 / 16 : ℝ) < _ from h1), mem_univ _⟩, rfl⟩, rfl⟩)
        · rcases mem_iUnion.mp hSm with ⟨j, _, ⟨p, ⟨hps, _⟩, rfl⟩, rfl⟩
          exact Or.inl ⟨handleToEuc4 p, ⟨p, punctureSeam_subset_puncturedDiscBase hg j hps, rfl⟩, rfl⟩
      coreSurface := S.toThickened.coreSurface
      isCompact_coreSurface := S.toThickened.isCompact_coreSurface
      coreSurface_subset := by
        rw [← hcore_eq]
        rintro y (⟨_, ⟨p, ⟨hp, _⟩, rfl⟩, rfl⟩ | hT)
        · exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
        · rcases mem_iUnion.mp hT with ⟨j, _, ⟨q, hq, rfl⟩, rfl⟩
          exact Or.inr (mem_iUnion.mpr ⟨j, _, ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, mem_univ _⟩, rfl⟩, rfl⟩)
      isSmooth2DTrace_core := S.toThickened.isSmooth2DTrace_core
      core_bdry_subset := by
        rintro y ⟨θ, -, hθ⟩
        have h0 : mapAtt ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩ =
            ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩ :=
          Subtype.ext (Prod.ext rfl (Subtype.ext hφ0))
        exact S.toThickened.core_bdry_subset ⟨θ, mem_univ _, by
          change b.map _ = y; rw [← h0]; exact hθ⟩
      basisA := S.toThickened.basisA
      basisB := S.toThickened.basisB
      basisA_subset := fun j y hy => Or.inr (mem_iUnion.mpr ⟨j, (S.basisA_subset_bdry j hy).1⟩)
      basisB_subset := fun j y hy => Or.inr (mem_iUnion.mpr ⟨j, (S.basisB_subset_bdry j hy).1⟩)
      basis_pairwiseDisjoint := S.toThickened.basis_pairwiseDisjoint }
  let S' : SmoothModelSurfaceStage4D b' :=
    { toThickened := T'
      genus_pos := hg
      baseMap := baseMap'
      baseOpenDom := baseOpenDom'
      isOpen_baseOpenDom := hdom'_o
      contMDiffOn_baseMap := hbase_cd'
      bij_fderiv_baseMap := hbase_bij'
      base_subset_dom := hsub_dom'
      injOn_base := hbase_inj'
      agrees_b := hagrees_b'
      torusMap := S.torusMap
      torusOpenDom := S.torusOpenDom
      isOpen_torusOpenDom := S.isOpen_torusOpenDom
      contMDiffOn_torusMap := S.contMDiffOn_torusMap
      bij_fderiv_torusMap := S.bij_fderiv_torusMap
      torus_subset_dom := S.torus_subset_dom
      injOn_torus := S.injOn_torus
      torus_pw_disjoint := S.torus_pw_disjoint
      seamParam := S.seamParam
      seam_glue := hseam_glue'
      base_inter_torus := hbase_inter_tor'
      thickening_eq := rfl
      intSet_eq := rfl
      coreSurface_eq := hcore_eq.symm
      basisA_subset_bdry := fun j => sdiff_subset_sdiff Subset.rfl hint'_sub_S |> (S.basisA_subset_bdry j).trans
      basisB_subset_bdry := fun j => sdiff_subset_sdiff Subset.rfl hint'_sub_S |> (S.basisB_subset_bdry j).trans
      basisA_eq := S.basisA_eq
      basisB_eq := S.basisB_eq }
  refine ⟨b', S', rfl, hthick'_U, hthick'_sub, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, ?_⟩
  intro p hp
  change S.baseMap (G (handleToEuc4 p)) = S.baseMap (handleToEuc4 p)
  rw [hG_in _ (by simpa [handleToEuc4] using hp)]

/-! ## Section 4 — Height-2 Grope Structural Disjointness Lemmas -/

/-- Basis attaching regions `basisA j ∪ basisB j` of any `SmoothModelSurfaceStage4D` are completely
disjoint from `S.baseMap '' (handleToEuc4 '' puncturedDiscBase)`. -/
theorem p3a_stage_basis_disj_baseMap {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) :
    Disjoint (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
  have hcos_le_zero (x : ℝ) (hx : |x| ≤ 1) : (rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0) 0 ≤ 0 := by
    have habs : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; nlinarith
    have hcos_pos : 0 ≤ Real.cos ((1 / 8 : ℝ) * x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_le.mp habs, Real.pi_gt_three],
        by linarith [abs_le.mp habs, Real.pi_gt_three]⟩
    simp [rotAngle2D, torusAntiE0]; linarith
  have hdist_ge_one (x : ℝ) (hx : |x| ≤ 1) :
      1 ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have hc := hcos_le_zero x hx
    rw [ft03c1_euc2_norm_sq]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero]; nlinarith
  rw [disjoint_left]; rintro y (⟨p, rfl⟩ | ⟨p, rfl⟩) hyB
  · have hmem : (S.toThickened.basisA j).map p ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) :=
      ⟨hyB, (S.basisA_subset_bdry j (mem_range_self p)).1⟩
    rw [S.base_inter_torus j] at hmem
    rcases hmem with ⟨_, ⟨q, hqs, rfl⟩, hEq⟩
    have hq_norm : ‖(q.1 : Euc2) - punctureCenter S.toThickened.genus j‖ =
        punctureRadius S.toThickened.genus := hqs
    have hq_sm : q = punctureSeamMap S.toThickened.genus S.genus_pos j
        ⟨(⟨(punctureRadius S.toThickened.genus)⁻¹ • (q.1.1 - punctureCenter S.toThickened.genus j),
          mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (punctureRadius_pos S.genus_pos).le),
              hq_norm, inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩, q.2),
          mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (punctureRadius_pos S.genus_pos).le),
              hq_norm, inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩ := by
      apply Prod.ext
      · apply Subtype.ext; change q.1.1 = punctureCenter _ j + punctureRadius _ • ((punctureRadius _)⁻¹ • _)
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
      · rfl
    rw [hq_sm, S.seam_glue j, S.basisA_eq j] at hEq
    set sp := S.seamParam j _
    have hmem_sp : torusThickMap sp.1.1.1 sp.1.2.1 q.2.1 ∈ modelPuncturedTorus4D :=
      ⟨(sp.1, q.2), ⟨sp.2.ge, trivial⟩, rfl⟩
    have hx0 : |p.1.2.1 0| ≤ 1 := (ft03c1_euc2_coord_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hmem_ba : torusBasisAMap p ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0])⟩),
        ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusBaseE0,
          mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0])⟩),
        ⟨?_, trivial⟩, rfl⟩
      have hge := hdist_ge_one (p.1.2.1 0) hx0
      change (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
    have hzeq := S.injOn_torus j hmem_sp hmem_ba hEq
    have hφ_eq := congrArg torusThickInvPhi hzeq
    have hinv1 := (ft03c2_torusThickInv_leftInverse (v := q.2.1)
      (mem_sphere_zero_iff_norm.mp sp.1.1.2) (mem_sphere_zero_iff_norm.mp sp.1.2.2)
      (by linarith [mem_closedBall_zero_iff.mp q.2.2])).2.1
    have hinv2 := (ft03c2_torusThickInv_leftInverse (θ := p.1.1.1)
      (φ := rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0)
      (v := rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusBaseE0)
      (mem_sphere_zero_iff_norm.mp p.2)
      (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0])
      (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]; norm_num)).2.1
    simp only [torusBasisAMap] at hφ_eq
    rw [hinv1, hinv2] at hφ_eq
    have hge1 : 1 ≤ ‖sp.1.2.1 - torusBaseE0‖ ^ 2 := hφ_eq ▸ hdist_ge_one (p.1.2.1 0) hx0
    have heq16 : ‖sp.1.1.1 - torusBaseE0‖ ^ 2 + ‖sp.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
    nlinarith [sq_nonneg ‖sp.1.1.1 - torusBaseE0‖]
  · have hmem : (S.toThickened.basisB j).map p ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) :=
      ⟨hyB, (S.basisB_subset_bdry j (mem_range_self p)).1⟩
    rw [S.base_inter_torus j] at hmem
    rcases hmem with ⟨_, ⟨q, hqs, rfl⟩, hEq⟩
    have hq_norm : ‖(q.1 : Euc2) - punctureCenter S.toThickened.genus j‖ =
        punctureRadius S.toThickened.genus := hqs
    have hq_sm : q = punctureSeamMap S.toThickened.genus S.genus_pos j
        ⟨(⟨(punctureRadius S.toThickened.genus)⁻¹ • (q.1.1 - punctureCenter S.toThickened.genus j),
          mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (punctureRadius_pos S.genus_pos).le),
              hq_norm, inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩, q.2),
          mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (punctureRadius_pos S.genus_pos).le),
              hq_norm, inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩ := by
      apply Prod.ext
      · apply Subtype.ext; change q.1.1 = punctureCenter _ j + punctureRadius _ • ((punctureRadius _)⁻¹ • _)
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
      · rfl
    rw [hq_sm, S.seam_glue j, S.basisB_eq j] at hEq
    set sp := S.seamParam j _
    have hmem_sp : torusThickMap sp.1.1.1 sp.1.2.1 q.2.1 ∈ modelPuncturedTorus4D :=
      ⟨(sp.1, q.2), ⟨sp.2.ge, trivial⟩, rfl⟩
    have hx0 : |p.1.2.1 0| ≤ 1 := (ft03c1_euc2_coord_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hmem_bb : torusBasisBMap p ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0])⟩, ⟨p.1.1.1, p.2⟩),
        ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusAntiE0,
          mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0])⟩),
        ⟨?_, trivial⟩, rfl⟩
      have hge := hdist_ge_one (p.1.2.1 0) hx0
      change (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
        ‖p.1.1.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
    have hzeq := S.injOn_torus j hmem_sp hmem_bb hEq
    have hθ_eq := congrArg torusThickInvTheta hzeq
    have hinv1 := (ft03c2_torusThickInv_leftInverse (v := q.2.1)
      (mem_sphere_zero_iff_norm.mp sp.1.1.2) (mem_sphere_zero_iff_norm.mp sp.1.2.2)
      (by linarith [mem_closedBall_zero_iff.mp q.2.2])).1
    have hinv2 := (ft03c2_torusThickInv_leftInverse
      (θ := rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0)
      (φ := p.1.1.1)
      (v := rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusAntiE0)
      (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp p.2)
      (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]; norm_num)).1
    simp only [torusBasisBMap] at hθ_eq
    rw [hinv1, hinv2] at hθ_eq
    have hge1 : 1 ≤ ‖sp.1.1.1 - torusBaseE0‖ ^ 2 := hθ_eq ▸ hdist_ge_one (p.1.2.1 0) hx0
    have heq16 : ‖sp.1.1.1 - torusBaseE0‖ ^ 2 + ‖sp.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
    nlinarith [sq_nonneg ‖sp.1.2.1 - torusBaseE0‖]

private lemma p3a_heightOne_bodyCarrier_eq {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G1 : SmoothModelGrope4D b 1) :
    G1.bodyCarrier = G1.stage.toThickened.thickening := by
  apply Subset.antisymm
  · exact union_subset (union_subset Subset.rfl (iUnion_subset G1.stage.toThickened.basisA_subset))
      (iUnion_subset G1.stage.toThickened.basisB_subset)
  · exact subset_union_left.trans subset_union_left

/-- Stage-2 children thickenings of a height-2 grope are pairwise disjoint across `Fin g₁ ⊕ Fin g₁`. -/
theorem p3a_height2_children_pw_disjoint {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G : SmoothModelGrope4D b 2) :
    Pairwise fun (x y : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) =>
      Disjoint
        (Sum.elim (fun j => (G.childA j).stage.toThickened.thickening)
          (fun j => (G.childB j).stage.toThickened.thickening) x)
        (Sum.elim (fun j => (G.childA j).stage.toThickened.thickening)
          (fun j => (G.childB j).stage.toThickened.thickening) y) := by
  intro x y hne
  have h1 := G.child_body_pw hne
  cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr, p3a_heightOne_bodyCarrier_eq] at h1 ⊢ <;> exact h1

/-- Stage-2 child intersection with Stage 1 is strictly `basisA j₁` / `basisB j₁`. -/
theorem p3a_height2_child_inter_stage1 {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G : SmoothModelGrope4D b 2) (j₁ : Fin G.stage.toThickened.genus) :
    ((G.childA j₁).stage.toThickened.thickening ∩ G.stage.toThickened.thickening =
      range (G.stage.toThickened.basisA j₁).map) ∧
    ((G.childB j₁).stage.toThickened.thickening ∩ G.stage.toThickened.thickening =
      range (G.stage.toThickened.basisB j₁).map) :=
  ⟨p3a_heightOne_bodyCarrier_eq (G.childA j₁) ▸ G.childA_inter_stage j₁,
   p3a_heightOne_bodyCarrier_eq (G.childB j₁) ▸ G.childB_inter_stage j₁⟩

/-- Any leaf cap of `G : P1BStep3OutletHeight2Grope` is completely disjoint from Stage-1 thickening! -/
theorem p3a_height2_leaf_disj_stage1
    {orient : SmoothOrientation4D M} {K_obs : Set M}
    {g : FramedCircle} {ψ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g ψ)
    (i : GropeLeafCapIndex G.grope) :
    Disjoint (range (gropeLeafCap G.grope i).disc.framing) G.grope.stage.toThickened.thickening := by
  rw [disjoint_left]; rintro _ ⟨p, rfl⟩ hyS1
  by_cases hp : (p.1 : Euc2) ∈ OpenD2
  · exact disjoint_left.mp (G.leaf_open_body i) ⟨p, hp, rfl⟩
      (Or.inl (Or.inl hyS1))
  · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
    have hb : (gropeLeafCap G.grope i).disc.framing p ∈ range (gropeLeafBoundary G.grope i).map :=
      ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((gropeLeafCap G.grope i).disc.agrees_boundary _).symm⟩
    rcases i with ⟨j₁, ⟨j₂, ⟨⟩ | ⟨⟩⟩ | ⟨j₂, ⟨⟩ | ⟨⟩⟩⟩
    · have hS2 : (gropeLeafCap G.grope ⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩).disc.framing p ∈
          (G.grope.childA j₁).stage.toThickened.thickening :=
        (G.grope.childA j₁).stage.toThickened.basisA_subset j₂ hb
      have hint : (gropeLeafCap G.grope ⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩).disc.framing p ∈
          range (G.grope.stage.toThickened.basisA j₁).map :=
        (p3a_height2_child_inter_stage1 G.grope j₁).1 ▸ ⟨hS2, hyS1⟩
      exact disjoint_left.mp ((G.grope.childA j₁).stage.torus_disjoint_bdry j₂)
        ((G.grope.childA j₁).stage.basisA_subset_bdry j₂ hb).1 hint
    · have hS2 : (gropeLeafCap G.grope ⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩).disc.framing p ∈
          (G.grope.childA j₁).stage.toThickened.thickening :=
        (G.grope.childA j₁).stage.toThickened.basisB_subset j₂ hb
      have hint : (gropeLeafCap G.grope ⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩).disc.framing p ∈
          range (G.grope.stage.toThickened.basisA j₁).map :=
        (p3a_height2_child_inter_stage1 G.grope j₁).1 ▸ ⟨hS2, hyS1⟩
      exact disjoint_left.mp ((G.grope.childA j₁).stage.torus_disjoint_bdry j₂)
        ((G.grope.childA j₁).stage.basisB_subset_bdry j₂ hb).1 hint
    · have hS2 : (gropeLeafCap G.grope ⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩).disc.framing p ∈
          (G.grope.childB j₁).stage.toThickened.thickening :=
        (G.grope.childB j₁).stage.toThickened.basisA_subset j₂ hb
      have hint : (gropeLeafCap G.grope ⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩).disc.framing p ∈
          range (G.grope.stage.toThickened.basisB j₁).map :=
        (p3a_height2_child_inter_stage1 G.grope j₁).2 ▸ ⟨hS2, hyS1⟩
      exact disjoint_left.mp ((G.grope.childB j₁).stage.torus_disjoint_bdry j₂)
        ((G.grope.childB j₁).stage.basisA_subset_bdry j₂ hb).1 hint
    · have hS2 : (gropeLeafCap G.grope ⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩).disc.framing p ∈
          (G.grope.childB j₁).stage.toThickened.thickening :=
        (G.grope.childB j₁).stage.toThickened.basisB_subset j₂ hb
      have hint : (gropeLeafCap G.grope ⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩).disc.framing p ∈
          range (G.grope.stage.toThickened.basisB j₁).map :=
        (p3a_height2_child_inter_stage1 G.grope j₁).2 ▸ ⟨hS2, hyS1⟩
      exact disjoint_left.mp ((G.grope.childB j₁).stage.torus_disjoint_bdry j₂)
        ((G.grope.childB j₁).stage.basisB_subset_bdry j₂ hb).1 hint

/-- Any leaf cap of `G : P1BStep3OutletHeight2Grope` meets a Stage-2 child `S₂` ONLY along `S₂`'s
`basisA j₂ ∪ basisB j₂`! -/
theorem p3a_height2_leaf_inter_childA
    {orient : SmoothOrientation4D M} {K_obs : Set M}
    {g : FramedCircle} {ψ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g ψ)
    (i : GropeLeafCapIndex G.grope) (j₁ : Fin G.grope.stage.toThickened.genus) :
    ∀ y ∈ range (gropeLeafCap G.grope i).disc.framing,
      y ∈ (G.grope.childA j₁).stage.toThickened.thickening →
      ∃ j₂ : Fin (G.grope.childA j₁).stage.toThickened.genus,
        y ∈ range ((G.grope.childA j₁).stage.toThickened.basisA j₂).map ∪
          range ((G.grope.childA j₁).stage.toThickened.basisB j₂).map := by
  rintro _ ⟨p, rfl⟩ hyS2
  by_cases hp : (p.1 : Euc2) ∈ OpenD2
  · exact (disjoint_left.mp (G.leaf_open_body i) ⟨p, hp, rfl⟩
      (Or.inl (Or.inr (mem_iUnion.mpr ⟨j₁, Or.inl (Or.inl hyS2)⟩)))).elim
  · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
    have hb : (gropeLeafCap G.grope i).disc.framing p ∈ range (gropeLeafBoundary G.grope i).map :=
      ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((gropeLeafCap G.grope i).disc.agrees_boundary _).symm⟩
    rcases i with ⟨j₁', ⟨j₂, ⟨⟩ | ⟨⟩⟩ | ⟨j₂, ⟨⟩ | ⟨⟩⟩⟩
    · by_cases hEq : j₁' = j₁
      · subst hEq; exact ⟨j₂, Or.inl hb⟩
      · exact (disjoint_left.mp (p3a_height2_children_pw_disjoint G.grope (by simp [hEq] : Sum.inl j₁' ≠ Sum.inl j₁))
          ((G.grope.childA j₁').stage.toThickened.basisA_subset j₂ hb) hyS2).elim
    · by_cases hEq : j₁' = j₁
      · subst hEq; exact ⟨j₂, Or.inr hb⟩
      · exact (disjoint_left.mp (p3a_height2_children_pw_disjoint G.grope (by simp [hEq] : Sum.inl j₁' ≠ Sum.inl j₁))
          ((G.grope.childA j₁').stage.toThickened.basisB_subset j₂ hb) hyS2).elim
    · exact (disjoint_left.mp (p3a_height2_children_pw_disjoint G.grope (by simp : Sum.inr j₁' ≠ Sum.inl j₁))
        ((G.grope.childB j₁').stage.toThickened.basisA_subset j₂ hb) hyS2).elim
    · exact (disjoint_left.mp (p3a_height2_children_pw_disjoint G.grope (by simp : Sum.inr j₁' ≠ Sum.inl j₁))
        ((G.grope.childB j₁').stage.toThickened.basisB_subset j₂ hb) hyS2).elim

/-- Any leaf cap of `G : P1BStep3OutletHeight2Grope` meets a Stage-2 childB `S₂` ONLY along `S₂`'s
`basisA j₂ ∪ basisB j₂`! -/
theorem p3a_height2_leaf_inter_childB
    {orient : SmoothOrientation4D M} {K_obs : Set M}
    {g : FramedCircle} {ψ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g ψ)
    (i : GropeLeafCapIndex G.grope) (j₁ : Fin G.grope.stage.toThickened.genus) :
    ∀ y ∈ range (gropeLeafCap G.grope i).disc.framing,
      y ∈ (G.grope.childB j₁).stage.toThickened.thickening →
      ∃ j₂ : Fin (G.grope.childB j₁).stage.toThickened.genus,
        y ∈ range ((G.grope.childB j₁).stage.toThickened.basisA j₂).map ∪
          range ((G.grope.childB j₁).stage.toThickened.basisB j₂).map := by
  rintro _ ⟨p, rfl⟩ hyS2
  by_cases hp : (p.1 : Euc2) ∈ OpenD2
  · exact (disjoint_left.mp (G.leaf_open_body i) ⟨p, hp, rfl⟩
      (Or.inr (mem_iUnion.mpr ⟨j₁, Or.inl (Or.inl hyS2)⟩))).elim
  · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
    have hb : (gropeLeafCap G.grope i).disc.framing p ∈ range (gropeLeafBoundary G.grope i).map :=
      ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((gropeLeafCap G.grope i).disc.agrees_boundary _).symm⟩
    rcases i with ⟨j₁', ⟨j₂, ⟨⟩ | ⟨⟩⟩ | ⟨j₂, ⟨⟩ | ⟨⟩⟩⟩
    · exact (disjoint_left.mp (p3a_height2_children_pw_disjoint G.grope (by simp : Sum.inl j₁' ≠ Sum.inr j₁))
        ((G.grope.childA j₁').stage.toThickened.basisA_subset j₂ hb) hyS2).elim
    · exact (disjoint_left.mp (p3a_height2_children_pw_disjoint G.grope (by simp : Sum.inl j₁' ≠ Sum.inr j₁))
        ((G.grope.childA j₁').stage.toThickened.basisB_subset j₂ hb) hyS2).elim
    · by_cases hEq : j₁' = j₁
      · subst hEq; exact ⟨j₂, Or.inl hb⟩
      · exact (disjoint_left.mp (p3a_height2_children_pw_disjoint G.grope (by simp [hEq] : Sum.inr j₁' ≠ Sum.inr j₁))
          ((G.grope.childB j₁').stage.toThickened.basisA_subset j₂ hb) hyS2).elim
    · by_cases hEq : j₁' = j₁
      · subst hEq; exact ⟨j₂, Or.inr hb⟩
      · exact (disjoint_left.mp (p3a_height2_children_pw_disjoint G.grope (by simp [hEq] : Sum.inr j₁' ≠ Sum.inr j₁))
          ((G.grope.childB j₁').stage.toThickened.basisB_subset j₂ hb) hyS2).elim

/-- Every `basisA/B` of a `SmoothModelSurfaceStage4D` is disjoint from `coreSurface` and `torusInt`. -/
theorem p3a_stage_basis_disj_core_and_int {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) :
    Disjoint (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
      S.toThickened.coreSurface ∧
    (∀ l : Fin S.toThickened.genus,
      Disjoint (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
        (S.torusMap l '' modelPuncturedTorus4DInt)) :=
  ⟨ft03c2b1b_basis_disj_coreSurface S j, fun l => ft03c2b1b_basis_disj_torusInt S j l⟩

end GuardThinAndLeafClear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p3a_leafCap_thinInterior_into_open
#print axioms Poincare4DModern.Core.p3a_clear_height2Grope_all_leafCaps_guardOnly
#print axioms Poincare4DModern.Core.p3a_surfaceStage_thinOuterCollar_into_open
#print axioms Poincare4DModern.Core.p3a_stage_basis_disj_baseMap
#print axioms Poincare4DModern.Core.p3a_height2_children_pw_disjoint
#print axioms Poincare4DModern.Core.p3a_height2_child_inter_stage1
#print axioms Poincare4DModern.Core.p3a_height2_leaf_disj_stage1
#print axioms Poincare4DModern.Core.p3a_height2_leaf_inter_childA
#print axioms Poincare4DModern.Core.p3a_height2_leaf_inter_childB
#print axioms Poincare4DModern.Core.p3a_stage_basis_disj_core_and_int
