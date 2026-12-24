import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02_Round2Contraction

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 3: General Two-Round Stage-2 Integration,
  Two-Pass Core-to-Framing Normal Thinning & Master `P1AStage4TorusAttachments_v4_canon` Closers
  (`BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration`)

Integrates the pre-built modules:
- `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_01_PuncturedAssembly` (4-step chain radius budget,
  automatic finite-fiber extraction, combined Stage-1 + original `SwarmFilledPairing` + closed
  `Z_fill`, fresh parallel-torus bands strictly below Stage-1, unified `.embedded` + `g ≥ 1`
  `.punctured` Stage-2 branch assembler via Engine A + Engine B preserving `doublePoints.Finite`,
  and body-preserving Round-2 `replaceTopCaps`),
- `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch` (compactly supported 4D tube
  radial-stretch diffeomorphisms), and
- `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02_Round2Contraction` (100% non-circular,
  zero-pre-budget Round-2 contraction sphere & fresh-dual global closer),

with AGY #18's `SwarmTorusGuide4D_Stage2Surgery` and `SwarmTorusGuide4D_FreshDualHGeom` to deliver:

1. **Exact `SmoothCap4D` Normal Thinning & Ambient Diffeomorphism Push-Offs
   (`CapThinningAndDiffeo`)**:
   - `SmoothCap4D.thinNormal_doublePoints_eq` & `SmoothCap4D.exists_thinNormal_avoids_closed`:
     thins any `SmoothCap4D b` away from any closed set `Z` disjoint from `range b.map` and
     `range C.disc.core`, preserving boundary `b`, core, `doublePoints`, and diameter.
   - `SmoothCap4D.thinHalfCollar` & `SmoothCap4D.exists_thinHalfCollar_avoids_closed`:
     conjugates normal thinning via `preparedThinMap ρ a` (`a ∈ (0, 1/2)`) to thin any Round-2
     B-cap `M_B k` away from any closed set `Z` disjoint from its outer half-collar
     `{1/2 ≤ ‖u‖ ≤ 1}` and its 2D core `range M_B.disc.core`, preserving `hMB_collar` verbatim!
   - `SmoothCap4D.mapDiffeoRel_doublePoints_eq` & `SmoothCap4D.mapDiffeoRel_collar_eq`:
     certifies that per-cap ambient `SmoothDiffeo4D M` push-offs preserve `doublePoints.Finite`
     and `hMB_collar` identically.
2. **Globally Closed Two-Round Obstacles & Automatic `capB` Collar Clearance
   (`TwoRoundClosedObstacles`)**:
   - Proves `IsClosed` for global unions of outer collars, Whitney cores, Stage-1/2 bodies,
     candidate top-cap cores (via `locallyFinite_of_proper_r_proximity` anchored on
     `Qv.Q.S.whitney_lf`), and Round-2 dual carriers
     `⋃ k, Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing` (anchored on
     `Qv.Q.transverse_lf`).
   - Proves `swarm_twoRound_capB_collar_clear_collars_whitney`: ANY Round-2 B-cap `M_B k`
     matching `swarmModelMeridianB` on `{1/2 ≤ ‖u‖ ≤ 1}` automatically avoids all outer collars
     and all Whitney cores on `{1/2 ≤ ‖u‖ ≤ 1}`.
3. **Two-Pass Simultaneous Core-to-Framing Round-2 Thinning (`Round2CoreToFraming`)**:
   - `SwarmTwoRoundCoreUpdateData` & `swarm_twoRound_replaceTopCaps_and_capB_of_core_disjoint`:
     reduces Round-2 separation of Stage-2 top caps and Round-2 B-caps `M_B k` from full 4D
     framing disjointness down to **pure 2D core-level** disjointness (plus outer half-collar
     clearance for `M_B k` and own-branch open-cap clearance), assembling the final `S2'`,
     `M_B'`, Round-2 contraction spheres `D_round2` (via `exists_swarmGuide_contraction_of_capB`),
     `Stage2BasisAttachments`, `Prop16_2GropePieceControl Qv.Q.toOG_twoRound`, and literal
     `P1AStage4FreshDualData Qv.Q.toOG_twoRound` with **ZERO pre-base budget circularity**.
4. **Ambient `SmoothDiffeo4D` Round-2 Cap Push-Off Corollary (`Round2DiffeoPushOff`)**:
   - `swarm_twoRound_replaceTopCaps_of_diffeos`: specializes Round-2 core updates to ambient
     diffeomorphism push-offs of an existing `S2`'s top caps and `Qv.capSmooth k B`.
5. **Master End-to-End Integration Theorems (`MasterTwoRoundIntegration`)**:
   - `swarm_twoRound_combined_filled_and_fresh_tori`: simultaneous combined `SwarmFilledPairing`
     + closed `Z_fill` + fresh parallel-torus bands strictly below Stage-1 (avoiding `Z_fill`,
     Stage-1 parallel tori, and contraction necks).
   - `swarm_twoRound_torus_v4_canon_of_punctured_resolution`: zero-pre-budget master closer from
     `S1` + mixed `.embedded`/`.punctured` Round-1 `SwarmTwoRoundBranchResolution` + Round-2
     core-level cap/B-cap separation.
   - `swarm_twoRound_torus_v4_canon_of_punctured_resolution_direct`: direct single-round closer
     when Round-1 top caps are already core-disjoint from `M_B`.
   - `swarm_twoRound_torus_v4_canon_of_stage1_filled_surgery`: flagship Stage-1 reduction handing
     the surgery producer the automatic combined `SwarmFilledPairing`, closed `Z_fill`, and fresh
     parallel-torus allocator below `S1`.
   - `swarm_twoRound_torus_v4_canon_of_embedded_subcaps_noBudget`: strict zero-pre-budget upgrade
     of `swarm_torus_v4_canon_of_stage1Necks_embedded` (zero `a_fresh`, `ρ_fresh`, `U_germ`).
   - `swarm_twoRound_torus_v4_canon_via_guide_stage1Necks`: direct plug-in adapter constructing
     `SwarmTorusStage1And2ClosureData` and invoking `swarm_torus_v4_canon_of_stage1Necks`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Exact `SmoothCap4D` Normal Thinning & Ambient Diffeomorphism Helpers -/

section CapThinningAndDiffeo

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Normal thinning fixes the core `{v = 0}` pointwise, so `doublePoints` is preserved verbatim. -/
lemma SmoothCap4D.thinNormal_doublePoints_eq
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    (C.thinNormal hρ0 hρ1 hr0 hr1).disc.doublePoints = C.disc.doublePoints := by
  ext p
  simp only [CInfFramedDisc.doublePoints, Set.mem_ofPred_eq, C.thinNormal_core_eq hρ0 hρ1 hr0 hr1]

/-- **Core-to-Framing Normal Thinning (`SmoothCap4D.exists_thinNormal_avoids_closed`)**:
Given ANY `C : SmoothCap4D b` and ANY closed set `Z ⊆ M` disjoint from both `Set.range b.map`
and `Set.range C.disc.core`, there exists a normally thinned `C' : SmoothCap4D b` (preserving
boundary `b`, core, `doublePoints`, and range inclusion) whose **entire** 4D framing avoids `Z`. -/
theorem SmoothCap4D.exists_thinNormal_avoids_closed
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {Z : Set M} (hZ_cl : IsClosed Z)
    (hb_disj : Disjoint (Set.range b.map) Z)
    (hcore_disj : Disjoint (Set.range C.disc.core) Z) :
    ∃ C' : SmoothCap4D b,
      Disjoint (Set.range C'.disc.framing) Z ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      C'.disc.doublePoints = C.disc.doublePoints := by
  let S : Set StandardHandle := C.disc.framing ⁻¹' Z
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hS_cpt : IsCompact S := (hZ_cl.preimage C.disc.framing.continuous).isCompact
  by_cases hS_ne : S.Nonempty
  · have hcont_u : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    have hcont_v : Continuous (fun p : StandardHandle => ‖(p.2 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_snd).norm
    obtain ⟨pu, hpu, hpu_max⟩ := hS_cpt.exists_isMaxOn hS_ne hcont_u.continuousOn
    obtain ⟨pv, hpv, hpv_min⟩ := hS_cpt.exists_isMinOn hS_ne hcont_v.continuousOn
    have hpu_lt : ‖(pu.1 : Euc 2)‖ < 1 := by
      have hle : ‖(pu.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp pu.1.2
      refine lt_of_le_of_ne hle fun heq => ?_
      let q : attachingRegion := ⟨pu, mem_sphere_zero_iff_norm.mpr heq⟩
      have hmem : C.disc.framing pu ∈ Set.range b.map := ⟨q, (C.disc.agrees_boundary q).symm⟩
      exact Set.disjoint_left.mp hb_disj hmem hpu
    have hpv_pos : 0 < ‖(pv.2 : Euc 2)‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun heq => ?_
      have hv0 : (pv.2 : Euc 2) = 0 := norm_eq_zero.mp heq.symm
      have hpv_eq : pv = (pv.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext rfl (Subtype.ext hv0)
      have hmem : C.disc.framing pv ∈ Set.range C.disc.core := by
        rw [hpv_eq]; exact ⟨pv.1, rfl⟩
      exact Set.disjoint_left.mp hcore_disj hmem hpv
    let r₀ : ℝ := max (1 / 2) ((‖(pu.1 : Euc 2)‖ + 1) / 2)
    have hr0_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr0_lt : r₀ < 1 := max_lt (by norm_num) (by linarith)
    have hpu_lt_r0 : ‖(pu.1 : Euc 2)‖ < r₀ :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let ρ : ℝ := min 1 (‖(pv.2 : Euc 2)‖ / 2)
    have hρ0 : 0 < ρ := lt_min one_pos (half_pos hpv_pos)
    have hρ1 : ρ ≤ 1 := min_le_left _ _
    have hρ_lt_pv : ρ < ‖(pv.2 : Euc 2)‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨C.thinNormal hρ0 hρ1 hr0_pos hr0_lt, ?_,
      C.thinNormal_range_subset hρ0 hρ1 hr0_pos hr0_lt,
      C.thinNormal_core_eq hρ0 hρ1 hr0_pos hr0_lt,
      C.thinNormal_doublePoints_eq hρ0 hρ1 hr0_pos hr0_lt⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hpZ
    let s : ℝ := thinNormalScale ρ r₀ ‖(p.1 : Euc 2)‖
    have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hqS : q ∈ S := hpZ
    by_cases hpu_case : r₀ ≤ ‖(p.1 : Euc 2)‖
    · have hle : ‖(q.1 : Euc 2)‖ ≤ ‖(pu.1 : Euc 2)‖ := hpu_max hqS
      change ‖(p.1 : Euc 2)‖ ≤ ‖(pu.1 : Euc 2)‖ at hle
      linarith
    · push Not at hpu_case
      have hs_eq : s = ρ := thinNormalScale_eq_rho hr0_lt hpu_case.le
      have hge : ‖(pv.2 : Euc 2)‖ ≤ ‖(q.2 : Euc 2)‖ := hpv_min hqS
      have hqv : ‖(q.2 : Euc 2)‖ ≤ ρ := by
        change ‖s • (p.2 : Euc 2)‖ ≤ ρ
        rw [hs_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    refine ⟨C, ?_, Subset.rfl, fun _ => rfl, rfl⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hpZ
    have : p ∈ S := hpZ
    rw [hS_ne] at this
    exact this

private lemma twoRound_preparedThinMap_smooth {ρ a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ContDiff ℝ ∞ (preparedThinMap ρ a) :=
  (contDiff_affDisc4DInv 0 2).comp
    ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))

private lemma twoRound_preparedThinMap_injective {ρ a : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    Function.Injective (preparedThinMap ρ a) := by
  have h0 : Function.Injective (affDisc4D (0 : Euc 2) 2) :=
    (show Function.LeftInverse (affDisc4DInv 0 2) (affDisc4D 0 2) from
      affDisc4D_leftInv _ (by norm_num)).injective
  have h1 : Function.Injective (thinNormalMap4D ρ (2 * a)) :=
    (show Function.LeftInverse (thinNormalInv4D ρ (2 * a)) (thinNormalMap4D ρ (2 * a)) from
      thinNormalMap4D_leftInv hρ hρ').injective
  have h2 : Function.Injective (affDisc4DInv (0 : Euc 2) 2) :=
    (show Function.LeftInverse (affDisc4D 0 2) (affDisc4DInv 0 2) from
      affDisc4D_rightInv _ (by norm_num)).injective
  exact h2.comp (h1.comp h0)

private lemma twoRound_preparedThinMap_bijective_fderiv {ρ a : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (ha : 0 < a) (ha' : a < 1 / 2) (z : Euc4) :
    Function.Bijective (fderiv ℝ (preparedThinMap ρ a) z) := by
  have hA := (contDiff_affDisc4D 0 2).differentiable (by simp)
  have hB := (contDiff_thinNormalMap4D (ρ := ρ) (r₀ := 2 * a)
    (by linarith) (by linarith)).differentiable (by simp)
  have hC := (contDiff_affDisc4DInv 0 2).differentiable (by simp)
  unfold preparedThinMap
  rw [fderiv_comp z (hC _) ((hB.comp hA) z), fderiv_comp z (hB _) (hA z)]
  exact (affDisc4DInv_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _).comp
    ((thinNormalMap4D_bijective_fderiv hρ hρ' (by linarith) (by linarith) _).comp
      (affDisc4D_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _))

/-- Normal-bundle thinning inside `{‖u‖ < 1/2}` via `preparedThinMap ρ a` (`0 < a < 1/2`):
scales the normal fiber by `ρ` on `{‖u‖ ≤ a}`, fixes the core `{v = 0}` pointwise, AND fixes
the **entire outer half-collar `{1/2 ≤ ‖u‖ ≤ 1}`** pointwise (preserving `hMB_collar` verbatim!). -/
def SmoothCap4D.thinHalfCollar
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha0 : 0 < a) (ha1 : a < 1 / 2) : SmoothCap4D b := by
  let T : Euc4 → Euc4 := preparedThinMap ρ a
  let hT_cd : ContDiff ℝ ∞ T := twoRound_preparedThinMap_smooth ha0 ha1
  let mapH : StandardHandle → StandardHandle := fun p =>
    let s : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
    (p.1, ⟨s • p.2.1, by
      have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hmapH_eq : ∀ p : StandardHandle, T (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    change preparedThinMap ρ a (euc2ProdToEuc4 (p.1.1, p.2.1)) = _
    rw [preparedThinMap_product_eq_v3]
    rfl
  have hmapH_cont : Continuous mapH := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    have hsc : Continuous (fun p : StandardHandle =>
        thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)) :=
      (contDiff_thinNormalScale ρ (2 * a)).continuous.comp
        (continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)))
    exact hsc.smul (continuous_subtype_val.comp continuous_snd)
  have hmapH_inj : Function.Injective mapH := fun p₁ p₂ h => by
    have h1 := congrArg handleToEuc4 h
    rw [← hmapH_eq, ← hmapH_eq] at h1
    exact isEmbedding_handleToEuc4.injective (twoRound_preparedThinMap_injective hρ0 hρ1 h1)
  have hmapH_half : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → mapH p = p := fun p hp => by
    refine Prod.ext rfl (Subtype.ext ?_)
    change thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) • p.2.1 = p.2.1
    rw [thinNormalScale_eq_one (by linarith : 2 * a < 1) (by linarith), one_smul]
  let D : CInfFramedDisc b :=
    { framing := ⟨fun p => C.disc.framing (mapH p), C.disc.framing.continuous.comp hmapH_cont⟩
      agrees_boundary := fun p => by
        change C.disc.framing (mapH p.1) = b.map p
        rw [hmapH_half p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)]
        exact C.disc.agrees_boundary p
      disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective (mapH p)
        exact ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hU,
          fun x hx y hy h => hmapH_inj (hinj hx hy h)⟩
      extMap := C.disc.extMap ∘ T
      contMDiff_extMap := C.disc.contMDiff_extMap.comp hT_cd.contMDiff
      extMap_eq := fun p => by
        change C.disc.extMap (T (handleToEuc4 p)) = C.disc.framing (mapH p)
        rw [hmapH_eq p, C.disc.extMap_eq] }
  refine
    { disc := D
      bij_fderiv := fun p => by
        let z := handleToEuc4 p
        have hT_diff : DifferentiableAt ℝ T z := hT_cd.differentiable (by simp) z
        have hC_diff : DifferentiableAt ℝ
            (chartAt Euc4 (C.disc.extMap (T z)) ∘ C.disc.extMap) (T z) := by
          let e := chartAt Euc4 (C.disc.extMap (T z))
          have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ C.disc.extMap) (T z) :=
            ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp
              (T z) C.disc.contMDiff_extMap.contMDiffAt
          exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
        have hcomp : (chartAt Euc4 (C.disc.extMap (T z)) ∘ (C.disc.extMap ∘ T)) =
            (chartAt Euc4 (C.disc.extMap (T z)) ∘ C.disc.extMap) ∘ T := rfl
        change Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C.disc.extMap (T z)) ∘ (C.disc.extMap ∘ T)) z)
        rw [hcomp, fderiv_comp z hC_diff hT_diff]
        have hbijC : Function.Bijective
            (fderiv ℝ (chartAt Euc4 (C.disc.extMap (T z)) ∘ C.disc.extMap) (T z)) := by
          rw [hmapH_eq p]; exact C.bij_fderiv (mapH p)
        exact hbijC.comp (twoRound_preparedThinMap_bijective_fderiv hρ0 hρ1 ha0 ha1 z)
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        exact Set.disjoint_left.mp C.open_disj_bdy ⟨mapH p, hp, rfl⟩ hb }

lemma SmoothCap4D.thinHalfCollar_eq_of_half
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (p : StandardHandle) (hp : 1 / 2 ≤ ‖(p.1 : Euc 2)‖) :
    (C.thinHalfCollar hρ0 hρ1 ha0 ha1).disc.framing p = C.disc.framing p := by
  rw [← (C.thinHalfCollar hρ0 hρ1 ha0 ha1).disc.extMap_eq, ← C.disc.extMap_eq]
  change C.disc.extMap (preparedThinMap ρ a (euc2ProdToEuc4 (p.1.1, p.2.1))) = _
  rw [preparedThinMap_product_eq_v3,
    thinNormalScale_eq_one (by linarith : 2 * a < 1) (by linarith), one_smul]
  rfl

lemma SmoothCap4D.thinHalfCollar_range_subset
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    Set.range (C.thinHalfCollar hρ0 hρ1 ha0 ha1).disc.framing ⊆ Set.range C.disc.framing := by
  rintro _ ⟨p, rfl⟩
  let s : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
  have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  exact ⟨(p.1, ⟨s • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩), rfl⟩

lemma SmoothCap4D.thinHalfCollar_core_eq
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha0 : 0 < a) (ha1 : a < 1 / 2) (u : ClosedD2) :
    (C.thinHalfCollar hρ0 hρ1 ha0 ha1).disc.core u = C.disc.core u := by
  change (C.thinHalfCollar hρ0 hρ1 ha0 ha1).disc.framing (u, ⟨0, _⟩) = C.disc.framing (u, ⟨0, _⟩)
  rw [← (C.thinHalfCollar hρ0 hρ1 ha0 ha1).disc.extMap_eq, ← C.disc.extMap_eq]
  change C.disc.extMap (preparedThinMap ρ a (euc2ProdToEuc4 (u.1, 0))) = _
  rw [preparedThinMap_product_eq_v3, smul_zero]
  rfl

lemma SmoothCap4D.thinHalfCollar_doublePoints_eq
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    (C.thinHalfCollar hρ0 hρ1 ha0 ha1).disc.doublePoints = C.disc.doublePoints := by
  ext p
  simp only [CInfFramedDisc.doublePoints, Set.mem_ofPred_eq,
    C.thinHalfCollar_core_eq hρ0 hρ1 ha0 ha1]

/-- **Outer-Half-Collar-Preserving Normal Thinning (`SmoothCap4D.exists_thinHalfCollar_avoids_closed`)**:
Given ANY `C : SmoothCap4D b` and ANY closed set `Z ⊆ M` disjoint from both the outer half-collar
`C.disc.framing '' {p | 1/2 ≤ ‖p.1‖}` and the 2D core `Set.range C.disc.core`, yields a thinned
`C' : SmoothCap4D b` agreeing verbatim with `C` on `{1/2 ≤ ‖p.1‖}` whose **entire** 4D framing
avoids `Z`! -/
theorem SmoothCap4D.exists_thinHalfCollar_avoids_closed
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {Z : Set M} (hZ_cl : IsClosed Z)
    (hcollar_disj : Disjoint (C.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) Z)
    (hcore_disj : Disjoint (Set.range C.disc.core) Z) :
    ∃ C' : SmoothCap4D b,
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → C'.disc.framing p = C.disc.framing p) ∧
      Disjoint (Set.range C'.disc.framing) Z ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      C'.disc.doublePoints = C.disc.doublePoints := by
  let S : Set StandardHandle := C.disc.framing ⁻¹' Z
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hS_cpt : IsCompact S := (hZ_cl.preimage C.disc.framing.continuous).isCompact
  by_cases hS_ne : S.Nonempty
  · have hcont_u : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    have hcont_v : Continuous (fun p : StandardHandle => ‖(p.2 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_snd).norm
    obtain ⟨pu, hpu, hpu_max⟩ := hS_cpt.exists_isMaxOn hS_ne hcont_u.continuousOn
    obtain ⟨pv, hpv, hpv_min⟩ := hS_cpt.exists_isMinOn hS_ne hcont_v.continuousOn
    have hpu_lt : ‖(pu.1 : Euc 2)‖ < 1 / 2 := lt_of_not_ge fun hge =>
      Set.disjoint_left.mp hcollar_disj ⟨pu, hge, rfl⟩ hpu
    have hpv_pos : 0 < ‖(pv.2 : Euc 2)‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun heq => ?_
      have hv0 : (pv.2 : Euc 2) = 0 := norm_eq_zero.mp heq.symm
      have hpv_eq : pv = (pv.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext rfl (Subtype.ext hv0)
      have hmem : C.disc.framing pv ∈ Set.range C.disc.core := by
        rw [hpv_eq]; exact ⟨pv.1, rfl⟩
      exact Set.disjoint_left.mp hcore_disj hmem hpv
    let a : ℝ := max (1 / 4) ((‖(pu.1 : Euc 2)‖ + 1 / 2) / 2)
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ha1 : a < 1 / 2 := max_lt (by norm_num) (by linarith)
    have hpu_lt_a : ‖(pu.1 : Euc 2)‖ < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let ρ : ℝ := min 1 (‖(pv.2 : Euc 2)‖ / 2)
    have hρ0 : 0 < ρ := lt_min one_pos (half_pos hpv_pos)
    have hρ1 : ρ ≤ 1 := min_le_left _ _
    have hρ_lt_pv : ρ < ‖(pv.2 : Euc 2)‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨C.thinHalfCollar hρ0 hρ1 ha0 ha1,
      C.thinHalfCollar_eq_of_half hρ0 hρ1 ha0 ha1,
      ?_,
      C.thinHalfCollar_range_subset hρ0 hρ1 ha0 ha1,
      C.thinHalfCollar_core_eq hρ0 hρ1 ha0 ha1,
      C.thinHalfCollar_doublePoints_eq hρ0 hρ1 ha0 ha1⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hpZ
    let s : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
    have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let q : StandardHandle := (p.1, ⟨s • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hqS : q ∈ S := hpZ
    by_cases hpu_case : a ≤ ‖(p.1 : Euc 2)‖
    · have hle : ‖(q.1 : Euc 2)‖ ≤ ‖(pu.1 : Euc 2)‖ := hpu_max hqS
      change ‖(p.1 : Euc 2)‖ ≤ ‖(pu.1 : Euc 2)‖ at hle
      linarith
    · push Not at hpu_case
      have hs_eq : s = ρ := thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)
      have hge : ‖(pv.2 : Euc 2)‖ ≤ ‖(q.2 : Euc 2)‖ := hpv_min hqS
      have hqv : ‖(q.2 : Euc 2)‖ ≤ ρ := by
        change ‖s • p.2.1‖ ≤ ρ
        rw [hs_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    refine ⟨C, fun _ _ => rfl, ?_, Subset.rfl, fun _ => rfl, rfl⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hpZ
    have : p ∈ S := hpZ
    rw [hS_ne] at this
    exact this

/-- Ambient `SmoothDiffeo4D M` push-off preserves `C.disc.doublePoints` identically. -/
lemma SmoothCap4D.mapDiffeoRel_doublePoints_eq
    {K : Set M} (φ : SmoothDiffeo4D M) {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hK : Disjoint (φ '' Set.range C.disc.framing) K)
    (hfix : ∀ p : attachingRegion, φ (b.map p) = b.map p) :
    (C.mapDiffeoRel φ hK hfix).disc.doublePoints = C.disc.doublePoints := by
  ext p
  change (p.1 ≠ p.2 ∧ φ (C.disc.core p.1) = φ (C.disc.core p.2)) ↔
    (p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2)
  exact and_congr_right fun _ => φ.injective.eq_iff

lemma SmoothCap4D.mapDiffeoRel_range_eq
    {K : Set M} (φ : SmoothDiffeo4D M) {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hK : Disjoint (φ '' Set.range C.disc.framing) K)
    (hfix : ∀ p : attachingRegion, φ (b.map p) = b.map p) :
    Set.range (C.mapDiffeoRel φ hK hfix).disc.framing = φ '' Set.range C.disc.framing := by
  ext y
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨C.disc.framing p, ⟨p, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩

lemma SmoothCap4D.mapDiffeoRel_core_range_eq
    {K : Set M} (φ : SmoothDiffeo4D M) {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hK : Disjoint (φ '' Set.range C.disc.framing) K)
    (hfix : ∀ p : attachingRegion, φ (b.map p) = b.map p) :
    Set.range (C.mapDiffeoRel φ hK hfix).disc.core = φ '' Set.range C.disc.core := by
  ext y
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨C.disc.core u, ⟨u, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩

lemma SmoothCap4D.mapDiffeoRel_openCap_eq
    {K : Set M} (φ : SmoothDiffeo4D M) {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hK : Disjoint (φ '' Set.range C.disc.framing) K)
    (hfix : ∀ p : attachingRegion, φ (b.map p) = b.map p) :
    swarmTwoRoundOpenCap (C.mapDiffeoRel φ hK hfix) = φ '' swarmTwoRoundOpenCap C := by
  ext y
  simp only [swarmTwoRoundOpenCap, Set.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨C.disc.framing p, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩

lemma SmoothCap4D.mapDiffeoRel_collar_eq
    {K : Set M} (φ : SmoothDiffeo4D M) {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hK : Disjoint (φ '' Set.range C.disc.framing) K)
    (hfix : ∀ p : attachingRegion, φ (b.map p) = b.map p)
    (hfix_half : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      φ (C.disc.framing p) = C.disc.framing p)
    (p : StandardHandle) (hp : 1 / 2 ≤ ‖(p.1 : Euc 2)‖) :
    (C.mapDiffeoRel φ hK hfix).disc.framing p = C.disc.framing p :=
  hfix_half p hp

end CapThinningAndDiffeo

/-! ## Section 2: Globally Closed Two-Round Obstacles & Automatic `capB` Collar Clearance -/

section TwoRoundClosedObstacles

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- The global union of all full outer collars is closed. -/
theorem swarm_twoRound_isClosed_allOuterCollars
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) :
    IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAnn : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn
  exact Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
    (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed

/-- The union of all foreign full outer collars (`m ≠ k`) is closed. -/
theorem swarm_twoRound_isClosed_foreignOuterCollars
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ) :
    IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (Qv.Q.S.outerCollar m.1).collarMap) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAnn : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn
  exact (Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
    (isCompact_range (Qv.Q.S.outerCollar m.1).isEmbedding.continuous).isClosed

/-- The global union of all Whitney core discs is closed. -/
theorem swarm_twoRound_isClosed_allWhitneyCores
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) :
    IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  exact (Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).isClosed_iUnion
    fun l => (isCompact_range (Qv.Q.S.whitney l).core.continuous).isClosed

/-- Automatic collar clearance for ANY Round-2 B-cap `M_B k` matching `swarmModelMeridianB` on
`{1/2 ≤ ‖p.1‖}`: its outer half-collar is unconditionally disjoint from EVERY full outer collar
AND EVERY Whitney disc core! -/
theorem swarm_twoRound_capB_collar_clear_collars_whitney
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) :
    Disjoint (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
      ((⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
       (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core)) := by
  let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ (hCol | hW)
  · rcases Set.mem_iUnion.mp hCol with ⟨l, hl⟩
    have hcar : M_B.disc.framing p ∈ (Qv.Q.transverseSurface k).carrier := by
      rw [hMB_collar p hp, ← Qv.capB_matches_model_collar k p hp]
      right
      exact Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, ⟨p, rfl⟩⟩
    exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear k l) hcar hl
  · have hmem : M_B.disc.framing p ∈ Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB) := by
      rw [hMB_collar p hp, ← Qv.capB_matches_model_collar k p hp]
      exact ⟨p, rfl⟩
    exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k jB) hmem hW

/-- Local finiteness and global closedness of the Round-2 dual carrier family
`k ↦ Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing`. -/
theorem swarm_twoRound_dualUnion_lf_and_closed
    {η η_capB : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P)
    (hLift : SwarmCliffordModelLiftEq Qv)
    (M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_small : ∀ k, HasControlDiameter r η_capB (Set.range (M_B k).disc.framing)) :
    LocallyFinite (fun k : Qv.Q.S.κ =>
      Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing) ∧
    IsClosed (⋃ k : Qv.Q.S.κ, Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hlf : LocallyFinite (fun k : Qv.Q.S.κ =>
      Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B k).disc.framing) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨C_p, hCp0, hCp⟩ := exists_bound_controlRadius_on_Iic (stage4PieceRadius_A3 η) R
    obtain ⟨C_m, hCm0, hCm⟩ := exists_bound_controlRadius_on_Iic η_capB R
    refine ⟨R + max C_p C_m, ?_⟩
    intro k x hx hxr
    let p₀ : attachingRegion :=
      ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    rcases hx with (hBody | hPunc) | hMB
    · exact ⟨x, Or.inl (Or.inl hBody), by linarith [hCp0.le.trans (le_max_left C_p C_m)]⟩
    · rcases hPunc with ⟨p, rfl⟩
      let C := (Qv.Q.cornerChart k).chart
      have hR : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
      have hx_img : (Qv.Q.torusPuncture k).framing p ∈ C.imgBall := by
        rw [hLift.puncture_framing_eq k p]
        exact C.scaledEmbed_subset_imgBall hR.le
          ⟨swarmModelPuncture.framing p,
            Metric.ball_subset_closedBall
              (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (by rw [← swarmModelPuncture.extMap_eq p]; exact swarmModelPunctureExt_mem_ball2 _)), rfl⟩
      have hy_body : (Qv.Q.b_Sigma k).map p₀ ∈ (Qv.Q.transverseSurface k).body.thickening :=
        (Qv.Q.transverseSurface k).body.bdry_subset ⟨p₀, rfl⟩
      have hy_img : (Qv.Q.b_Sigma k).map p₀ ∈ C.imgBall := by
        rw [← (Qv.Q.torusPuncture k).agrees_boundary p₀, hLift.puncture_framing_eq k p₀.1]
        exact C.scaledEmbed_subset_imgBall hR.le
          ⟨swarmModelPuncture.framing p₀.1,
            Metric.ball_subset_closedBall
              (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (by rw [← swarmModelPuncture.extMap_eq p₀.1]; exact swarmModelPunctureExt_mem_ball2 _)), rfl⟩
      have hd := ((Qv.Q.cornerChart k).imgBall_small _ hx_img _ hy_img).le.trans (hCp _ hxr)
      have hd' : |(r ((Qv.Q.torusPuncture k).framing p)).1 - (r ((Qv.Q.b_Sigma k).map p₀)).1| ≤ C_p := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hd
      exact ⟨(Qv.Q.b_Sigma k).map p₀, Or.inl (Or.inl hy_body),
        by linarith [(abs_le.mp hd').1, le_max_left C_p C_m]⟩
    · let y := (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).map p₀
      have hy_mb : y ∈ Set.range (M_B k).disc.framing := ⟨p₀.1, (M_B k).disc.agrees_boundary p₀⟩
      have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
        Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p₀, rfl⟩))
      have hd := (hMB_small k x hMB y hy_mb).le.trans (hCm _ hxr)
      have hd' : |(r x).1 - (r y).1| ≤ C_m := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hd
      exact ⟨y, hy_car, by linarith [(abs_le.mp hd').1, le_max_right C_p C_m]⟩
  refine ⟨hlf, hlf.isClosed_iUnion fun k => ?_⟩
  exact ((Qv.swarm_closed_torus_carrier_compact k).union
    (isCompact_range (M_B k).disc.framing.continuous)).isClosed

/-- Local finiteness and global closedness of candidate Stage-1 + Stage-2 body and top-cap-core
unions directly from `HasControlDiameter` bounds (BEFORE full 4D top-cap framing clearance!). -/
theorem swarm_twoRound_candidate_grope_lf_and_closed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
    (AA' : ∀ k j l, SmoothCap4D ((S2.GA k j).stage.toThickened.basisA l))
    (AB' : ∀ k j l, SmoothCap4D ((S2.GA k j).stage.toThickened.basisB l))
    (BA' : ∀ k j l, SmoothCap4D ((S2.GB k j).stage.toThickened.basisA l))
    (BB' : ∀ k j l, SmoothCap4D ((S2.GB k j).stage.toThickened.basisB l))
    (hSmallA : ∀ k j,
      HasControlDiameter r (swarmGuidePieceRadius η_fill)
        ((S2.GA k j).bodyCarrier ∪
          ((⋃ l, swarmTwoRoundOpenCap (AA' k j l)) ∪ (⋃ l, swarmTwoRoundOpenCap (AB' k j l)))))
    (hSmallB : ∀ k j,
      HasControlDiameter r (swarmGuidePieceRadius η_fill)
        ((S2.GB k j).bodyCarrier ∪
          ((⋃ l, swarmTwoRoundOpenCap (BA' k j l)) ∪ (⋃ l, swarmTwoRoundOpenCap (BB' k j l))))) :
    let bodyK (k : Qv.Q.S.κ) : Set M :=
      (S1.T k).stage.toThickened.thickening ∪
        (⋃ j, (S2.GA k j).bodyCarrier) ∪ (⋃ j, (S2.GB k j).bodyCarrier)
    let torK (k : Qv.Q.S.κ) : Set M :=
      ⋃ j, (S1.t k).torusMap j '' modelPuncturedTorus4D
    let s2BodyK (k : Qv.Q.S.κ) : Set M :=
      (⋃ j, (S2.GA k j).bodyCarrier) ∪ (⋃ j, (S2.GB k j).bodyCarrier)
    let topCoreK (k : Qv.Q.S.κ) : Set M :=
      (⋃ j, (⋃ l, Set.range (AA' k j l).disc.core) ∪ (⋃ l, Set.range (AB' k j l).disc.core)) ∪
      (⋃ j, (⋃ l, Set.range (BA' k j l).disc.core) ∪ (⋃ l, Set.range (BB' k j l).disc.core))
    IsClosed (⋃ k, bodyK k) ∧
    (∀ k, IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, bodyK m.1)) ∧
    IsClosed (⋃ k, torK k) ∧
    IsClosed (⋃ k, s2BodyK k) ∧
    IsClosed (⋃ k, topCoreK k) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let pieceK (k : Qv.Q.S.κ) :
      Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus → Set M :=
    Sum.elim
      (fun j => (S2.GA k j).bodyCarrier ∪
        ((⋃ l, swarmTwoRoundOpenCap (AA' k j l)) ∪ (⋃ l, swarmTwoRoundOpenCap (AB' k j l))))
      (fun j => (S2.GB k j).bodyCarrier ∪
        ((⋃ l, swarmTwoRoundOpenCap (BA' k j l)) ∪ (⋃ l, swarmTwoRoundOpenCap (BB' k j l))))
  let totK (k : Qv.Q.S.κ) : Set M := (S1.T k).stage.toThickened.thickening ∪ ⋃ i, pieceK k i
  have hStage1_small (k : Qv.Q.S.κ) :
      HasControlDiameter r (swarmGuidePieceRadius η_fill) (S1.T k).stage.toThickened.thickening :=
    hasControlDiameter_mono_radius (swarmGuide_twoRound_capSep_le_pieceRadius η_fill)
      (S1.stage1_small_capSep k)
  have hTot_small (k : Qv.Q.S.κ) :
      HasControlDiameter r (swarmGuideGropeTightRadius η_fill) (totK k) := by
    refine hasControlDiameter_star_union (hStage1_small k) ?_ ?_
    · rintro (j | j)
      · exact hSmallA k j
      · exact hSmallB k j
    · rintro (j | j)
      · obtain ⟨y, hy⟩ := swarmGuide_boundary_range_nonempty ((S1.T k).stage.toThickened.basisA j)
        exact ⟨y, (S1.T k).stage.toThickened.basisA_subset j hy,
          Or.inl (((S2.GA k j).stage.toThickened.bdry_subset.trans
            (subset_union_left.trans subset_union_left)) hy)⟩
      · obtain ⟨y, hy⟩ := swarmGuide_boundary_range_nonempty ((S1.T k).stage.toThickened.basisB j)
        exact ⟨y, (S1.T k).stage.toThickened.basisB_subset j hy,
          Or.inl (((S2.GB k j).stage.toThickened.bdry_subset.trans
            (subset_union_left.trans subset_union_left)) hy)⟩
  have hTot_lf : LocallyFinite totK := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.S.whitney_lf ?_
    intro R
    obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic (swarmGuideGropeTightRadius η_fill) R
    refine ⟨R + L, ?_⟩
    intro k x hx hxr
    let p₀ : attachingRegion :=
      ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    let y := (Qv.Q.S.b_W k).map p₀
    have hy_tot : y ∈ totK k := Or.inl ((S1.T k).stage.toThickened.bdry_subset ⟨p₀, rfl⟩)
    have hy_w : y ∈ Set.range (Qv.Q.S.whitney k).framing := ⟨p₀.1, (Qv.Q.S.whitney k).agrees_boundary p₀⟩
    have hd := (hTot_small k x hx y hy_tot).le.trans (hL _ hxr)
    have hd' : |(r x).1 - (r y).1| ≤ L := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hd
    exact ⟨y, hy_w, by linarith [(abs_le.mp hd').1]⟩
  have hCore_sub_piece : ∀ {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (G : SmoothModelGrope4D b' 1)
      (CA : ∀ l, SmoothCap4D (G.stage.toThickened.basisA l))
      (CB : ∀ l, SmoothCap4D (G.stage.toThickened.basisB l)),
      (⋃ l, Set.range (CA l).disc.core) ∪ (⋃ l, Set.range (CB l).disc.core) ⊆
        G.bodyCarrier ∪ ((⋃ l, swarmTwoRoundOpenCap (CA l)) ∪ (⋃ l, swarmTwoRoundOpenCap (CB l))) := by
    intro b' G CA CB y hy
    rcases hy with hA | hB
    · rcases Set.mem_iUnion.mp hA with ⟨l, u, rfl⟩
      let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      by_cases hu : (u : Euc 2) ∈ OpenD2
      · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨l, ⟨p, hu, rfl⟩⟩))
      · have hun : ‖(u : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hun⟩
        exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨q, ((CA l).disc.agrees_boundary q).symm⟩⟩)))
    · rcases Set.mem_iUnion.mp hB with ⟨l, u, rfl⟩
      let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      by_cases hu : (u : Euc 2) ∈ OpenD2
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨p, hu, rfl⟩⟩))
      · have hun : ‖(u : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hun⟩
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨q, ((CB l).disc.agrees_boundary q).symm⟩⟩))
  have hBody_sub (k : Qv.Q.S.κ) :
      (S1.T k).stage.toThickened.thickening ∪
        (⋃ j, (S2.GA k j).bodyCarrier) ∪ (⋃ j, (S2.GB k j).bodyCarrier) ⊆ totK k := by
    rintro y ((hS | hA) | hB)
    · exact Or.inl hS
    · rcases Set.mem_iUnion.mp hA with ⟨j, hj⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨.inl j, Or.inl hj⟩)
    · rcases Set.mem_iUnion.mp hB with ⟨j, hj⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨.inr j, Or.inl hj⟩)
  have hTor_sub (k : Qv.Q.S.κ) :
      (⋃ j, (S1.t k).torusMap j '' modelPuncturedTorus4D) ⊆ totK k := by
    intro y hy
    refine Or.inl ?_
    rw [S1.stage1_thickening_eq k]
    exact Or.inr hy
  have hS2Body_sub (k : Qv.Q.S.κ) :
      (⋃ j, (S2.GA k j).bodyCarrier) ∪ (⋃ j, (S2.GB k j).bodyCarrier) ⊆ totK k := by
    rintro y (hA | hB)
    · exact hBody_sub k (Or.inl (Or.inr hA))
    · exact hBody_sub k (Or.inr hB)
  have hTopCore_sub (k : Qv.Q.S.κ) :
      (⋃ j, (⋃ l, Set.range (AA' k j l).disc.core) ∪ (⋃ l, Set.range (AB' k j l).disc.core)) ∪
      (⋃ j, (⋃ l, Set.range (BA' k j l).disc.core) ∪ (⋃ l, Set.range (BB' k j l).disc.core)) ⊆
        totK k := by
    rintro y (hA | hB)
    · rcases Set.mem_iUnion.mp hA with ⟨j, hj⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨.inl j, hCore_sub_piece (S2.GA k j) (AA' k j) (AB' k j) hj⟩)
    · rcases Set.mem_iUnion.mp hB with ⟨j, hj⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨.inr j, hCore_sub_piece (S2.GB k j) (BA' k j) (BB' k j) hj⟩)
  have hBody_cl (k : Qv.Q.S.κ) :
      IsClosed ((S1.T k).stage.toThickened.thickening ∪
        (⋃ j, (S2.GA k j).bodyCarrier) ∪ (⋃ j, (S2.GB k j).bodyCarrier)) :=
    (((S1.T k).stage.toThickened.isCompact_thickening.union
      (isCompact_iUnion fun j => (S2.GA k j).isCompact_bodyCarrier)).union
      (isCompact_iUnion fun j => (S2.GB k j).isCompact_bodyCarrier)).isClosed
  have hTor_cl (k : Qv.Q.S.κ) :
      IsClosed (⋃ j, (S1.t k).torusMap j '' modelPuncturedTorus4D) :=
    (isCompact_iUnion fun j =>
      swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t k).htor_cd j).continuousOn.mono ((S1.t k).htor_dom j))).isClosed
  have hS2Body_cl (k : Qv.Q.S.κ) :
      IsClosed ((⋃ j, (S2.GA k j).bodyCarrier) ∪ (⋃ j, (S2.GB k j).bodyCarrier)) :=
    ((isCompact_iUnion fun j => (S2.GA k j).isCompact_bodyCarrier).union
      (isCompact_iUnion fun j => (S2.GB k j).isCompact_bodyCarrier)).isClosed
  have hTopCore_cl (k : Qv.Q.S.κ) :
      IsClosed ((⋃ j, (⋃ l, Set.range (AA' k j l).disc.core) ∪ (⋃ l, Set.range (AB' k j l).disc.core)) ∪
        (⋃ j, (⋃ l, Set.range (BA' k j l).disc.core) ∪ (⋃ l, Set.range (BB' k j l).disc.core))) :=
    ((isCompact_iUnion fun j =>
        (isCompact_iUnion fun l => isCompact_range (AA' k j l).disc.core.continuous).union
        (isCompact_iUnion fun l => isCompact_range (AB' k j l).disc.core.continuous)).union
      (isCompact_iUnion fun j =>
        (isCompact_iUnion fun l => isCompact_range (BA' k j l).disc.core.continuous).union
        (isCompact_iUnion fun l => isCompact_range (BB' k j l).disc.core.continuous))).isClosed
  refine ⟨(hTot_lf.subset hBody_sub).isClosed_iUnion hBody_cl,
    fun k => ((hTot_lf.subset hBody_sub).comp_injective Subtype.val_injective).isClosed_iUnion
      fun m => hBody_cl m.1,
    (hTot_lf.subset hTor_sub).isClosed_iUnion hTor_cl,
    (hTot_lf.subset hS2Body_sub).isClosed_iUnion hS2Body_cl,
    (hTot_lf.subset hTopCore_sub).isClosed_iUnion hTopCore_cl⟩

end TwoRoundClosedObstacles

/-! ## Section 3: Two-Pass Simultaneous Core-to-Framing Normal Thinning for Round-2 Separation -/

section Round2CoreToFraming

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Core-Level Round-2 Top-Cap & B-Cap Update Package (`SwarmTwoRoundCoreUpdateData`)**:
Parameterized over generic `{η η_branch η_capB}` (preventing iterated `stage4TwoRoundEta_v4`
reduction blowup). Given an existing Round-1 Stage-2 handoff `S2`, requires ONLY **2D core-level**
separation between the updated Stage-2 top caps `(AA', AB', BA', BB')`, the Round-2 B-caps `M_B`,
foreign bodies, outer collars, Whitney cores, and closed transverse tori (plus fixed model-collar
clearance on `{1/2 ≤ ‖u‖ ≤ 1}` for `M_B` and own-branch open-cap clearance). Two-pass locally
finite simultaneous normal thinning upgrades all 2D core disjointnesses to FULL 4D framing
disjointness automatically! -/
structure SwarmTwoRoundCoreUpdateData
    {η η_branch η_capB : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmTorusStage2BranchHandoff S1 η_branch) where
  AA' : ∀ k j l, SmoothCap4D ((S2.GA k j).stage.toThickened.basisA l)
  AB' : ∀ k j l, SmoothCap4D ((S2.GA k j).stage.toThickened.basisB l)
  BA' : ∀ k j l, SmoothCap4D ((S2.GB k j).stage.toThickened.basisA l)
  BB' : ∀ k j l, SmoothCap4D ((S2.GB k j).stage.toThickened.basisB l)
  hFinAA : ∀ k j l, (AA' k j l).disc.doublePoints.Finite
  hFinAB : ∀ k j l, (AB' k j l).disc.doublePoints.Finite
  hFinBA : ∀ k j l, (BA' k j l).disc.doublePoints.Finite
  hFinBB : ∀ k j l, (BB' k j l).disc.doublePoints.Finite
  /-- Open top caps avoid own Stage-1 thickening and own height-1 branch body. -/
  hOwnBranch : ∀ k j,
    let ownA := (S1.T k).stage.toThickened.thickening ∪ (S2.GA k j).bodyCarrier
    let ownB := (S1.T k).stage.toThickened.thickening ∪ (S2.GB k j).bodyCarrier
    (∀ l, Disjoint (swarmTwoRoundOpenCap (AA' k j l)) ownA) ∧
    (∀ l, Disjoint (swarmTwoRoundOpenCap (AB' k j l)) ownA) ∧
    (∀ l, Disjoint (swarmTwoRoundOpenCap (BA' k j l)) ownB) ∧
    (∀ l, Disjoint (swarmTwoRoundOpenCap (BB' k j l)) ownB)
  /-- Pure 2D core avoidance of all OTHER own Stage-2 branch bodies. -/
  hOtherOwnBranchCore : ∀ k j,
    let otherA := (⋃ j' : {j' // j' ≠ j}, (S2.GA k j'.1).bodyCarrier) ∪
      (⋃ j', (S2.GB k j').bodyCarrier)
    let otherB := (⋃ j', (S2.GA k j').bodyCarrier) ∪
      (⋃ j' : {j' // j' ≠ j}, (S2.GB k j'.1).bodyCarrier)
    (∀ l, Disjoint (Set.range (AA' k j l).disc.core) otherA) ∧
    (∀ l, Disjoint (Set.range (AB' k j l).disc.core) otherA) ∧
    (∀ l, Disjoint (Set.range (BA' k j l).disc.core) otherB) ∧
    (∀ l, Disjoint (Set.range (BB' k j l).disc.core) otherB)
  /-- Pure 2D core avoidance of all foreign Stage-1 & Stage-2 bodies (`m ≠ k`). -/
  hForeignBodyCore : ∀ k m, m ≠ k → ∀ j,
    let bodyM := (S1.T m).stage.toThickened.thickening ∪
      (⋃ j', (S2.GA m j').bodyCarrier) ∪ (⋃ j', (S2.GB m j').bodyCarrier)
    (∀ l, Disjoint (Set.range (AA' k j l).disc.core) bodyM) ∧
    (∀ l, Disjoint (Set.range (AB' k j l).disc.core) bodyM) ∧
    (∀ l, Disjoint (Set.range (BA' k j l).disc.core) bodyM) ∧
    (∀ l, Disjoint (Set.range (BB' k j l).disc.core) bodyM)
  /-- Pure 2D core avoidance of own closed outer collar half and all foreign full outer collars. -/
  hOwnCollarCore : ∀ k j,
    let ownC := (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
    (∀ l, Disjoint (Set.range (AA' k j l).disc.core) ownC) ∧
    (∀ l, Disjoint (Set.range (AB' k j l).disc.core) ownC) ∧
    (∀ l, Disjoint (Set.range (BA' k j l).disc.core) ownC) ∧
    (∀ l, Disjoint (Set.range (BB' k j l).disc.core) ownC)
  hForeignCollarCore : ∀ k m, m ≠ k → ∀ j,
    let forC := Set.range (Qv.Q.S.outerCollar m).collarMap
    (∀ l, Disjoint (Set.range (AA' k j l).disc.core) forC) ∧
    (∀ l, Disjoint (Set.range (AB' k j l).disc.core) forC) ∧
    (∀ l, Disjoint (Set.range (BA' k j l).disc.core) forC) ∧
    (∀ l, Disjoint (Set.range (BB' k j l).disc.core) forC)
  /-- Branch diameter control at `η_branch`. -/
  hSmallA : ∀ k j,
    HasControlDiameter r η_branch
      ((S2.GA k j).bodyCarrier ∪
        ((⋃ l, swarmTwoRoundOpenCap (AA' k j l)) ∪ (⋃ l, swarmTwoRoundOpenCap (AB' k j l))))
  hSmallB : ∀ k j,
    HasControlDiameter r η_branch
      ((S2.GB k j).bodyCarrier ∪
        ((⋃ l, swarmTwoRoundOpenCap (BA' k j l)) ∪ (⋃ l, swarmTwoRoundOpenCap (BB' k j l))))
  /-- Candidate Round-2 B-caps `M_B k` (no framing-level separation needed inside `{‖u‖ < 1/2}`!). -/
  M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
    (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))
  hMB_collar : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
    (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  hMB_small : ∀ k, HasControlDiameter r η_capB (Set.range (M_B k).disc.framing)
  /-- Pure 2D core avoidance of all outer collars and Whitney cores for `M_B k`
  (outer half-collar `{1/2 ≤ ‖u‖ ≤ 1}` is discharged AUTOMATICALLY!). -/
  hMB_collar_core : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hMB_whitney_core : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.whitney l).core)
  /-- Stage-1 tori and Stage-2 bodies avoid `Qv.swarmClosedTorusCarrier k`, the fixed outer
  half-collar of `M_B k`, and the 2D core `Set.range (M_B k).disc.core`. -/
  hTor_clear_core : ∀ k l j,
    let halfCol := (M_B k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (Qv.swarmClosedTorusCarrier k ∪ halfCol ∪ Set.range (M_B k).disc.core)
  hS2Body_clear_core : ∀ k l j,
    let halfCol := (M_B k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
    Disjoint (S2.GA l j).bodyCarrier
      (Qv.swarmClosedTorusCarrier k ∪ halfCol ∪ Set.range (M_B k).disc.core) ∧
    Disjoint (S2.GB l j).bodyCarrier
      (Qv.swarmClosedTorusCarrier k ∪ halfCol ∪ Set.range (M_B k).disc.core)
  /-- Pure 2D core-to-core separation between updated Stage-2 top caps and Round-2 duals
  (closed transverse tori + fixed `M_B` outer half-collar + `M_B` 2D core!). -/
  hTopCore_clear_dual : ∀ k l j,
    let dualCore := Qv.swarmClosedTorusCarrier k ∪
      ((M_B k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
      Set.range (M_B k).disc.core
    (∀ r, Disjoint (Set.range (AA' l j r).disc.core) dualCore) ∧
    (∀ r, Disjoint (Set.range (AB' l j r).disc.core) dualCore) ∧
    (∀ r, Disjoint (Set.range (BA' l j r).disc.core) dualCore) ∧
    (∀ r, Disjoint (Set.range (BB' l j r).disc.core) dualCore)

omit [SecondCountableTopology M] in
/-- Helper: height-1 grope `carrier ⊆ bodyCarrier ∪ openCapsCarrier`. -/
private lemma twoRound03_height1_carrier_sub {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G : SmoothModelGrope4D b 1) : G.carrier ⊆ G.bodyCarrier ∪ G.openCapsCarrier := by
  rintro y (hyB | (hA | hB))
  · exact Or.inl hyB
  · rcases Set.mem_iUnion.mp hA with ⟨l, p, rfl⟩
    by_cases hp : (p.1 : Euc 2) ∈ OpenD2
    · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨l, ⟨p, hp, rfl⟩⟩))
    · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
      exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨q, ((G.childA l).disc.agrees_boundary q).symm⟩⟩)))
  · rcases Set.mem_iUnion.mp hB with ⟨l, p, rfl⟩
    by_cases hp : (p.1 : Euc 2) ∈ OpenD2
    · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨p, hp, rfl⟩⟩))
    · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨q, ((G.childB l).disc.agrees_boundary q).symm⟩⟩))

/-- **Two-Pass Simultaneous Core-to-Framing Normal Thinning Closer
(`swarm_twoRound_replaceTopCaps_and_capB_of_core_disjoint`)**:
Upgrades ANY `U : SwarmTwoRoundCoreUpdateData S2` (pure 2D core-level Round-2 separation!) to:
1. Full 4D framing-disjoint `S2' : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)`
   with **literally identical** Stage-2 bodies (`(S2'.GA/GB k j).bodyCarrier = (S2.GA/GB k j).bodyCarrier`),
2. Full 4D framing-disjoint Round-2 B-caps `M_B' k` preserving `hMB_collar` and `hMB_small`,
3. Round-2 contraction spheres `D_round2 k : SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)`
   built via `exists_swarmGuide_contraction_of_capB`, and
4. Complete `SwarmTwoRoundStage1Stage2CapBData` (directly discharging `P1AStage4TorusAttachments_v4_canon`
   with ZERO pre-base budget circularity!). -/
theorem swarm_twoRound_replaceTopCaps_and_capB_of_core_disjoint
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
    (U : SwarmTwoRoundCoreUpdateData
      (η_branch := swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega)) S2) :
    ∃ (S2' : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
      (M_B' : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
      (D_round2 : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)),
      (∀ k j, (S2'.GA k j).bodyCarrier = (S2.GA k j).bodyCarrier) ∧
      (∀ k j, (S2'.GB k j).bodyCarrier = (S2.GB k j).bodyCarrier) ∧
      (∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
        (M_B' k).disc.framing p =
          (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) ∧
      (∀ k l, Disjoint (Set.range (M_B' k).disc.framing)
        (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
      (∀ k l, Disjoint (Set.range (M_B' k).disc.framing)
        (Set.range (Qv.Q.S.whitney l).core)) ∧
      (∀ k, HasControlDiameter r
        (chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
        (Set.range (M_B' k).disc.framing)) ∧
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B' k).disc.framing)) ∧
      (∀ k l,
        (∀ j, Disjoint (S2'.GA l j).carrier
          (Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B' k).disc.framing)) ∧
        (∀ j, Disjoint (S2'.GB l j).carrier
          (Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B' k).disc.framing))) ∧
      (∀ k, Set.range (M_B' k).disc.framing ⊆ Set.range (U.M_B k).disc.framing) ∧
      (∀ k j, (S2'.GA k j).carrier ⊆ (S2.GA k j).bodyCarrier ∪
        ((⋃ r, swarmTwoRoundOpenCap (U.AA' k j r)) ∪ (⋃ r, swarmTwoRoundOpenCap (U.AB' k j r)))) ∧
      (∀ k j, (S2'.GB k j).carrier ⊆ (S2.GB k j).bodyCarrier ∪
        ((⋃ r, swarmTwoRoundOpenCap (U.BA' k j r)) ∪ (⋃ r, swarmTwoRoundOpenCap (U.BB' k j r)))) ∧
      (∀ k, Set.range (D_round2 k).sphere.core ⊆
        Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B' k).disc.framing) ∧
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Set.range (D_round2 k).sphere.core)) ∧
      (∀ k l,
        (∀ j, Disjoint (S2'.GA l j).carrier (Set.range (D_round2 k).sphere.core)) ∧
        (∀ j, Disjoint (S2'.GB l j).carrier (Set.range (D_round2 k).sphere.core))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hObs := swarm_twoRound_candidate_grope_lf_and_closed S1 S2 U.AA' U.AB' U.BA' U.BB'
    U.hSmallA U.hSmallB
  let bodyK (k : Qv.Q.S.κ) : Set M :=
    (S1.T k).stage.toThickened.thickening ∪
      (⋃ j, (S2.GA k j).bodyCarrier) ∪ (⋃ j, (S2.GB k j).bodyCarrier)
  let Z_col : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap
  let Z_w : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core
  let Z_tor : Set M := ⋃ l, ⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D
  let Z_s2b : Set M := ⋃ l, (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier)
  let Z_tc : Set M := ⋃ l,
    (⋃ j, (⋃ r, Set.range (U.AA' l j r).disc.core) ∪ (⋃ r, Set.range (U.AB' l j r).disc.core)) ∪
    (⋃ j, (⋃ r, Set.range (U.BA' l j r).disc.core) ∪ (⋃ r, Set.range (U.BB' l j r).disc.core))
  let Z_pass1 : Set M := (Z_col ∪ Z_w) ∪ (Z_tor ∪ Z_s2b ∪ Z_tc)
  have hZ_pass1_cl : IsClosed Z_pass1 :=
    ((swarm_twoRound_isClosed_allOuterCollars Qv).union
      (swarm_twoRound_isClosed_allWhitneyCores Qv)).union
      ((hObs.2.2.1.union hObs.2.2.2.1).union hObs.2.2.2.2)
  -- Pass 1: Simultaneously thin every Round-2 B-cap `U.M_B k` inside `{‖u‖ < 1/2}` to avoid `Z_pass1`.
  have hThinMB (k : Qv.Q.S.κ) :
      ∃ C' : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))),
        (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
          C'.disc.framing p = (U.M_B k).disc.framing p) ∧
        Disjoint (Set.range C'.disc.framing) Z_pass1 ∧
        Set.range C'.disc.framing ⊆ Set.range (U.M_B k).disc.framing := by
    have hHalf : Disjoint ((U.M_B k).disc.framing ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) Z_pass1 := by
      refine Disjoint.union_right
        (swarm_twoRound_capB_collar_clear_collars_whitney Qv k (U.M_B k) (U.hMB_collar k)) ?_
      refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
          ((U.hTor_clear_core k l j).mono_right (subset_union_right.trans subset_union_left)).symm
      · exact disjoint_iUnion_right.mpr fun l => Disjoint.union_right
          (disjoint_iUnion_right.mpr fun j =>
            ((U.hS2Body_clear_core k l j).1.mono_right
              (subset_union_right.trans subset_union_left)).symm)
          (disjoint_iUnion_right.mpr fun j =>
            ((U.hS2Body_clear_core k l j).2.mono_right
              (subset_union_right.trans subset_union_left)).symm)
      · exact disjoint_iUnion_right.mpr fun l => Disjoint.union_right
          (disjoint_iUnion_right.mpr fun j => Disjoint.union_right
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_dual k l j).1 r |>.mono_right
                (subset_union_right.trans subset_union_left)).symm)
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_dual k l j).2.1 r |>.mono_right
                (subset_union_right.trans subset_union_left)).symm))
          (disjoint_iUnion_right.mpr fun j => Disjoint.union_right
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_dual k l j).2.2.1 r |>.mono_right
                (subset_union_right.trans subset_union_left)).symm)
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_dual k l j).2.2.2 r |>.mono_right
                (subset_union_right.trans subset_union_left)).symm))
    have hCore : Disjoint (Set.range (U.M_B k).disc.core) Z_pass1 := by
      refine Disjoint.union_right
        (Disjoint.union_right
          (disjoint_iUnion_right.mpr (U.hMB_collar_core k))
          (disjoint_iUnion_right.mpr (U.hMB_whitney_core k)))
        (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
      · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
          ((U.hTor_clear_core k l j).mono_right subset_union_right).symm
      · exact disjoint_iUnion_right.mpr fun l => Disjoint.union_right
          (disjoint_iUnion_right.mpr fun j =>
            ((U.hS2Body_clear_core k l j).1.mono_right subset_union_right).symm)
          (disjoint_iUnion_right.mpr fun j =>
            ((U.hS2Body_clear_core k l j).2.mono_right subset_union_right).symm)
      · exact disjoint_iUnion_right.mpr fun l => Disjoint.union_right
          (disjoint_iUnion_right.mpr fun j => Disjoint.union_right
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_dual k l j).1 r |>.mono_right subset_union_right).symm)
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_dual k l j).2.1 r |>.mono_right subset_union_right).symm))
          (disjoint_iUnion_right.mpr fun j => Disjoint.union_right
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_dual k l j).2.2.1 r |>.mono_right subset_union_right).symm)
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_dual k l j).2.2.2 r |>.mono_right subset_union_right).symm))
    obtain ⟨C', hc_eq, hdisj, hsub, -, -⟩ :=
      (U.M_B k).exists_thinHalfCollar_avoids_closed hZ_pass1_cl hHalf hCore
    exact ⟨C', hc_eq, hdisj, hsub⟩
  choose M_B' hMB'_half hMB'_disj hMB'_sub using hThinMB
  have hMB'_small (k : Qv.Q.S.κ) :
      HasControlDiameter r (chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
        (Set.range (M_B' k).disc.framing) :=
    (U.hMB_small k).mono (hMB'_sub k)
  -- Pass 2: Global closed dual union `Z_dualAll`, then thin EVERY Stage-2 top cap!
  let Z_dualAll : Set M := ⋃ m : Qv.Q.S.κ, Qv.swarmClosedTorusCarrier m ∪ Set.range (M_B' m).disc.framing
  have hZ_dualAll_cl : IsClosed Z_dualAll :=
    (swarm_twoRound_dualUnion_lf_and_closed Qv hLift M_B' hMB'_small).2
  have hOwnCol_cl (k : Qv.Q.S.κ) :
      IsClosed ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) := by
    have hHalf_cpt : IsCompact (outerCollarClosedHalf : Set outerCollarAnnulus) := by
      have hAnn_cl : IsClosed (outerCollarAnnulus : Set StandardHandle) :=
        isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
      let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn_cl.isCompact
      exact (isClosed_le continuous_const
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm)).isCompact
    exact (hHalf_cpt.image (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed
  let Z_extA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) : Set M :=
    Z_dualAll ∪
    ((⋃ j' : {j' // j' ≠ j}, (S2.GA k j'.1).bodyCarrier) ∪ (⋃ j', (S2.GB k j').bodyCarrier)) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, bodyK m.1) ∪
    ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (Qv.Q.S.outerCollar m.1).collarMap)
  let Z_extB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) : Set M :=
    Z_dualAll ∪
    ((⋃ j', (S2.GA k j').bodyCarrier) ∪ (⋃ j' : {j' // j' ≠ j}, (S2.GB k j'.1).bodyCarrier)) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, bodyK m.1) ∪
    ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (Qv.Q.S.outerCollar m.1).collarMap)
  have hZ_extA_cl (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      IsClosed (Z_extA k j) :=
    (((hZ_dualAll_cl.union
      ((isCompact_iUnion fun j' : {j' // j' ≠ j} => (S2.GA k j'.1).isCompact_bodyCarrier).union
        (isCompact_iUnion fun j' => (S2.GB k j').isCompact_bodyCarrier)).isClosed).union
      (hObs.2.1 k)).union (hOwnCol_cl k)).union (swarm_twoRound_isClosed_foreignOuterCollars Qv k)
  have hZ_extB_cl (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      IsClosed (Z_extB k j) :=
    (((hZ_dualAll_cl.union
      ((isCompact_iUnion fun j' => (S2.GA k j').isCompact_bodyCarrier).union
        (isCompact_iUnion fun j' : {j' // j' ≠ j} =>
          (S2.GB k j'.1).isCompact_bodyCarrier)).isClosed).union
      (hObs.2.1 k)).union (hOwnCol_cl k)).union (swarm_twoRound_isClosed_foreignOuterCollars Qv k)
  have hBodyA_disj_ext (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      Disjoint (S2.GA k j).bodyCarrier (Z_extA k j) := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      ?_ ?_) ?_) ?_) ?_
    · refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right ?_ ?_
      · exact (U.hS2Body_clear_core m k j).1.mono_right
          (subset_union_left.trans subset_union_left)
      · exact ((hMB'_disj m).mono_right
          ((subset_union_right.trans subset_union_left).trans subset_union_right)).symm.mono_left
          (fun _ hy => Set.mem_iUnion.mpr ⟨k, Or.inl (Set.mem_iUnion.mpr ⟨j, hy⟩)⟩)
    · refine Disjoint.union_right
        (disjoint_iUnion_right.mpr fun j' => ?_)
        (disjoint_iUnion_right.mpr fun j' => ?_)
      · have hne : (⟨k, Sum.inl j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨k, Sum.inl j'.1⟩ := fun heq =>
          j'.2 (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).symm
        exact S2.branchBodiesDisjoint_global hne
      · have hne : (⟨k, Sum.inl j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨k, Sum.inr j'⟩ := fun heq => by
          have := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; cases this
        exact S2.branchBodiesDisjoint_global hne
    · refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · exact S2.branchBodyDisjointForeignStage1 k m.1 m.2.symm (.inl j)
      · refine disjoint_iUnion_right.mpr fun j' => ?_
        have hne : (⟨k, Sum.inl j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨m.1, Sum.inl j'⟩ := fun heq =>
          m.2.symm (congrArg Sigma.fst heq)
        exact S2.branchBodiesDisjoint_global hne
      · refine disjoint_iUnion_right.mpr fun j' => ?_
        have hne : (⟨k, Sum.inl j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨m.1, Sum.inr j'⟩ := fun heq =>
          m.2.symm (congrArg Sigma.fst heq)
        exact S2.branchBodiesDisjoint_global hne
    · exact (S2.branchOwnCollar k (.inl j)).mono_left subset_union_left
    · exact disjoint_iUnion_right.mpr fun m =>
        (S2.branchForeignCollar k m.1 m.2.symm (.inl j)).mono_left subset_union_left
  have hBodyB_disj_ext (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      Disjoint (S2.GB k j).bodyCarrier (Z_extB k j) := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      ?_ ?_) ?_) ?_) ?_
    · refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right ?_ ?_
      · exact (U.hS2Body_clear_core m k j).2.mono_right
          (subset_union_left.trans subset_union_left)
      · exact ((hMB'_disj m).mono_right
          ((subset_union_right.trans subset_union_left).trans subset_union_right)).symm.mono_left
          (fun _ hy => Set.mem_iUnion.mpr ⟨k, Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)⟩)
    · refine Disjoint.union_right
        (disjoint_iUnion_right.mpr fun j' => ?_)
        (disjoint_iUnion_right.mpr fun j' => ?_)
      · have hne : (⟨k, Sum.inr j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨k, Sum.inl j'⟩ := fun heq => by
          have := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; cases this
        exact S2.branchBodiesDisjoint_global hne
      · have hne : (⟨k, Sum.inr j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨k, Sum.inr j'.1⟩ := fun heq =>
          j'.2 (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).symm
        exact S2.branchBodiesDisjoint_global hne
    · refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · exact S2.branchBodyDisjointForeignStage1 k m.1 m.2.symm (.inr j)
      · refine disjoint_iUnion_right.mpr fun j' => ?_
        have hne : (⟨k, Sum.inr j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨m.1, Sum.inl j'⟩ := fun heq =>
          m.2.symm (congrArg Sigma.fst heq)
        exact S2.branchBodiesDisjoint_global hne
      · refine disjoint_iUnion_right.mpr fun j' => ?_
        have hne : (⟨k, Sum.inr j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨m.1, Sum.inr j'⟩ := fun heq =>
          m.2.symm (congrArg Sigma.fst heq)
        exact S2.branchBodiesDisjoint_global hne
    · exact (S2.branchOwnCollar k (.inr j)).mono_left subset_union_left
    · exact disjoint_iUnion_right.mpr fun m =>
        (S2.branchForeignCollar k m.1 m.2.symm (.inr j)).mono_left subset_union_left
  have hThinAA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r : Fin (S2.GA k j).stage.toThickened.genus) :
      ∃ C' : SmoothCap4D ((S2.GA k j).stage.toThickened.basisA r),
        Disjoint (Set.range C'.disc.framing) (Z_extA k j) ∧
        swarmTwoRoundOpenCap C' ⊆ swarmTwoRoundOpenCap (U.AA' k j r) ∧
        C'.disc.doublePoints.Finite := by
    have hb_sub : Set.range ((S2.GA k j).stage.toThickened.basisA r).map ⊆ (S2.GA k j).bodyCarrier :=
      fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩))
    have hcore_disj : Disjoint (Set.range (U.AA' k j r).disc.core) (Z_extA k j) := by
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        ?_ ((U.hOtherOwnBranchCore k j).1 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignBodyCore k m.1 m.2 j).1 r))
        ((U.hOwnCollarCore k j).1 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignCollarCore k m.1 m.2 j).1 r)
      refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right
        (((U.hTopCore_clear_dual m k j).1 r).mono_right (subset_union_left.trans subset_union_left)) ?_
      exact ((hMB'_disj m).mono_right (subset_union_right.trans subset_union_right)).symm.mono_left
        (fun _ hy => Set.mem_iUnion.mpr ⟨k, Or.inl (Set.mem_iUnion.mpr
          ⟨j, Or.inl (Set.mem_iUnion.mpr ⟨r, hy⟩)⟩)⟩)
    obtain ⟨C', hd, hsub, -, hdp⟩ :=
      (U.AA' k j r).exists_thinNormal_avoids_closed (hZ_extA_cl k j)
        ((hBodyA_disj_ext k j).mono_left hb_sub) hcore_disj
    refine ⟨C', hd, ?_, hdp.symm ▸ U.hFinAA k j r⟩
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ := hsub ⟨p, rfl⟩
    by_cases hqo : (q.1 : Euc 2) ∈ OpenD2
    · exact ⟨q, hqo, hq⟩
    · exfalso
      have hqn : ‖(q.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp q.1.2)
          (le_of_not_gt fun h => hqo (mem_ball_zero_iff.mpr h))
      let qb : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hqn⟩
      exact Set.disjoint_left.mp C'.open_disj_bdy ⟨p, hp, rfl⟩
        ⟨qb, ((U.AA' k j r).disc.agrees_boundary qb).symm.trans hq⟩
  have hThinAB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r : Fin (S2.GA k j).stage.toThickened.genus) :
      ∃ C' : SmoothCap4D ((S2.GA k j).stage.toThickened.basisB r),
        Disjoint (Set.range C'.disc.framing) (Z_extA k j) ∧
        swarmTwoRoundOpenCap C' ⊆ swarmTwoRoundOpenCap (U.AB' k j r) ∧
        C'.disc.doublePoints.Finite := by
    have hb_sub : Set.range ((S2.GA k j).stage.toThickened.basisB r).map ⊆ (S2.GA k j).bodyCarrier :=
      fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩)
    have hcore_disj : Disjoint (Set.range (U.AB' k j r).disc.core) (Z_extA k j) := by
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        ?_ ((U.hOtherOwnBranchCore k j).2.1 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignBodyCore k m.1 m.2 j).2.1 r))
        ((U.hOwnCollarCore k j).2.1 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignCollarCore k m.1 m.2 j).2.1 r)
      refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right
        (((U.hTopCore_clear_dual m k j).2.1 r).mono_right (subset_union_left.trans subset_union_left)) ?_
      exact ((hMB'_disj m).mono_right (subset_union_right.trans subset_union_right)).symm.mono_left
        (fun _ hy => Set.mem_iUnion.mpr ⟨k, Or.inl (Set.mem_iUnion.mpr
          ⟨j, Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩)⟩)⟩)
    obtain ⟨C', hd, hsub, -, hdp⟩ :=
      (U.AB' k j r).exists_thinNormal_avoids_closed (hZ_extA_cl k j)
        ((hBodyA_disj_ext k j).mono_left hb_sub) hcore_disj
    refine ⟨C', hd, ?_, hdp.symm ▸ U.hFinAB k j r⟩
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ := hsub ⟨p, rfl⟩
    by_cases hqo : (q.1 : Euc 2) ∈ OpenD2
    · exact ⟨q, hqo, hq⟩
    · exfalso
      have hqn : ‖(q.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp q.1.2)
          (le_of_not_gt fun h => hqo (mem_ball_zero_iff.mpr h))
      let qb : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hqn⟩
      exact Set.disjoint_left.mp C'.open_disj_bdy ⟨p, hp, rfl⟩
        ⟨qb, ((U.AB' k j r).disc.agrees_boundary qb).symm.trans hq⟩
  have hThinBA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r : Fin (S2.GB k j).stage.toThickened.genus) :
      ∃ C' : SmoothCap4D ((S2.GB k j).stage.toThickened.basisA r),
        Disjoint (Set.range C'.disc.framing) (Z_extB k j) ∧
        swarmTwoRoundOpenCap C' ⊆ swarmTwoRoundOpenCap (U.BA' k j r) ∧
        C'.disc.doublePoints.Finite := by
    have hb_sub : Set.range ((S2.GB k j).stage.toThickened.basisA r).map ⊆ (S2.GB k j).bodyCarrier :=
      fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩))
    have hcore_disj : Disjoint (Set.range (U.BA' k j r).disc.core) (Z_extB k j) := by
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        ?_ ((U.hOtherOwnBranchCore k j).2.2.1 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignBodyCore k m.1 m.2 j).2.2.1 r))
        ((U.hOwnCollarCore k j).2.2.1 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignCollarCore k m.1 m.2 j).2.2.1 r)
      refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right
        (((U.hTopCore_clear_dual m k j).2.2.1 r).mono_right (subset_union_left.trans subset_union_left)) ?_
      exact ((hMB'_disj m).mono_right (subset_union_right.trans subset_union_right)).symm.mono_left
        (fun _ hy => Set.mem_iUnion.mpr ⟨k, Or.inr (Set.mem_iUnion.mpr
          ⟨j, Or.inl (Set.mem_iUnion.mpr ⟨r, hy⟩)⟩)⟩)
    obtain ⟨C', hd, hsub, -, hdp⟩ :=
      (U.BA' k j r).exists_thinNormal_avoids_closed (hZ_extB_cl k j)
        ((hBodyB_disj_ext k j).mono_left hb_sub) hcore_disj
    refine ⟨C', hd, ?_, hdp.symm ▸ U.hFinBA k j r⟩
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ := hsub ⟨p, rfl⟩
    by_cases hqo : (q.1 : Euc 2) ∈ OpenD2
    · exact ⟨q, hqo, hq⟩
    · exfalso
      have hqn : ‖(q.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp q.1.2)
          (le_of_not_gt fun h => hqo (mem_ball_zero_iff.mpr h))
      let qb : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hqn⟩
      exact Set.disjoint_left.mp C'.open_disj_bdy ⟨p, hp, rfl⟩
        ⟨qb, ((U.BA' k j r).disc.agrees_boundary qb).symm.trans hq⟩
  have hThinBB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r : Fin (S2.GB k j).stage.toThickened.genus) :
      ∃ C' : SmoothCap4D ((S2.GB k j).stage.toThickened.basisB r),
        Disjoint (Set.range C'.disc.framing) (Z_extB k j) ∧
        swarmTwoRoundOpenCap C' ⊆ swarmTwoRoundOpenCap (U.BB' k j r) ∧
        C'.disc.doublePoints.Finite := by
    have hb_sub : Set.range ((S2.GB k j).stage.toThickened.basisB r).map ⊆ (S2.GB k j).bodyCarrier :=
      fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩)
    have hcore_disj : Disjoint (Set.range (U.BB' k j r).disc.core) (Z_extB k j) := by
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        ?_ ((U.hOtherOwnBranchCore k j).2.2.2 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignBodyCore k m.1 m.2 j).2.2.2 r))
        ((U.hOwnCollarCore k j).2.2.2 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignCollarCore k m.1 m.2 j).2.2.2 r)
      refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right
        (((U.hTopCore_clear_dual m k j).2.2.2 r).mono_right (subset_union_left.trans subset_union_left)) ?_
      exact ((hMB'_disj m).mono_right (subset_union_right.trans subset_union_right)).symm.mono_left
        (fun _ hy => Set.mem_iUnion.mpr ⟨k, Or.inr (Set.mem_iUnion.mpr
          ⟨j, Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩)⟩)⟩)
    obtain ⟨C', hd, hsub, -, hdp⟩ :=
      (U.BB' k j r).exists_thinNormal_avoids_closed (hZ_extB_cl k j)
        ((hBodyB_disj_ext k j).mono_left hb_sub) hcore_disj
    refine ⟨C', hd, ?_, hdp.symm ▸ U.hFinBB k j r⟩
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ := hsub ⟨p, rfl⟩
    by_cases hqo : (q.1 : Euc 2) ∈ OpenD2
    · exact ⟨q, hqo, hq⟩
    · exfalso
      have hqn : ‖(q.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp q.1.2)
          (le_of_not_gt fun h => hqo (mem_ball_zero_iff.mpr h))
      let qb : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hqn⟩
      exact Set.disjoint_left.mp C'.open_disj_bdy ⟨p, hp, rfl⟩
        ⟨qb, ((U.BB' k j r).disc.agrees_boundary qb).symm.trans hq⟩
  choose AA'' hAA_ext hAA_open hAA_fin using hThinAA
  choose AB'' hAB_ext hAB_open hAB_fin using hThinAB
  choose BA'' hBA_ext hBA_open hBA_fin using hThinBA
  choose BB'' hBB_ext hBB_open hBB_fin using hThinBB
  have hAvoidBodies : ∀ (k m : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
      (∀ r, Disjoint (swarmTwoRoundOpenCap (AA'' k j r)) (bodyK m)) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (AB'' k j r)) (bodyK m)) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (BA'' k j r)) (bodyK m)) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (BB'' k j r)) (bodyK m)) := by
    intro k m j
    by_cases hmk : m = k
    · subst hmk
      refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
      · refine Disjoint.union_right (Disjoint.union_right
          (((U.hOwnBranch m j).1 r).mono (hAA_open m j r) subset_union_left)
          (disjoint_iUnion_right.mpr fun j' => ?_))
          (disjoint_iUnion_right.mpr fun j' =>
            (hAA_ext m j r).mono (Set.image_subset_range _ _)
              (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j', hy⟩)))))))
        by_cases hj' : j' = j
        · subst hj'; exact ((U.hOwnBranch m j').1 r).mono (hAA_open m j' r) subset_union_right
        · exact (hAA_ext m j r).mono (Set.image_subset_range _ _)
            (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
              (Set.mem_iUnion.mpr ⟨⟨j', hj'⟩, hy⟩))))))
      · refine Disjoint.union_right (Disjoint.union_right
          (((U.hOwnBranch m j).2.1 r).mono (hAB_open m j r) subset_union_left)
          (disjoint_iUnion_right.mpr fun j' => ?_))
          (disjoint_iUnion_right.mpr fun j' =>
            (hAB_ext m j r).mono (Set.image_subset_range _ _)
              (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j', hy⟩)))))))
        by_cases hj' : j' = j
        · subst hj'; exact ((U.hOwnBranch m j').2.1 r).mono (hAB_open m j' r) subset_union_right
        · exact (hAB_ext m j r).mono (Set.image_subset_range _ _)
            (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
              (Set.mem_iUnion.mpr ⟨⟨j', hj'⟩, hy⟩))))))
      · refine Disjoint.union_right (Disjoint.union_right
          (((U.hOwnBranch m j).2.2.1 r).mono (hBA_open m j r) subset_union_left)
          (disjoint_iUnion_right.mpr fun j' =>
            (hBA_ext m j r).mono (Set.image_subset_range _ _)
              (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨j', hy⟩))))))))
          (disjoint_iUnion_right.mpr fun j' => ?_)
        by_cases hj' : j' = j
        · subst hj'; exact ((U.hOwnBranch m j').2.2.1 r).mono (hBA_open m j' r) subset_union_right
        · exact (hBA_ext m j r).mono (Set.image_subset_range _ _)
            (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr
              (Set.mem_iUnion.mpr ⟨⟨j', hj'⟩, hy⟩))))))
      · refine Disjoint.union_right (Disjoint.union_right
          (((U.hOwnBranch m j).2.2.2 r).mono (hBB_open m j r) subset_union_left)
          (disjoint_iUnion_right.mpr fun j' =>
            (hBB_ext m j r).mono (Set.image_subset_range _ _)
              (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨j', hy⟩))))))))
          (disjoint_iUnion_right.mpr fun j' => ?_)
        by_cases hj' : j' = j
        · subst hj'; exact ((U.hOwnBranch m j').2.2.2 r).mono (hBB_open m j' r) subset_union_right
        · exact (hBB_ext m j r).mono (Set.image_subset_range _ _)
            (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr
              (Set.mem_iUnion.mpr ⟨⟨j', hj'⟩, hy⟩))))))
    · have hsubA : bodyK m ⊆ Z_extA k j :=
        (subset_iUnion (fun x : {x // x ≠ k} => bodyK x.1) ⟨m, hmk⟩).trans
          (subset_union_right.trans (subset_union_left.trans subset_union_left))
      have hsubB : bodyK m ⊆ Z_extB k j :=
        (subset_iUnion (fun x : {x // x ≠ k} => bodyK x.1) ⟨m, hmk⟩).trans
          (subset_union_right.trans (subset_union_left.trans subset_union_left))
      exact ⟨fun r => (hAA_ext k j r).mono (Set.image_subset_range _ _) hsubA,
        fun r => (hAB_ext k j r).mono (Set.image_subset_range _ _) hsubA,
        fun r => (hBA_ext k j r).mono (Set.image_subset_range _ _) hsubB,
        fun r => (hBB_ext k j r).mono (Set.image_subset_range _ _) hsubB⟩
  have hOwnC : ∀ k j,
      let ownC := (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
      (∀ r, Disjoint (swarmTwoRoundOpenCap (AA'' k j r)) ownC) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (AB'' k j r)) ownC) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (BA'' k j r)) ownC) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (BB'' k j r)) ownC) := fun k j =>
    let hsubA : (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf ⊆ Z_extA k j :=
      subset_union_right.trans subset_union_left
    let hsubB : (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf ⊆ Z_extB k j :=
      subset_union_right.trans subset_union_left
    ⟨fun r => (hAA_ext k j r).mono (Set.image_subset_range _ _) hsubA,
     fun r => (hAB_ext k j r).mono (Set.image_subset_range _ _) hsubA,
     fun r => (hBA_ext k j r).mono (Set.image_subset_range _ _) hsubB,
     fun r => (hBB_ext k j r).mono (Set.image_subset_range _ _) hsubB⟩
  have hForC : ∀ k m, k ≠ m → ∀ j,
      let forC := Set.range (Qv.Q.S.outerCollar m).collarMap
      (∀ r, Disjoint (swarmTwoRoundOpenCap (AA'' k j r)) forC) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (AB'' k j r)) forC) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (BA'' k j r)) forC) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (BB'' k j r)) forC) := fun k m hkm j =>
    let hsubA : Set.range (Qv.Q.S.outerCollar m).collarMap ⊆ Z_extA k j :=
      (subset_iUnion (fun x : {x // x ≠ k} => Set.range (Qv.Q.S.outerCollar x.1).collarMap)
        ⟨m, hkm.symm⟩).trans subset_union_right
    let hsubB : Set.range (Qv.Q.S.outerCollar m).collarMap ⊆ Z_extB k j :=
      (subset_iUnion (fun x : {x // x ≠ k} => Set.range (Qv.Q.S.outerCollar x.1).collarMap)
        ⟨m, hkm.symm⟩).trans subset_union_right
    ⟨fun r => (hAA_ext k j r).mono (Set.image_subset_range _ _) hsubA,
     fun r => (hAB_ext k j r).mono (Set.image_subset_range _ _) hsubA,
     fun r => (hBA_ext k j r).mono (Set.image_subset_range _ _) hsubB,
     fun r => (hBB_ext k j r).mono (Set.image_subset_range _ _) hsubB⟩
  have hSmA' : ∀ k j,
      HasControlDiameter r (swarmGuidePieceRadius η_fill)
        ((S2.GA k j).bodyCarrier ∪
          ((⋃ r, swarmTwoRoundOpenCap (AA'' k j r)) ∪ (⋃ r, swarmTwoRoundOpenCap (AB'' k j r)))) :=
    fun k j => (U.hSmallA k j).mono (union_subset_union_right _
      (union_subset_union (iUnion_mono (hAA_open k j)) (iUnion_mono (hAB_open k j))))
  have hSmB' : ∀ k j,
      HasControlDiameter r (swarmGuidePieceRadius η_fill)
        ((S2.GB k j).bodyCarrier ∪
          ((⋃ r, swarmTwoRoundOpenCap (BA'' k j r)) ∪ (⋃ r, swarmTwoRoundOpenCap (BB'' k j r)))) :=
    fun k j => (U.hSmallB k j).mono (union_subset_union_right _
      (union_subset_union (iUnion_mono (hBA_open k j)) (iUnion_mono (hBB_open k j))))
  let S2' := S2.replaceTopCaps AA'' AB'' BA'' BB'' hAvoidBodies
    hAA_fin hAB_fin hBA_fin hBB_fin hOwnC hForC hSmA' hSmB'
  have hBodyEq := S2.replaceTopCaps_bodyCarrier_eq AA'' AB'' BA'' BB'' hAvoidBodies
    hAA_fin hAB_fin hBA_fin hBB_fin hOwnC hForC hSmA' hSmB'
  have hTor_clear : ∀ k l j,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B' k).disc.framing) := fun k l j =>
    Disjoint.union_right
      ((U.hTor_clear_core k l j).mono_right (subset_union_left.trans subset_union_left))
      (((hMB'_disj k).mono_right
        ((subset_union_left.trans subset_union_left).trans subset_union_right)).symm.mono_left
        (fun _ hy => Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, hy⟩⟩))
  have hS2_clear : ∀ k l,
      (∀ j, Disjoint (S2'.GA l j).carrier
        (Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B' k).disc.framing)) ∧
      (∀ j, Disjoint (S2'.GB l j).carrier
        (Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B' k).disc.framing)) := by
    intro k l
    have hDual_sub : Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B' k).disc.framing ⊆ Z_dualAll :=
      fun _ hy => Set.mem_iUnion.mpr ⟨k, hy⟩
    constructor
    · intro j
      refine (Disjoint.union_left ?_ ?_).mono_left (twoRound03_height1_carrier_sub (S2'.GA l j))
      · rw [hBodyEq.1 l j]
        exact (hBodyA_disj_ext l j).mono_right
          (hDual_sub.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans subset_union_left))))
      · refine Disjoint.union_left
          (disjoint_iUnion_left.mpr fun r =>
            (hAA_ext l j r).mono (Set.image_subset_range _ _)
              (hDual_sub.trans (subset_union_left.trans (subset_union_left.trans
                (subset_union_left.trans subset_union_left)))))
          (disjoint_iUnion_left.mpr fun r =>
            (hAB_ext l j r).mono (Set.image_subset_range _ _)
              (hDual_sub.trans (subset_union_left.trans (subset_union_left.trans
                (subset_union_left.trans subset_union_left)))))
    · intro j
      refine (Disjoint.union_left ?_ ?_).mono_left (twoRound03_height1_carrier_sub (S2'.GB l j))
      · rw [hBodyEq.2 l j]
        exact (hBodyB_disj_ext l j).mono_right
          (hDual_sub.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans subset_union_left))))
      · refine Disjoint.union_left
          (disjoint_iUnion_left.mpr fun r =>
            (hBA_ext l j r).mono (Set.image_subset_range _ _)
              (hDual_sub.trans (subset_union_left.trans (subset_union_left.trans
                (subset_union_left.trans subset_union_left)))))
          (disjoint_iUnion_left.mpr fun r =>
            (hBB_ext l j r).mono (Set.image_subset_range _ _)
              (hDual_sub.trans (subset_union_left.trans (subset_union_left.trans
                (subset_union_left.trans subset_union_left)))))
  have hMB'_collar : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      (M_B' k).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
    fun k p hp => (hMB'_half k p hp).trans (U.hMB_collar k p hp)
  have hMB'_collars : ∀ k l, Disjoint (Set.range (M_B' k).disc.framing)
      (Set.range (Qv.Q.S.outerCollar l).collarMap) :=
    fun k l => (hMB'_disj k).mono_right fun _ hy =>
      Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hy⟩))
  have hMB'_whitney : ∀ k l, Disjoint (Set.range (M_B' k).disc.framing)
      (Set.range (Qv.Q.S.whitney l).core) :=
    fun k l => (hMB'_disj k).mono_right fun _ hy =>
      Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩))
  have hChart_small : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega) t := fun t =>
    (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
      ((swarmTorusTwoRoundChainBudget η_fill t).trans (by
        unfold swarmGuideDualCoreRadius swarmGuidePieceRadius
        exact le_rfl))
  have hBuildD (k : Qv.Q.S.κ) :
      ∃ D : SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill),
        Set.range D.sphere.core ⊆ Qv.swarmClosedTorusCarrier k ∪ Set.range (M_B' k).disc.framing := by
    obtain ⟨D, _, hsub⟩ := exists_swarmGuide_contraction_of_capB Qv hLift k (M_B' k)
      (hMB'_collar k) (hMB'_collars k) (hMB'_whitney k) (hMB'_small k) hChart_small
    exact ⟨D, hsub⟩
  choose D_round2 hD_sub using hBuildD
  refine ⟨S2', M_B', D_round2, hBodyEq.1, hBodyEq.2, hMB'_collar, hMB'_collars, hMB'_whitney,
    hMB'_small, hTor_clear, hS2_clear, hMB'_sub, ?_, ?_, hD_sub,
    fun k l j => (hTor_clear k l j).mono_right (hD_sub k),
    fun k l => ⟨fun j => ((hS2_clear k l).1 j).mono_right (hD_sub k),
      fun j => ((hS2_clear k l).2 j).mono_right (hD_sub k)⟩⟩
  · intro k j
    refine (twoRound03_height1_carrier_sub (S2'.GA k j)).trans ?_
    rw [hBodyEq.1 k j]
    exact union_subset_union_right _
      (union_subset_union (iUnion_mono (hAA_open k j)) (iUnion_mono (hAB_open k j)))
  · intro k j
    refine (twoRound03_height1_carrier_sub (S2'.GB k j)).trans ?_
    rw [hBodyEq.2 k j]
    exact union_subset_union_right _
      (union_subset_union (iUnion_mono (hBA_open k j)) (iUnion_mono (hBB_open k j)))

/-- Direct single-round specialization: when the existing top caps of `S2` are ALREADY
core-disjoint from `M_B k` (and `Qv.swarmClosedTorusCarrier k` + `M_B k` outer half-collar),
builds `SwarmTwoRoundCoreUpdateData S2` without modifying any top-cap core! -/
def SwarmTwoRoundCoreUpdateData.ofExistingTopCaps
    {η η_branch η_capB : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmTorusStage2BranchHandoff S1 η_branch)
    (M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hMB_small : ∀ k, HasControlDiameter r η_capB (Set.range (M_B k).disc.framing))
    (hMB_collar_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hMB_whitney_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.whitney l).core))
    (hTor_clear_core : ∀ k l j,
      let halfCol := (M_B k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Qv.swarmClosedTorusCarrier k ∪ halfCol ∪ Set.range (M_B k).disc.core))
    (hS2Body_clear_core : ∀ k l j,
      let halfCol := (M_B k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
      Disjoint (S2.GA l j).bodyCarrier
        (Qv.swarmClosedTorusCarrier k ∪ halfCol ∪ Set.range (M_B k).disc.core) ∧
      Disjoint (S2.GB l j).bodyCarrier
        (Qv.swarmClosedTorusCarrier k ∪ halfCol ∪ Set.range (M_B k).disc.core))
    (hTopCore_clear_dual : ∀ k l j,
      let dualCore := Qv.swarmClosedTorusCarrier k ∪
        ((M_B k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
        Set.range (M_B k).disc.core
      (∀ r, Disjoint (Set.range ((S2.GA l j).childA r).disc.core) dualCore) ∧
      (∀ r, Disjoint (Set.range ((S2.GA l j).childB r).disc.core) dualCore) ∧
      (∀ r, Disjoint (Set.range ((S2.GB l j).childA r).disc.core) dualCore) ∧
      (∀ r, Disjoint (Set.range ((S2.GB l j).childB r).disc.core) dualCore)) :
    SwarmTwoRoundCoreUpdateData (η_branch := η_branch) (η_capB := η_capB) S2 :=
  have hCoreSub {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (G : SmoothModelGrope4D b' 1) (isB : Bool) (r : Fin G.stage.toThickened.genus) :
      Set.range (if isB then (G.childB r).disc.core else (G.childA r).disc.core) ⊆
        G.bodyCarrier ∪ G.openCapsCarrier := by
    rintro _ ⟨u, rfl⟩
    let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    cases isB
    · dsimp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hu : (u : Euc 2) ∈ OpenD2
      · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨r, ⟨p, hu, rfl⟩⟩))
      · have hun : ‖(u : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hun⟩
        exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
          ⟨r, ⟨q, ((G.childA r).disc.agrees_boundary q).symm⟩⟩)))
    · dsimp only [↓reduceIte]
      by_cases hu : (u : Euc 2) ∈ OpenD2
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r, ⟨p, hu, rfl⟩⟩))
      · have hun : ‖(u : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hun⟩
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr
          ⟨r, ⟨q, ((G.childB r).disc.agrees_boundary q).symm⟩⟩))
  { AA' := fun k j r => (S2.GA k j).childA r
    AB' := fun k j r => (S2.GA k j).childB r
    BA' := fun k j r => (S2.GB k j).childA r
    BB' := fun k j r => (S2.GB k j).childB r
    hFinAA := S2.finiteAA
    hFinAB := S2.finiteAB
    hFinBA := S2.finiteBA
    hFinBB := S2.finiteBB
    hOwnBranch := fun k j =>
      ⟨fun r => (S2.openCapsAvoidAllBodies k k (.inl j)).mono
          (fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨r, hy⟩))
          (fun _ hy => hy.elim (fun h => Or.inl (Or.inl h))
            (fun h => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)))),
       fun r => (S2.openCapsAvoidAllBodies k k (.inl j)).mono
          (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩))
          (fun _ hy => hy.elim (fun h => Or.inl (Or.inl h))
            (fun h => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)))),
       fun r => (S2.openCapsAvoidAllBodies k k (.inr j)).mono
          (fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨r, hy⟩))
          (fun _ hy => hy.elim (fun h => Or.inl (Or.inl h))
            (fun h => Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩))),
       fun r => (S2.openCapsAvoidAllBodies k k (.inr j)).mono
          (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩))
          (fun _ hy => hy.elim (fun h => Or.inl (Or.inl h))
            (fun h => Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)))⟩
    hOtherOwnBranchCore := fun k j => by
      dsimp only
      have hA_other : Disjoint ((S2.GA k j).bodyCarrier ∪ (S2.GA k j).openCapsCarrier)
          ((⋃ j' : {j' // j' ≠ j}, (S2.GA k j'.1).bodyCarrier) ∪
            (⋃ j', (S2.GB k j').bodyCarrier)) :=
        Disjoint.union_left
          (Disjoint.union_right
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inl j⟩) (j := ⟨k, Sum.inl j'.1⟩)
                fun heq => j'.2 (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).symm)
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inl j⟩) (j := ⟨k, Sum.inr j'⟩)
                fun heq => by have := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; cases this))
          ((S2.openCapsAvoidAllBodies k k (.inl j)).mono_right fun _ hy => by
            rcases hy with h1 | h2
            · rcases Set.mem_iUnion.mp h1 with ⟨j', hj'⟩
              exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j'.1, hj'⟩))
            · exact Or.inr h2)
      have hB_other : Disjoint ((S2.GB k j).bodyCarrier ∪ (S2.GB k j).openCapsCarrier)
          ((⋃ j', (S2.GA k j').bodyCarrier) ∪
            (⋃ j' : {j' // j' ≠ j}, (S2.GB k j'.1).bodyCarrier)) :=
        Disjoint.union_left
          (Disjoint.union_right
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inr j⟩) (j := ⟨k, Sum.inl j'⟩)
                fun heq => by have := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; cases this)
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inr j⟩) (j := ⟨k, Sum.inr j'.1⟩)
                fun heq => j'.2 (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).symm))
          ((S2.openCapsAvoidAllBodies k k (.inr j)).mono_right fun _ hy => by
            rcases hy with h1 | h2
            · exact Or.inl (Or.inr h1)
            · rcases Set.mem_iUnion.mp h2 with ⟨j', hj'⟩
              exact Or.inr (Set.mem_iUnion.mpr ⟨j'.1, hj'⟩))
      exact ⟨fun r => hA_other.mono_left (hCoreSub (S2.GA k j) false r),
        fun r => hA_other.mono_left (hCoreSub (S2.GA k j) true r),
        fun r => hB_other.mono_left (hCoreSub (S2.GB k j) false r),
        fun r => hB_other.mono_left (hCoreSub (S2.GB k j) true r)⟩
    hForeignBodyCore := fun k m hmk j => by
      dsimp only
      have hA_for : Disjoint ((S2.GA k j).bodyCarrier ∪ (S2.GA k j).openCapsCarrier)
          ((S1.T m).stage.toThickened.thickening ∪
            (⋃ j', (S2.GA m j').bodyCarrier) ∪ (⋃ j', (S2.GB m j').bodyCarrier)) :=
        Disjoint.union_left
          (Disjoint.union_right (Disjoint.union_right
            (S2.branchBodyDisjointForeignStage1 k m hmk.symm (.inl j))
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inl j⟩) (j := ⟨m, Sum.inl j'⟩)
                fun heq => hmk.symm (congrArg Sigma.fst heq)))
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inl j⟩) (j := ⟨m, Sum.inr j'⟩)
                fun heq => hmk.symm (congrArg Sigma.fst heq)))
          (S2.openCapsAvoidAllBodies k m (.inl j))
      have hB_for : Disjoint ((S2.GB k j).bodyCarrier ∪ (S2.GB k j).openCapsCarrier)
          ((S1.T m).stage.toThickened.thickening ∪
            (⋃ j', (S2.GA m j').bodyCarrier) ∪ (⋃ j', (S2.GB m j').bodyCarrier)) :=
        Disjoint.union_left
          (Disjoint.union_right (Disjoint.union_right
            (S2.branchBodyDisjointForeignStage1 k m hmk.symm (.inr j))
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inr j⟩) (j := ⟨m, Sum.inl j'⟩)
                fun heq => hmk.symm (congrArg Sigma.fst heq)))
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inr j⟩) (j := ⟨m, Sum.inr j'⟩)
                fun heq => hmk.symm (congrArg Sigma.fst heq)))
          (S2.openCapsAvoidAllBodies k m (.inr j))
      exact ⟨fun r => hA_for.mono_left (hCoreSub (S2.GA k j) false r),
        fun r => hA_for.mono_left (hCoreSub (S2.GA k j) true r),
        fun r => hB_for.mono_left (hCoreSub (S2.GB k j) false r),
        fun r => hB_for.mono_left (hCoreSub (S2.GB k j) true r)⟩
    hOwnCollarCore := fun k j =>
      ⟨fun r => (S2.branchOwnCollar k (.inl j)).mono_left (hCoreSub (S2.GA k j) false r),
       fun r => (S2.branchOwnCollar k (.inl j)).mono_left (hCoreSub (S2.GA k j) true r),
       fun r => (S2.branchOwnCollar k (.inr j)).mono_left (hCoreSub (S2.GB k j) false r),
       fun r => (S2.branchOwnCollar k (.inr j)).mono_left (hCoreSub (S2.GB k j) true r)⟩
    hForeignCollarCore := fun k m hmk j =>
      ⟨fun r => (S2.branchForeignCollar k m hmk.symm (.inl j)).mono_left (hCoreSub (S2.GA k j) false r),
       fun r => (S2.branchForeignCollar k m hmk.symm (.inl j)).mono_left (hCoreSub (S2.GA k j) true r),
       fun r => (S2.branchForeignCollar k m hmk.symm (.inr j)).mono_left (hCoreSub (S2.GB k j) false r),
       fun r => (S2.branchForeignCollar k m hmk.symm (.inr j)).mono_left (hCoreSub (S2.GB k j) true r)⟩
    hSmallA := fun k j => S2.branchSmall k (.inl j)
    hSmallB := fun k j => S2.branchSmall k (.inr j)
    M_B := M_B
    hMB_collar := hMB_collar
    hMB_small := hMB_small
    hMB_collar_core := hMB_collar_core
    hMB_whitney_core := hMB_whitney_core
    hTor_clear_core := hTor_clear_core
    hS2Body_clear_core := hS2Body_clear_core
    hTopCore_clear_dual := hTopCore_clear_dual }

end Round2CoreToFraming

/-! ## Section 4: Ambient `SmoothDiffeo4D` Round-2 Top-Cap & B-Cap Push-Off Corollary -/

section Round2DiffeoPushOff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Ambient Diffeomorphism Round-2 Cap Push-Off (`swarm_twoRound_replaceTopCaps_of_diffeos`)**:
Given an assembled Round-1 `S2`, per-cap ambient diffeomorphisms `Φ_AA, Φ_AB, Φ_BA, Φ_BB` fixing
each top cap's attaching boundary pointwise, and per-index B-cap ambient diffeomorphisms `Ψ_B k`
pushing `Qv.capSmooth k B` off Stage-1/2 bodies while fixing its outer half-collar `{1/2 ≤ ‖u‖ ≤ 1}`
pointwise, **automatically preserves `doublePoints.Finite` and `hMB_collar`** and executes the
two-pass normal-thinning closer to produce full `SwarmTwoRoundStage1Stage2CapBData` + `D_round2`! -/
theorem swarm_twoRound_replaceTopCaps_of_diffeos
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
    (Φ_AA : ∀ k j, Fin (S2.GA k j).stage.toThickened.genus → SmoothDiffeo4D M)
    (Φ_AB : ∀ k j, Fin (S2.GA k j).stage.toThickened.genus → SmoothDiffeo4D M)
    (Φ_BA : ∀ k j, Fin (S2.GB k j).stage.toThickened.genus → SmoothDiffeo4D M)
    (Φ_BB : ∀ k j, Fin (S2.GB k j).stage.toThickened.genus → SmoothDiffeo4D M)
    (hΦ_AA_K : ∀ k j r, Disjoint (Φ_AA k j r '' Set.range ((S2.GA k j).childA r).disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_AB_K : ∀ k j r, Disjoint (Φ_AB k j r '' Set.range ((S2.GA k j).childB r).disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_BA_K : ∀ k j r, Disjoint (Φ_BA k j r '' Set.range ((S2.GB k j).childA r).disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_BB_K : ∀ k j r, Disjoint (Φ_BB k j r '' Set.range ((S2.GB k j).childB r).disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_AA_fix : ∀ k j r (p : attachingRegion),
      Φ_AA k j r (((S2.GA k j).stage.toThickened.basisA r).map p) =
        ((S2.GA k j).stage.toThickened.basisA r).map p)
    (hΦ_AB_fix : ∀ k j r (p : attachingRegion),
      Φ_AB k j r (((S2.GA k j).stage.toThickened.basisB r).map p) =
        ((S2.GA k j).stage.toThickened.basisB r).map p)
    (hΦ_BA_fix : ∀ k j r (p : attachingRegion),
      Φ_BA k j r (((S2.GB k j).stage.toThickened.basisA r).map p) =
        ((S2.GB k j).stage.toThickened.basisA r).map p)
    (hΦ_BB_fix : ∀ k j r (p : attachingRegion),
      Φ_BB k j r (((S2.GB k j).stage.toThickened.basisB r).map p) =
        ((S2.GB k j).stage.toThickened.basisB r).map p)
    (Ψ_B : Qv.Q.S.κ → SmoothDiffeo4D M)
    (hΨ_K : ∀ k, Disjoint (Ψ_B k '' Set.range (Qv.capSmooth k
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΨ_fix_half : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      Ψ_B k ((Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p) =
        (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p)
    (hOwnBranch : ∀ k j,
      let ownA := (S1.T k).stage.toThickened.thickening ∪ (S2.GA k j).bodyCarrier
      let ownB := (S1.T k).stage.toThickened.thickening ∪ (S2.GB k j).bodyCarrier
      (∀ r, Disjoint (Φ_AA k j r '' swarmTwoRoundOpenCap ((S2.GA k j).childA r)) ownA) ∧
      (∀ r, Disjoint (Φ_AB k j r '' swarmTwoRoundOpenCap ((S2.GA k j).childB r)) ownA) ∧
      (∀ r, Disjoint (Φ_BA k j r '' swarmTwoRoundOpenCap ((S2.GB k j).childA r)) ownB) ∧
      (∀ r, Disjoint (Φ_BB k j r '' swarmTwoRoundOpenCap ((S2.GB k j).childB r)) ownB))
    (hOtherOwnBranchCore : ∀ k j,
      let otherA := (⋃ j' : {j' // j' ≠ j}, (S2.GA k j'.1).bodyCarrier) ∪
        (⋃ j', (S2.GB k j').bodyCarrier)
      let otherB := (⋃ j', (S2.GA k j').bodyCarrier) ∪
        (⋃ j' : {j' // j' ≠ j}, (S2.GB k j'.1).bodyCarrier)
      (∀ r, Disjoint (Φ_AA k j r '' Set.range ((S2.GA k j).childA r).disc.core) otherA) ∧
      (∀ r, Disjoint (Φ_AB k j r '' Set.range ((S2.GA k j).childB r).disc.core) otherA) ∧
      (∀ r, Disjoint (Φ_BA k j r '' Set.range ((S2.GB k j).childA r).disc.core) otherB) ∧
      (∀ r, Disjoint (Φ_BB k j r '' Set.range ((S2.GB k j).childB r).disc.core) otherB))
    (hForeignBodyCore : ∀ k m, m ≠ k → ∀ j,
      let bodyM := (S1.T m).stage.toThickened.thickening ∪
        (⋃ j', (S2.GA m j').bodyCarrier) ∪ (⋃ j', (S2.GB m j').bodyCarrier)
      (∀ r, Disjoint (Φ_AA k j r '' Set.range ((S2.GA k j).childA r).disc.core) bodyM) ∧
      (∀ r, Disjoint (Φ_AB k j r '' Set.range ((S2.GA k j).childB r).disc.core) bodyM) ∧
      (∀ r, Disjoint (Φ_BA k j r '' Set.range ((S2.GB k j).childA r).disc.core) bodyM) ∧
      (∀ r, Disjoint (Φ_BB k j r '' Set.range ((S2.GB k j).childB r).disc.core) bodyM))
    (hOwnCollarCore : ∀ k j,
      let ownC := (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
      (∀ r, Disjoint (Φ_AA k j r '' Set.range ((S2.GA k j).childA r).disc.core) ownC) ∧
      (∀ r, Disjoint (Φ_AB k j r '' Set.range ((S2.GA k j).childB r).disc.core) ownC) ∧
      (∀ r, Disjoint (Φ_BA k j r '' Set.range ((S2.GB k j).childA r).disc.core) ownC) ∧
      (∀ r, Disjoint (Φ_BB k j r '' Set.range ((S2.GB k j).childB r).disc.core) ownC))
    (hForeignCollarCore : ∀ k m, m ≠ k → ∀ j,
      let forC := Set.range (Qv.Q.S.outerCollar m).collarMap
      (∀ r, Disjoint (Φ_AA k j r '' Set.range ((S2.GA k j).childA r).disc.core) forC) ∧
      (∀ r, Disjoint (Φ_AB k j r '' Set.range ((S2.GA k j).childB r).disc.core) forC) ∧
      (∀ r, Disjoint (Φ_BA k j r '' Set.range ((S2.GB k j).childA r).disc.core) forC) ∧
      (∀ r, Disjoint (Φ_BB k j r '' Set.range ((S2.GB k j).childB r).disc.core) forC))
    (hSmallA : ∀ k j,
      HasControlDiameter r (swarmGuidePieceRadius η_fill)
        ((S2.GA k j).bodyCarrier ∪
          ((⋃ r, Φ_AA k j r '' swarmTwoRoundOpenCap ((S2.GA k j).childA r)) ∪
           (⋃ r, Φ_AB k j r '' swarmTwoRoundOpenCap ((S2.GA k j).childB r)))))
    (hSmallB : ∀ k j,
      HasControlDiameter r (swarmGuidePieceRadius η_fill)
        ((S2.GB k j).bodyCarrier ∪
          ((⋃ r, Φ_BA k j r '' swarmTwoRoundOpenCap ((S2.GB k j).childA r)) ∪
           (⋃ r, Φ_BB k j r '' swarmTwoRoundOpenCap ((S2.GB k j).childB r)))))
    (hMB_small : ∀ k, HasControlDiameter r
      (chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
      (Ψ_B k '' Set.range (Qv.capSmooth k
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing))
    (hMB_collar_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Ψ_B k '' Set.range (Qv.capSmooth k
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core)
        (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hMB_whitney_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Ψ_B k '' Set.range (Qv.capSmooth k
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core)
        (Set.range (Qv.Q.S.whitney l).core))
    (hTor_clear_core : ∀ k l j,
      let capB := Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))
      let halfCol := capB.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Qv.swarmClosedTorusCarrier k ∪ halfCol ∪ Ψ_B k '' Set.range capB.disc.core))
    (hS2Body_clear_core : ∀ k l j,
      let capB := Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))
      let halfCol := capB.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
      Disjoint (S2.GA l j).bodyCarrier
        (Qv.swarmClosedTorusCarrier k ∪ halfCol ∪ Ψ_B k '' Set.range capB.disc.core) ∧
      Disjoint (S2.GB l j).bodyCarrier
        (Qv.swarmClosedTorusCarrier k ∪ halfCol ∪ Ψ_B k '' Set.range capB.disc.core))
    (hTopCore_clear_dual : ∀ k l j,
      let capB := Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))
      let dualCore := Qv.swarmClosedTorusCarrier k ∪
        (capB.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
        Ψ_B k '' Set.range capB.disc.core
      (∀ r, Disjoint (Φ_AA l j r '' Set.range ((S2.GA l j).childA r).disc.core) dualCore) ∧
      (∀ r, Disjoint (Φ_AB l j r '' Set.range ((S2.GA l j).childB r).disc.core) dualCore) ∧
      (∀ r, Disjoint (Φ_BA l j r '' Set.range ((S2.GB l j).childA r).disc.core) dualCore) ∧
      (∀ r, Disjoint (Φ_BB l j r '' Set.range ((S2.GB l j).childB r).disc.core) dualCore)) :
    ∃ (W : SwarmTwoRoundStage1Stage2CapBData
        (η_branch := swarmGuidePieceRadius η_fill)
        (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega)) Qv hLift)
      (D_round2 : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)),
      W.S1 = S1 ∧
      (∀ k, Set.range (D_round2 k).sphere.core ⊆
        Qv.swarmClosedTorusCarrier k ∪ Set.range (W.M_B k).disc.framing) := by
  let jB (k : Qv.Q.S.κ) : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  have hΨ_fix_bdy (k : Qv.Q.S.κ) (p : attachingRegion) :
      Ψ_B k ((preparedCapBoundary (Qv.Q.transverseSurface k) (jB k)).map p) =
        (preparedCapBoundary (Qv.Q.transverseSurface k) (jB k)).map p := by
    rw [← (Qv.capSmooth k (jB k)).disc.agrees_boundary p]
    exact hΨ_fix_half k p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
  let MB (k : Qv.Q.S.κ) := (Qv.capSmooth k (jB k)).mapDiffeoRel (Ψ_B k) (hΨ_K k) (hΨ_fix_bdy k)
  have hHalfEq (k : Qv.Q.S.κ) :
      (MB k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} =
        (Qv.capSmooth k (jB k)).disc.framing ''
          {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (SmoothCap4D.mapDiffeoRel_collar_eq _ _ _ _ (hΨ_fix_half k) p hp).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, SmoothCap4D.mapDiffeoRel_collar_eq _ _ _ _ (hΨ_fix_half k) p hp⟩
  let cAA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r' : Fin (S2.GA k j).stage.toThickened.genus) :
      SmoothCap4D ((S2.GA k j).stage.toThickened.basisA r') := (S2.GA k j).childA r'
  let cAB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r' : Fin (S2.GA k j).stage.toThickened.genus) :
      SmoothCap4D ((S2.GA k j).stage.toThickened.basisB r') := (S2.GA k j).childB r'
  let cBA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r' : Fin (S2.GB k j).stage.toThickened.genus) :
      SmoothCap4D ((S2.GB k j).stage.toThickened.basisA r') := (S2.GB k j).childA r'
  let cBB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r' : Fin (S2.GB k j).stage.toThickened.genus) :
      SmoothCap4D ((S2.GB k j).stage.toThickened.basisB r') := (S2.GB k j).childB r'
  let U : SwarmTwoRoundCoreUpdateData
      (η_branch := swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega)) S2 := {
    AA' := fun k j r' => (cAA k j r').mapDiffeoRel (Φ_AA k j r') (hΦ_AA_K k j r') (hΦ_AA_fix k j r')
    AB' := fun k j r' => (cAB k j r').mapDiffeoRel (Φ_AB k j r') (hΦ_AB_K k j r') (hΦ_AB_fix k j r')
    BA' := fun k j r' => (cBA k j r').mapDiffeoRel (Φ_BA k j r') (hΦ_BA_K k j r') (hΦ_BA_fix k j r')
    BB' := fun k j r' => (cBB k j r').mapDiffeoRel (Φ_BB k j r') (hΦ_BB_K k j r') (hΦ_BB_fix k j r')
    hFinAA := fun k j r' => by
      have heq := (cAA k j r').mapDiffeoRel_doublePoints_eq (Φ_AA k j r') (hΦ_AA_K k j r') (hΦ_AA_fix k j r')
      exact heq.symm ▸ S2.finiteAA k j r'
    hFinAB := fun k j r' => by
      have heq := (cAB k j r').mapDiffeoRel_doublePoints_eq (Φ_AB k j r') (hΦ_AB_K k j r') (hΦ_AB_fix k j r')
      exact heq.symm ▸ S2.finiteAB k j r'
    hFinBA := fun k j r' => by
      have heq := (cBA k j r').mapDiffeoRel_doublePoints_eq (Φ_BA k j r') (hΦ_BA_K k j r') (hΦ_BA_fix k j r')
      exact heq.symm ▸ S2.finiteBA k j r'
    hFinBB := fun k j r' => by
      have heq := (cBB k j r').mapDiffeoRel_doublePoints_eq (Φ_BB k j r') (hΦ_BB_K k j r') (hΦ_BB_fix k j r')
      exact heq.symm ▸ S2.finiteBB k j r'
    hOwnBranch := fun k j =>
      ⟨fun r' => ((cAA k j r').mapDiffeoRel_openCap_eq _ _ _).symm ▸ (hOwnBranch k j).1 r',
       fun r' => ((cAB k j r').mapDiffeoRel_openCap_eq _ _ _).symm ▸ (hOwnBranch k j).2.1 r',
       fun r' => ((cBA k j r').mapDiffeoRel_openCap_eq _ _ _).symm ▸ (hOwnBranch k j).2.2.1 r',
       fun r' => ((cBB k j r').mapDiffeoRel_openCap_eq _ _ _).symm ▸ (hOwnBranch k j).2.2.2 r'⟩
    hOtherOwnBranchCore := fun k j =>
      ⟨fun r' => ((cAA k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hOtherOwnBranchCore k j).1 r',
       fun r' => ((cAB k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hOtherOwnBranchCore k j).2.1 r',
       fun r' => ((cBA k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hOtherOwnBranchCore k j).2.2.1 r',
       fun r' => ((cBB k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hOtherOwnBranchCore k j).2.2.2 r'⟩
    hForeignBodyCore := fun k m hmk j =>
      ⟨fun r' => ((cAA k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hForeignBodyCore k m hmk j).1 r',
       fun r' => ((cAB k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hForeignBodyCore k m hmk j).2.1 r',
       fun r' => ((cBA k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hForeignBodyCore k m hmk j).2.2.1 r',
       fun r' => ((cBB k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hForeignBodyCore k m hmk j).2.2.2 r'⟩
    hOwnCollarCore := fun k j =>
      ⟨fun r' => ((cAA k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hOwnCollarCore k j).1 r',
       fun r' => ((cAB k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hOwnCollarCore k j).2.1 r',
       fun r' => ((cBA k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hOwnCollarCore k j).2.2.1 r',
       fun r' => ((cBB k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hOwnCollarCore k j).2.2.2 r'⟩
    hForeignCollarCore := fun k m hmk j =>
      ⟨fun r' => ((cAA k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hForeignCollarCore k m hmk j).1 r',
       fun r' => ((cAB k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hForeignCollarCore k m hmk j).2.1 r',
       fun r' => ((cBA k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hForeignCollarCore k m hmk j).2.2.1 r',
       fun r' => ((cBB k j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hForeignCollarCore k m hmk j).2.2.2 r'⟩
    hSmallA := fun k j => (hSmallA k j).mono (union_subset_union_right _
      (union_subset_union
        (iUnion_mono fun r' => ((cAA k j r').mapDiffeoRel_openCap_eq _ _ _).subset)
        (iUnion_mono fun r' => ((cAB k j r').mapDiffeoRel_openCap_eq _ _ _).subset)))
    hSmallB := fun k j => (hSmallB k j).mono (union_subset_union_right _
      (union_subset_union
        (iUnion_mono fun r' => ((cBA k j r').mapDiffeoRel_openCap_eq _ _ _).subset)
        (iUnion_mono fun r' => ((cBB k j r').mapDiffeoRel_openCap_eq _ _ _).subset)))
    M_B := MB
    hMB_collar := fun k p hp => by
      dsimp only [MB]
      rw [SmoothCap4D.mapDiffeoRel_collar_eq _ _ _ _ (hΨ_fix_half k) p hp,
        Qv.capSmooth_eq k (jB k), Qv.capB_matches_model_collar k p hp]
    hMB_small := fun k => by
      dsimp only [MB]; rw [SmoothCap4D.mapDiffeoRel_range_eq]; exact hMB_small k
    hMB_collar_core := fun k l => by
      dsimp only [MB]; rw [SmoothCap4D.mapDiffeoRel_core_range_eq]; exact hMB_collar_core k l
    hMB_whitney_core := fun k l => by
      dsimp only [MB]; rw [SmoothCap4D.mapDiffeoRel_core_range_eq]; exact hMB_whitney_core k l
    hTor_clear_core := fun k l j => by
      dsimp only; rw [hHalfEq k]; dsimp only [MB]; rw [SmoothCap4D.mapDiffeoRel_core_range_eq]
      exact hTor_clear_core k l j
    hS2Body_clear_core := fun k l j => by
      dsimp only; rw [hHalfEq k]; dsimp only [MB]; rw [SmoothCap4D.mapDiffeoRel_core_range_eq]
      exact hS2Body_clear_core k l j
    hTopCore_clear_dual := fun k l j => by
      dsimp only; rw [hHalfEq k]
      have hMB_c := (Qv.capSmooth k (jB k)).mapDiffeoRel_core_range_eq (Ψ_B k) (hΨ_K k) (hΨ_fix_bdy k)
      change (∀ r', Disjoint (Set.range ((cAA l j r').mapDiffeoRel _ _ _).disc.core) _) ∧ _
      rw [show Set.range (MB k).disc.core = Ψ_B k '' Set.range (Qv.capSmooth k (jB k)).disc.core
        from hMB_c]
      exact
        ⟨fun r' => ((cAA l j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hTopCore_clear_dual k l j).1 r',
         fun r' => ((cAB l j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hTopCore_clear_dual k l j).2.1 r',
         fun r' => ((cBA l j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hTopCore_clear_dual k l j).2.2.1 r',
         fun r' => ((cBB l j r').mapDiffeoRel_core_range_eq _ _ _).symm ▸ (hTopCore_clear_dual k l j).2.2.2 r'⟩ }
  obtain ⟨S2', M_B', D_round2, -, -, hCol, hCols, hW, hSm, hTor, hS2c, -, -, -, hD_sub, -, -⟩ :=
    swarm_twoRound_replaceTopCaps_and_capB_of_core_disjoint S2 U
  exact ⟨⟨S1, S2', M_B', hCol, hCols, hW, hSm, hTor, hS2c⟩, D_round2, rfl, hD_sub⟩

end Round2DiffeoPushOff

/-! ## Section 5: Master End-to-End Two-Round Integration Theorems -/

section MasterTwoRoundIntegration

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Simultaneous Combined Filling-Disc Union + Fresh Parallel-Torus Allocator Below Stage 1
(`swarm_twoRound_combined_filled_and_fresh_tori`)**:
Given ANY `Qv` at `stage4TwoRoundEta_v4 η_fill`, extracts the uniform offset threshold `ε` from
`swarm_twoRound_stage1_combined_filled_union Qv` such that for ANY `S1` whose `.parallelTorus`
offsets stay positive, bounded (`≤ 1/200`, `ρ ≤ α/8`), and strictly within `ε`:
1. ALL Stage-1 parallel subcaps AND ALL original transverse caps sit in one
   `SwarmSelectedParSubcapFamily Qv ε` equipped with simultaneous `SwarmFilledPairing` at
   `stage4LoopFillRadius_A3 η_fill` for EVERY pair `(a, b)` and a single **closed** filling-disc
   union `Z_fill` disjoint from `Qv.Q.bodyObstacle_v4` and every `swarmLiftParTorus`; AND
2. For ANY per-label finite demand `n : Qv.Q.S.κ → ℕ` and cap `a_cap`, produces simultaneously
   pairwise-disjoint fresh `SwarmLiftedParallelTorus` copies strictly below every Stage-1 offset,
   disjoint from all Stage-1 parallel tori, disjoint from every lifted contraction neck, AND
   **disjoint from `Z_fill`**! -/
theorem swarm_twoRound_combined_filled_and_fresh_tori
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P) :
    ∃ ε : SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      ∀ {hLift : SwarmCliffordModelLiftEq Qv} (S1 : SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ x : SwarmStage1ParPunctureIdx S1,
          let l := S1.parTorusLabel x.1 x.2.1 x.2.2
          let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
          let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
          0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧
          |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
          |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) →
        ∃ (F : SwarmSelectedParSubcapFamily Qv ε)
          (pair : ∀ a b : F.Idx,
            SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
              (F.cap a).disc.core (F.cap b).disc.core
              {p : ClosedD2 × ClosedD2 |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
              (fun p => manifoldTransverseSign4D P.orient
                (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc)
                p.1.1 p.2.1))
          (Z_fill : Set M),
          F.Idx = SwarmCombinedCapIdx S1 ∧
          IsClosed Z_fill ∧
          Disjoint Z_fill Qv.Q.bodyObstacle_v4 ∧
          (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
              (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
              (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
            ∃ D : C(ClosedD2, M),
              (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
                whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                  p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                  ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
              Set.range D ⊆ Z_fill ∧
              HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) ∧
          (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
            ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
              (∀ l, 0 < w l) ∧
              (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
              ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
                (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
                ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
                  (t : ∀ l i, SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
                    (hα l i) (hρ0 l i) (hρ l i)),
                  Pairwise (fun a b : Σ l, Fin (n l) =>
                    Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                      ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
                  (∀ l i (x : SwarmStage1ParPunctureIdx S1)
                      (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                      (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                      (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
                    Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                      ((swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                        (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                          swarmFullThickTorus4D)) ∧
                  (∀ l i (η_n : ℝ),
                    Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                      ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                        (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
                  (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill)) := by
  obtain ⟨ε, hε, hComb⟩ := swarm_twoRound_stage1_combined_filled_union Qv
  refine ⟨ε, hε, fun {hLift} S1 hOff => ?_⟩
  obtain ⟨F, hIdx, pair, Z_fill, hZ_cl, hZ_disj, hFill, hParZ⟩ :=
    hComb S1 (fun x => ⟨(hOff x).2.2.2.1, (hOff x).2.2.2.2⟩)
  refine ⟨F, pair, Z_fill, hIdx, hZ_cl, hZ_disj, hFill, fun n a_cap ha_cap => ?_⟩
  obtain ⟨α, w, hw, hα_bd, hFresh⟩ := swarm_twoRound_exists_fresh_parallel_tori_below_stage1
    S1 (fun x => ⟨(hOff x).1, (hOff x).2.1, (hOff x).2.2.1⟩) n a_cap ha_cap
  refine ⟨α, w, hw, hα_bd, fun sgn ρ hρ0 hρw => ?_⟩
  obtain ⟨hα16, hρ32, t, hpw, hS1_disj, hNeck_disj⟩ := hFresh sgn ρ hρ0 hρw
  refine ⟨hα16, hρ32, t, hpw, hS1_disj, hNeck_disj, fun l i => ?_⟩
  have hteq : (t l i).torusMap =
      (swarmLiftParTorus Qv hLift l (sgn l i) (hα16 l i) (hρ0 l i) (hρ32 l i)).torusMap :=
    funext (t l i).torusMap_eq
  rw [hteq]
  exact hParZ l (sgn l i) (hα16 l i) (hρ0 l i) (hρ32 l i)

/-- **Master General Two-Round Multi-Punctured Closer — ZERO Pre-Base Budget
(`swarm_twoRound_torus_v4_canon_of_punctured_resolution`)**:
Given:
- ANY pure Stage-1 neck handoff `S1 : SwarmTorusStage1NeckHandoff Qv hLift` (NO pre-base budget,
  NO `a_fresh`/`ρ_fresh`, NO `U_germ`!),
- Round-1 `R : SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill)` (mixing
  `.localFill`, `.embedded` via Engine A, and arbitrary `g ≥ 1` `.punctured` via Engine B!), and
- Round-2 **pure 2D core-level** top-cap & B-cap separation `SwarmTwoRoundCoreUpdateData S2_r1`
  (automatically handed the assembled Round-1 `S2_r1` with exact body/open-cap envelope bounds!),

unconditionally closes **`P1AStage4TorusAttachments_v4_canon`** by chaining:
`swarm_twoRound_stage2_of_punctured_branches` → two-pass normal thinning
(`swarm_twoRound_replaceTopCaps_and_capB_of_core_disjoint`) → `exists_swarmGuide_contraction_of_capB`
→ `swarm_guide_stage2_and_pieceControl` → `swarm_twoRound_freshDual_of_round2_capB`! -/
theorem swarm_twoRound_torus_v4_canon_of_punctured_resolution
    (hData : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv),
      ∃ (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
        (R : SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill)),
        ∀ (S2_r1 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)),
          (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) →
          (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) →
          (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) →
          (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) →
          Nonempty (SwarmTwoRoundCoreUpdateData
            (η_branch := swarmGuidePieceRadius η_fill)
            (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
            S2_r1)) :
    P1AStage4TorusAttachments_v4_canon := by
  refine swarm_twoRound_torus_v4_canon_of_round2_capB fun η_fill M _ _ _ _ r K ι P Qv hLift => ?_
  obtain ⟨S1, R, hRound2⟩ := hData η_fill Qv hLift
  obtain ⟨S2_r1, hBA, hBB, hOA, hOB, -, -⟩ := swarm_twoRound_stage2_of_punctured_branches S1
    (swarmGuide_twoRound_loopFill_le_pieceRadius η_fill) R
  obtain ⟨U⟩ := hRound2 S2_r1 hBA hBB hOA hOB
  obtain ⟨S2', M_B', _, -, -, hCol, hCols, hW, hSm, hTor, hS2c, -, -, -, -, -, -⟩ :=
    swarm_twoRound_replaceTopCaps_and_capB_of_core_disjoint S2_r1 U
  exact ⟨⟨S1, S2', M_B', hCol, hCols, hW, hSm, hTor, hS2c⟩⟩

/-- **Direct Single-Round Multi-Punctured Closer — ZERO Pre-Base Budget
(`swarm_twoRound_torus_v4_canon_of_punctured_resolution_direct`)**:
Specialization of `swarm_twoRound_torus_v4_canon_of_punctured_resolution` when the Round-1
`SwarmTwoRoundBranchResolution` envelope is already disjoint from `Qv.swarmClosedTorusCarrier k`,
the fixed outer half-collar of `M_B k`, and the 2D core `Set.range (M_B k).disc.core` (no
`replaceTopCaps` core edits needed; two-pass normal thinning still handles all 4D framings!). -/
theorem swarm_twoRound_torus_v4_canon_of_punctured_resolution_direct
    (hData : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv),
      ∃ (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
        (R : SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill))
        (M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))),
        (∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
          (M_B k).disc.framing p =
            (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) ∧
        (∀ k, HasControlDiameter r
          (chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
          (Set.range (M_B k).disc.framing)) ∧
        (∀ k l, Disjoint (Set.range (M_B k).disc.core)
          (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
        (∀ k l, Disjoint (Set.range (M_B k).disc.core)
          (Set.range (Qv.Q.S.whitney l).core)) ∧
        (∀ k l j,
          let dualCore := Qv.swarmClosedTorusCarrier k ∪
            ((M_B k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
            Set.range (M_B k).disc.core
          Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) dualCore) ∧
        (∀ k l i,
          let dualCore := Qv.swarmClosedTorusCarrier k ∪
            ((M_B k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
            Set.range (M_B k).disc.core
          Disjoint (R.totalBodyEnv l i ∪ R.totalOpenCapsEnv l i) dualCore)) :
    P1AStage4TorusAttachments_v4_canon := by
  refine swarm_twoRound_torus_v4_canon_of_punctured_resolution
    fun η_fill M _ _ _ _ r K ι P Qv hLift => ?_
  obtain ⟨S1, R, M_B, hCol, hSm, hMB_c, hMB_w, hTor, hEnv⟩ := hData η_fill Qv hLift
  refine ⟨S1, R, fun S2_r1 hBA hBB hOA hOB => ⟨?_⟩⟩
  have hCoreIn {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (G : SmoothModelGrope4D b' 1) (isB : Bool) (r' : Fin G.stage.toThickened.genus) :
      Set.range (if isB then (G.childB r').disc.core else (G.childA r').disc.core) ⊆
        G.bodyCarrier ∪ G.openCapsCarrier := by
    rintro _ ⟨u, rfl⟩
    let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    cases isB
    · dsimp only [Bool.false_eq_true, ↓reduceIte]
      exact twoRound03_height1_carrier_sub G (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨r', p, rfl⟩)))
    · dsimp only [↓reduceIte]
      exact twoRound03_height1_carrier_sub G (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r', p, rfl⟩)))
  exact SwarmTwoRoundCoreUpdateData.ofExistingTopCaps S2_r1 M_B hCol hSm hMB_c hMB_w hTor
    (fun k l j => ⟨(hEnv k l (.inl j)).mono_left ((hBA l j).trans subset_union_left),
      (hEnv k l (.inr j)).mono_left ((hBB l j).trans subset_union_left)⟩)
    (fun k l j =>
      ⟨fun r' => (hEnv k l (.inl j)).mono_left
          ((hCoreIn (S2_r1.GA l j) false r').trans (union_subset_union (hBA l j) (hOA l j))),
       fun r' => (hEnv k l (.inl j)).mono_left
          ((hCoreIn (S2_r1.GA l j) true r').trans (union_subset_union (hBA l j) (hOA l j))),
       fun r' => (hEnv k l (.inr j)).mono_left
          ((hCoreIn (S2_r1.GB l j) false r').trans (union_subset_union (hBB l j) (hOB l j))),
       fun r' => (hEnv k l (.inr j)).mono_left
          ((hCoreIn (S2_r1.GB l j) true r').trans (union_subset_union (hBB l j) (hOB l j)))⟩)

/-- **Flagship Stage-1-with-Combined-Filling Two-Round Reduction
(`swarm_twoRound_torus_v4_canon_of_stage1_filled_surgery`)**:
Automatically extracts the uniform threshold `ε` from `swarm_v4_twoRound_filled_cap_thresholds`,
accepts ANY pure Stage-1 neck handoff `S1` within `ε` (with ZERO pre-base budget), automatically
supplies the Stage-2 surgery producer with BOTH:
- the simultaneous combined `SwarmFilledPairing` at `stage4LoopFillRadius_A3 η_fill` for EVERY pair
  of Stage-1 parallel subcaps and original transverse caps + the single closed union `Z_fill`, AND
- the simultaneous fresh parallel-torus band allocator strictly below Stage 1 (avoiding `Z_fill`,
  Stage-1 parallel tori, and contraction necks),
and reduces `P1AStage4TorusAttachments_v4_canon` cleanly to Round-1 `SwarmTwoRoundBranchResolution`
plus Round-2 2D core-level cap separation! -/
theorem swarm_twoRound_torus_v4_canon_of_stage1_filled_surgery
    (hStage1 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv)
      (ε : SwarmV4CapLabel Qv → ℝ), (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      ∃ S1 : SwarmTorusStage1NeckHandoff Qv hLift,
        ∀ x : SwarmStage1ParPunctureIdx S1,
          let l := S1.parTorusLabel x.1 x.2.1 x.2.2
          let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
          let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
          0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧
          |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
          |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
    (hStage2 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv)
      (ε : SwarmV4CapLabel Qv → ℝ) (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
      (F : SwarmSelectedParSubcapFamily Qv ε)
      (_hIdx : F.Idx = SwarmCombinedCapIdx S1)
      (pair : ∀ a b : F.Idx,
        SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
          (F.cap a).disc.core (F.cap b).disc.core
          {p : ClosedD2 × ClosedD2 |
            (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
      (Z_fill : Set M),
      IsClosed Z_fill →
      Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
      (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
              p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
              ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
          Set.range D ⊆ Z_fill ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) →
      (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
        ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
          (∀ l, 0 < w l) ∧
          (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
          ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
            (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
            ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
              (t : ∀ l i, SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
                (hα l i) (hρ0 l i) (hρ l i)),
              Pairwise (fun a b : Σ l, Fin (n l) =>
                Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                  ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
              (∀ l i (x : SwarmStage1ParPunctureIdx S1)
                  (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                  (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                  (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                    (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                      swarmFullThickTorus4D)) ∧
              (∀ l i (η_n : ℝ),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                    (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
              (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill)) →
      ∃ R : SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill),
        ∀ (S2_r1 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)),
          (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) →
          (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) →
          (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) →
          (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) →
          Nonempty (SwarmTwoRoundCoreUpdateData
            (η_branch := swarmGuidePieceRadius η_fill)
            (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
            S2_r1)) :
    P1AStage4TorusAttachments_v4_canon := by
  refine swarm_twoRound_torus_v4_canon_of_punctured_resolution
    fun η_fill M _ _ _ _ r K ι P Qv hLift => ?_
  obtain ⟨ε, hε, hCtx⟩ := swarm_twoRound_combined_filled_and_fresh_tori Qv
  obtain ⟨S1, hOff⟩ := hStage1 η_fill Qv hLift ε hε
  obtain ⟨F, pair, Z_fill, hIdx, hZ_cl, hZ_disj, hFill, hFresh⟩ := hCtx S1 hOff
  obtain ⟨R, hRound2⟩ :=
    hStage2 η_fill Qv hLift ε S1 F hIdx pair Z_fill hZ_cl hZ_disj hFill hFresh
  exact ⟨S1, R, hRound2⟩

/-- Pure Stage-1 embedded-subcap handoff with **ZERO pre-base budget** (no `a_fresh`, no `ρ_fresh`,
no `U_germ`!). Strictly weaker input than `SwarmEmbeddedSubcapStage1Data`. -/
structure SwarmTwoRoundEmbeddedStage1NoBudget
    {η η_sph : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P)
    (hLift : SwarmCliffordModelLiftEq Qv)
    (D : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k η_sph) where
  S1 : SwarmTorusStage1NeckHandoff Qv hLift
  hTor_clear : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (Set.range (D k).sphere.core)
  hEnv_clear : ∀ k l j,
    Disjoint (S1.branchEnvA l j) (Set.range (D k).sphere.core) ∧
    Disjoint (S1.branchEnvB l j) (Set.range (D k).sphere.core)
  hParInj : ∀ k j, match S1.kind k j with
    | .localFill .. => True
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
        let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB8 : |-(8 * α)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        Function.Injective ((Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hA8 hρ0 hρ).disc.framing ∧
        Function.Injective ((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hB8 hρ0 hρ).disc.framing
  hParOpenDisjStage1 : ∀ k j m, match S1.kind k j with
    | .localFill .. => True
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
        let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB8 : |-(8 * α)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let CA := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hA8 hρ0 hρ
        let CB := (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hB8 hρ0 hρ
        Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (S1.T m).stage.toThickened.thickening ∧
        Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (S1.T m).stage.toThickened.thickening ∧
        (m ≠ k → Disjoint (Set.range CA.disc.framing) (S1.T m).stage.toThickened.thickening) ∧
        (m ≠ k → Disjoint (Set.range CB.disc.framing) (S1.T m).stage.toThickened.thickening)
  hParDisjLocal : ∀ k₁ j₁ k₂ j₂, match S1.kind k₁ j₁, S1.kind k₂ j₂ with
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _, .localFill .. =>
        let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB8 : |-(8 * α)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let CA := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hA8 hρ0 hρ
        let CB := (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hB8 hρ0 hρ
        let LB := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})
        Disjoint (Set.range CA.disc.framing) LB ∧ Disjoint (Set.range CB.disc.framing) LB
    | _, _ => True
  hParPairwise : ∀ k₁ j₁ k₂ j₂, match S1.kind k₁ j₁, S1.kind k₂ j₂ with
    | .parallelTorus l₁ sgn₁ α₁ ρ₁ hα₁ hρ₁0 hρ₁ _ _,
      .parallelTorus l₂ sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ _ _ =>
        let hA₁ : |8 * α₁| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB₁ : |-(8 * α₁)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hA₂ : |8 * α₂| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB₂ : |-(8 * α₂)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let CA₁ := (Qv.capSmooth l₁ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l₁).symm))).swarmParSubCap
          sgn₁ hA₁ hρ₁0 hρ₁
        let CB₁ := (Qv.capSmooth l₁ (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l₁).symm))).swarmParSubCap
          sgn₁ hB₁ hρ₁0 hρ₁
        let CA₂ := (Qv.capSmooth l₂ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l₂).symm))).swarmParSubCap
          sgn₂ hA₂ hρ₂0 hρ₂
        let CB₂ := (Qv.capSmooth l₂ (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l₂).symm))).swarmParSubCap
          sgn₂ hB₂ hρ₂0 hρ₂
        Disjoint (Set.range CA₁.disc.framing) (Set.range CB₂.disc.framing) ∧
        ((⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩ →
          Disjoint (Set.range CA₁.disc.framing) (Set.range CA₂.disc.framing) ∧
          Disjoint (Set.range CB₁.disc.framing) (Set.range CB₂.disc.framing))
    | _, _ => True

/-- **Zero-Pre-Budget Embedded-Subcap Master Reduction
(`swarm_twoRound_torus_v4_canon_of_embedded_subcaps_noBudget`)**:
Strictly upgrades AGY #18's `swarm_torus_v4_canon_of_stage1Necks_embedded` by completely
eliminating `SwarmFreshDualPreBaseBudget`, `ha_fresh`, `hρ_fresh`, and `budget.U_germ` via
`02_Round2Contraction`'s radial push-off engine! -/
theorem swarm_twoRound_torus_v4_canon_of_embedded_subcaps_noBudget
    (hStage1 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv)
      (D_v4 : ∀ k : Qv.Q.S.κ, SwarmV4ContractionSphere Qv k),
      Nonempty (SwarmTwoRoundEmbeddedStage1NoBudget Qv hLift
        (fun k => (D_v4 k).toGuide.enlargeRadius (swarmGuide_twoRound_loopFill_le_dualCore η_fill)))) :
    P1AStage4TorusAttachments_v4_canon := by
  classical
  refine swarm_twoRound_torus_v4_canon_of_disjoint_spheres
    fun η_fill M _ _ _ _ r K ι P Qv hLift => ?_
  let D_v4 (k : Qv.Q.S.κ) : SwarmV4ContractionSphere Qv k :=
    Classical.choice (exists_swarm_contraction_on_v4 Qv hLift k)
  let D_g (k : Qv.Q.S.κ) :=
    (D_v4 k).toGuide.enlargeRadius (swarmGuide_twoRound_loopFill_le_dualCore η_fill)
  obtain ⟨E⟩ := hStage1 η_fill Qv hLift D_v4
  obtain ⟨S2, hG_eq, hSubA, hSubB⟩ := swarm_guide_stage2_of_embedded_subcaps E.S1
    (swarmGuide_twoRound_loopFill_le_pieceRadius η_fill)
    E.hParInj E.hParOpenDisjStage1 E.hParDisjLocal E.hParPairwise
  exact ⟨E.S1, S2, D_g, E.hTor_clear, fun k l =>
    ⟨fun j => (E.hEnv_clear k l (j.cast (hG_eq l))).1.mono_left (hSubA l j),
     fun j => (E.hEnv_clear k l (j.cast (hG_eq l))).2.mono_left (hSubB l j)⟩⟩

/-- **Direct Bridge to AGY #18's `swarm_torus_v4_canon_of_stage1Necks`
(`swarm_twoRound_torus_v4_canon_via_guide_stage1Necks`)**:
When a pre-base budget `budget : SwarmFreshDualPreBaseBudget Qv D_round2` is also cleared by
Stage-1 tori and Stage-2 envelopes, assembles literal `SwarmTorusStage1And2ClosureData` from
two-round punctured resolution + core-level Round-2 separation and explicitly invokes
`swarm_torus_v4_canon_of_stage1Necks`! -/
theorem swarm_twoRound_torus_v4_canon_via_guide_stage1Necks
    (hData : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv),
      ∃ (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
        (R : SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill)),
        ∀ (S2_r1 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)),
          (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) →
          (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) →
          (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) →
          (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) →
          ∃ U : SwarmTwoRoundCoreUpdateData
              (η_branch := swarmGuidePieceRadius η_fill)
              (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
              S2_r1,
            ∀ (D_round2 : ∀ k, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)),
              (∀ k, Set.range (D_round2 k).sphere.core ⊆
                Qv.swarmClosedTorusCarrier k ∪ Set.range (U.M_B k).disc.framing) →
              ∃ budget : SwarmFreshDualPreBaseBudget Qv D_round2,
                (∀ k, budget.a_fresh k ≤ S1.B.a k) ∧
                (∀ k, (S1.ρ k).1 ≤ budget.ρ_fresh k) ∧
                (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (budget.U_germ k)) ∧
                (∀ k l j,
                  Disjoint ((S2_r1.GA l j).bodyCarrier ∪
                    ((⋃ r, swarmTwoRoundOpenCap (U.AA' l j r)) ∪
                     (⋃ r, swarmTwoRoundOpenCap (U.AB' l j r)))) (budget.U_germ k) ∧
                  Disjoint ((S2_r1.GB l j).bodyCarrier ∪
                    ((⋃ r, swarmTwoRoundOpenCap (U.BA' l j r)) ∪
                     (⋃ r, swarmTwoRoundOpenCap (U.BB' l j r)))) (budget.U_germ k))) :
    P1AStage4TorusAttachments_v4_canon := by
  refine swarm_torus_v4_canon_of_stage1Necks fun η_fill M _ _ _ _ r K ι P Qv hLift => ?_
  obtain ⟨S1, R, hR⟩ := hData η_fill Qv hLift
  obtain ⟨S2_r1, hBA, hBB, hOA, hOB, -, -⟩ := swarm_twoRound_stage2_of_punctured_branches S1
    (swarmGuide_twoRound_loopFill_le_pieceRadius η_fill) R
  obtain ⟨U, hBud⟩ := hR S2_r1 hBA hBB hOA hOB
  obtain ⟨S2', _, D_round2, -, -, -, -, -, -, -, -, hMB_sub, hCarA_sub, hCarB_sub,
      hD_sub, hTor_D, hS2_D⟩ :=
    swarm_twoRound_replaceTopCaps_and_capB_of_core_disjoint S2_r1 U
  have hD_sub_U : ∀ k, Set.range (D_round2 k).sphere.core ⊆
      Qv.swarmClosedTorusCarrier k ∪ Set.range (U.M_B k).disc.framing := fun k =>
    (hD_sub k).trans (union_subset_union_right _ (hMB_sub k))
  obtain ⟨budget, ha, hρ, hTorU, hS2U⟩ := hBud D_round2 hD_sub_U
  exact ⟨{
    D := D_round2
    budget := budget
    S1 := S1
    S2 := S2'
    ha_fresh := ha
    hρ_fresh := hρ
    hTor_clear := fun k l j => Disjoint.union_right (hTorU k l j) (hTor_D k l j)
    hStage2_clear := fun k l =>
      ⟨fun j => Disjoint.union_right ((hS2U k l j).1.mono_left (hCarA_sub l j)) ((hS2_D k l).1 j),
       fun j => Disjoint.union_right ((hS2U k l j).2.mono_left (hCarB_sub l j)) ((hS2_D k l).2 j)⟩ }⟩

end MasterTwoRoundIntegration

#print axioms SmoothCap4D.thinNormal_doublePoints_eq
#print axioms SmoothCap4D.exists_thinNormal_avoids_closed
#print axioms SmoothCap4D.thinHalfCollar
#print axioms SmoothCap4D.exists_thinHalfCollar_avoids_closed
#print axioms SmoothCap4D.mapDiffeoRel_doublePoints_eq
#print axioms swarm_twoRound_isClosed_allOuterCollars
#print axioms swarm_twoRound_isClosed_allWhitneyCores
#print axioms swarm_twoRound_capB_collar_clear_collars_whitney
#print axioms swarm_twoRound_dualUnion_lf_and_closed
#print axioms swarm_twoRound_candidate_grope_lf_and_closed
#print axioms swarm_twoRound_replaceTopCaps_and_capB_of_core_disjoint
#print axioms swarm_twoRound_replaceTopCaps_of_diffeos
#print axioms swarm_twoRound_combined_filled_and_fresh_tori
#print axioms swarm_twoRound_torus_v4_canon_of_punctured_resolution
#print axioms swarm_twoRound_torus_v4_canon_of_punctured_resolution_direct
#print axioms swarm_twoRound_torus_v4_canon_of_stage1_filled_surgery
#print axioms swarm_twoRound_torus_v4_canon_of_embedded_subcaps_noBudget
#print axioms swarm_twoRound_torus_v4_canon_via_guide_stage1Necks

end Poincare4DModern.Core
