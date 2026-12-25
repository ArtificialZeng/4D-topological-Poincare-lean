-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_02_Stage2TubingEngine.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_01B_ExactCoreUpdate_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusClose3_01_NeckGlue_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 02: Multi-Puncture Cap-to-Fresh-Torus Tubing Engine & `SwarmTwoRoundBranchResolution` Producer
(`BKKPR15_16Stage4_SwarmTorusRound2Prod_02_Stage2TubingEngine`)

Constructs the geometric Round-1 multi-punctured Stage-2 tubing producer turning routed puncture
families on Stage-1 parallel subcaps into literal `.punctured` `SwarmTwoRoundCapBranchData` and
global `SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill)` using hot
`Close3_01_NeckGlue.exists_close3_glued_parTorus_family`:

1. **Core-Injectivity to 4D Punctured-Cap Framing Injectivity (`PuncturedCapThinning`)**:
   - `r2p_thinNormal_extMap_eq_of_le`: on `{‖x‖ ≤ r₀}`, `(C.thinNormal hρ0 hρ1 hr0 hr1).disc.extMap`
     equals `C.disc.extMap (x, ρ • v)` verbatim.
   - `SmoothCap4D.exists_thinNormal_injOn_punctured_v5`: given ANY `C : SmoothCap4D b` and compact
     `K_base ⊆ ClosedD2` on which `C.disc.core` is injective (e.g., after removing open puncture
     discs around all self-intersections!), automatically extracts `(r_inj, ρ_inj)` such that
     `(C.thinNormal ρ' r₀).disc.extMap` is globally injective on `handleToEuc4 '' {p | p.1 ∈ K_base}`!
   - `r2p_seam_open_of_close3`: converts `Close3GluedNeckTorus.hseam_collar_eq` + `C'.bij_fderiv`
     directly into the exact `SwarmTwoRoundCapBranchData.punctured.hseam_open` condition!
2. **Multi-Puncture Cap Tubing Engine (`MultiPunctureCapTubing`)**:
   - `SwarmRound2CapPunctureRoute`: packages a single smooth guide-box route from a puncture
     center `u_s ∈ OpenD2` on `C : SmoothCap4D b` to a fresh parallel Clifford torus
     `swarmLiftParTorus Qv hLift l_t false α ρ_par` strictly below Stage-1 offsets.
   - `swarm_round2Prod_punctured_capBranch_of_routes`: invokes `exists_close3_glued_parTorus_family`
     at every puncture `j : Fin g`, selects ONE uniform normal width `ρ'` and thinning radius `r₀`,
     verifies `hC_inj`, `hbase_inter_torus`, `hseam_glue`, `hseam_open`, `htor_pw`, `htor_K`, and
     outputs a literal `.punctured` `SwarmTwoRoundCapBranchData b S_lower` with exact `bodyEnv` and
     `openCapsEnv` containment plus star-union diameter control!
   - `SwarmRound2RoutedStage2Spec` & `swarm_round2Prod_branchResolution_of_routedCaps`: global
     assembler mixing `.embedded` and multi-punctured `.punctured` Stage-2 cap branches into a
     literal `SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill)`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Punctured-Cap Normal Thinning, Automatic 4D Injectivity & Seam Openness -/

section PuncturedCapThinning

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- On `{‖x‖ ≤ r₀}`, `(C.thinNormal hρ0 hρ1 hr0 hr1).disc.extMap` scales the normal fiber by
constant factor `ρ`. -/
lemma r2p_thinNormal_extMap_eq_of_le
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    {x v : Euc 2} (hx : ‖x‖ ≤ r₀) :
    (C.thinNormal hρ0 hρ1 hr0 hr1).disc.extMap (euc2ProdToEuc4 (x, v)) =
      C.disc.extMap (euc2ProdToEuc4 (x, ρ • v)) := by
  change C.disc.extMap (thinNormalMap4D ρ r₀ (euc2ProdToEuc4 (x, v))) = _
  unfold thinNormalMap4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, thinNormalScale_eq_rho hr1 hx]

/-- **Core-Injectivity to 4D Punctured-Cap Framing Injectivity (`SmoothCap4D.exists_thinNormal_injOn_punctured_v5`)**:
Given ANY `C : SmoothCap4D b` and ANY compact base `K_base ⊆ ClosedD2` on which the 2D core
`C.disc.core` is injective, automatically produces `r_inj ∈ (0, 1)` and `ρ_inj ∈ (0, 1]` such that
for EVERY `r₀ ∈ [r_inj, 1)` and `ρ' ∈ (0, ρ_inj]`, `(C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap`
is globally injective on `handleToEuc4 '' {p : StandardHandle | p.1 ∈ K_base}`! -/
theorem _root_.Poincare4DModern.Core.SmoothCap4D.exists_thinNormal_injOn_punctured_v5
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {K_base : Set ClosedD2} (hK_cl : IsClosed K_base)
    (hCore_inj : Set.InjOn C.disc.core K_base) :
    ∃ r_inj ρ_inj : ℝ,
      0 < r_inj ∧ r_inj < 1 ∧ 0 < ρ_inj ∧ ρ_inj ≤ 1 ∧
      ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
        r_inj ≤ r₀ → ρ' ≤ ρ_inj →
        Set.InjOn (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap
          (handleToEuc4 '' {p : StandardHandle | p.1 ∈ K_base}) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let A : Set StandardHandle :=
    {p : StandardHandle | p.1 ∈ K_base ∧ (p.2 : Euc 2) = 0} ∪
    {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1}
  have hInjA : Set.InjOn C.disc.framing A := by
    have hBdy_inj : ∀ p q : StandardHandle, ‖(p.1 : Euc 2)‖ = 1 → ‖(q.1 : Euc 2)‖ = 1 →
        C.disc.framing p = C.disc.framing q → p = q := fun p q hp hq hEq => by
      let p' : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
      let q' : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq⟩
      have hmb : b.map p' = b.map q' := (C.disc.agrees_boundary p').symm.trans (hEq.trans (C.disc.agrees_boundary q'))
      exact congrArg Subtype.val (b.isEmbedding.injective hmb)
    rintro p (⟨hpK, hp0⟩ | hp1) q (⟨hqK, hq0⟩ | hq1) hEq
    · have hp_eq : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp0)
      have hq_eq : q = (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hq0)
      have hc : C.disc.core p.1 = C.disc.core q.1 := by
        change C.disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) =
          C.disc.framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← hp_eq, ← hq_eq]; exact hEq
      rw [hp_eq, hq_eq, hCore_inj hpK hqK hc]
    · by_cases hp1' : ‖(p.1 : Euc 2)‖ = 1
      · exact hBdy_inj p q hp1' hq1 hEq
      · exfalso
        have hp_open : (p.1 : Euc 2) ∈ OpenD2 :=
          mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hp1')
        let q' : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
        exact Set.disjoint_left.mp C.open_disj_bdy ⟨p, hp_open, rfl⟩
          ⟨q', (C.disc.agrees_boundary q').symm.trans hEq.symm⟩
    · by_cases hq1' : ‖(q.1 : Euc 2)‖ = 1
      · exact hBdy_inj p q hp1 hq1' hEq
      · exfalso
        have hq_open : (q.1 : Euc 2) ∈ OpenD2 :=
          mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.1.2) hq1')
        let p' : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Set.disjoint_left.mp C.open_disj_bdy ⟨q, hq_open, rfl⟩
          ⟨p', (C.disc.agrees_boundary p').symm.trans hEq⟩
    · exact hBdy_inj p q hp1 hq1 hEq
  have hLoc (p : StandardHandle) : ∃ U : Set StandardHandle, IsOpen U ∧ p ∈ U ∧ Set.InjOn C.disc.framing U := by
    obtain ⟨V, hV_nhds, hV_inj⟩ := C.disc.locally_injective p
    obtain ⟨U, hUV, hU_open, hpU⟩ := _root_.mem_nhds_iff.mp hV_nhds
    exact ⟨U, hU_open, hpU, hV_inj.mono hUV⟩
  choose U_loc hU_open hU_mem hU_inj using hLoc
  let W_diag : Set (StandardHandle × StandardHandle) := ⋃ p : StandardHandle, U_loc p ×ˢ U_loc p
  have hW_open : IsOpen W_diag := isOpen_iUnion fun p => (hU_open p).prod (hU_open p)
  let K_cyl : Set StandardHandle := {p : StandardHandle | p.1 ∈ K_base}
  have hKcyl_cl : IsClosed K_cyl := hK_cl.preimage continuous_fst
  let B_bad : Set (StandardHandle × StandardHandle) :=
    ({pq : StandardHandle × StandardHandle | C.disc.framing pq.1 = C.disc.framing pq.2} \ W_diag) ∩
      (K_cyl ×ˢ K_cyl)
  have hB_cpt : IsCompact B_bad :=
    (((isClosed_eq (C.disc.framing.continuous.comp continuous_fst)
      (C.disc.framing.continuous.comp continuous_snd)).sdiff hW_open).inter
      (hKcyl_cl.prod hKcyl_cl)).isCompact
  let f : StandardHandle → ℝ := fun p => min (1 - ‖(p.1 : Euc 2)‖) ‖(p.2 : Euc 2)‖
  have hf_cont : Continuous f :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst).norm).min
      (continuous_subtype_val.comp continuous_snd).norm
  let g : StandardHandle × StandardHandle → ℝ := fun pq => max (f pq.1) (f pq.2)
  have hg_cont : Continuous g := (hf_cont.comp continuous_fst).max (hf_cont.comp continuous_snd)
  have hpos_of_bad : ∀ pq ∈ B_bad, 0 < g pq := by
    rintro ⟨p, q⟩ ⟨⟨hEq, hnotW⟩, hpK, hqK⟩
    by_contra hle
    push Not at hle
    have hfp : f p ≤ 0 := (le_max_left _ _).trans hle
    have hfq : f q ≤ 0 := (le_max_right _ _).trans hle
    have hmemA (r : StandardHandle) (hrK : r.1 ∈ K_base) (hfr : f r ≤ 0) : r ∈ A := by
      rcases min_le_iff.mp hfr with h1 | h2
      · right; exact le_antisymm (mem_closedBall_zero_iff.mp r.1.2) (by linarith)
      · left; exact ⟨hrK, norm_eq_zero.mp (le_antisymm h2 (norm_nonneg _))⟩
    have hpq : p = q := hInjA (hmemA p hpK hfp) (hmemA q hqK hfq) hEq
    subst hpq
    exact hnotW (Set.mem_iUnion.mpr ⟨p, hU_mem p, hU_mem p⟩)
  have hExist_delta : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ pq ∈ B_bad, δ < g pq := by
    by_cases hne : B_bad.Nonempty
    · obtain ⟨pq₀, hpq₀, hmin⟩ := hB_cpt.exists_isMinOn hne hg_cont.continuousOn
      have hm_pos : 0 < g pq₀ := hpos_of_bad pq₀ hpq₀
      refine ⟨min (1 / 2) (g pq₀ / 2), lt_min (by norm_num) (half_pos hm_pos), min_le_left _ _, fun pq hpq => ?_⟩
      exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (by linarith) (hmin hpq))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 2, by norm_num, le_rfl, fun pq hpq => by rw [hne] at hpq; exact hpq.elim⟩
  obtain ⟨δ, hδ0, hδ_half, hδ_lt⟩ := hExist_delta
  refine ⟨1 - δ, δ, by linarith, by linarith, hδ0, by linarith, fun {ρ' r₀} hρ'0 hρ'1 hr0 hr1 hr_ge hρ_le => ?_⟩
  rintro _ ⟨p, hpK, rfl⟩ _ ⟨q, hqK, rfl⟩ hEq
  rw [(C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap_eq p,
    (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap_eq q] at hEq
  let mkThin : StandardHandle → StandardHandle := fun r =>
    let s : ℝ := thinNormalScale ρ' r₀ ‖(r.1 : Euc 2)‖
    (r.1, ⟨s • (r.2 : Euc 2), by
      have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp r.2.2]⟩)
  have hThin_f (r : StandardHandle) : f (mkThin r) ≤ δ := by
    dsimp only [f, mkThin]
    by_cases hr : r₀ ≤ ‖(r.1 : Euc 2)‖
    · exact (min_le_left _ _).trans (by linarith)
    · push Not at hr
      refine (min_le_right _ _).trans ?_
      change ‖thinNormalScale ρ' r₀ ‖(r.1 : Euc 2)‖ • (r.2 : Euc 2)‖ ≤ δ
      rw [thinNormalScale_eq_rho hr1 hr.le, norm_smul, Real.norm_of_nonneg hρ'0.le]
      exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp r.2.2)).trans hρ_le
  have hC_eq : C.disc.framing (mkThin p) = C.disc.framing (mkThin q) := hEq
  have hInW : (mkThin p, mkThin q) ∈ W_diag := by
    by_contra hnotW
    have hbad : (mkThin p, mkThin q) ∈ B_bad := ⟨⟨hC_eq, hnotW⟩, hpK, hqK⟩
    have hlt := hδ_lt _ hbad
    have hle : g (mkThin p, mkThin q) ≤ δ := max_le (hThin_f p) (hThin_f q)
    linarith
  rcases Set.mem_iUnion.mp hInW with ⟨r, hpr, hqr⟩
  have hmk_eq : mkThin p = mkThin q := hU_inj r hpr hqr hC_eq
  have h1 : p.1 = q.1 := by
    have h := congrArg (fun x : StandardHandle => x.1) hmk_eq
    exact h
  have h2 : p.2 = q.2 := by
    have hv := congrArg (fun x : StandardHandle => (x.2 : Euc 2)) hmk_eq
    dsimp only [mkThin] at hv
    rw [h1] at hv
    have hs_pos : 0 < thinNormalScale ρ' r₀ ‖(q.1 : Euc 2)‖ :=
      lt_of_lt_of_le hρ'0 (thinNormalScale_bounds hρ'1 _).1
    exact Subtype.ext (smul_right_injective (Euc 2) hs_pos.ne' hv)
  exact congrArg handleToEuc4 (Prod.ext h1 h2)

/-- **Seam Openness from `Close3GluedNeckTorus` (`r2p_seam_open_of_close3`)**:
Directly converts `Close3GluedNeckTorus.hseam_collar_eq` plus `C'.bij_fderiv` into the exact
`SwarmTwoRoundCapBranchData.punctured.hseam_open` condition! -/
theorem r2p_seam_open_of_close3
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    {g : ℕ} (u_c : Fin g → Euc 2) (r_c : Fin g → ℝ)
    (hr_pos : ∀ l, 0 < r_c l)
    (hu_in_r0 : ∀ l, ‖u_c l‖ + (65 / 64 : ℝ) * r_c l < r₀)
    (hu_gap : Pairwise fun l₁ l₂ => r_c l₁ + r_c l₂ < ‖u_c l₁ - u_c l₂‖)
    (j : Fin g) {torusMap : Euc4 → M}
    (hseam_collar_eq : ∀ u v : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ∃ z ∈ modelPuncturedTorus4D,
        (‖u‖ < 1 → ‖v‖ < 1 → z ∈ modelPuncturedTorus4DInt) ∧
        torusMap z = C.disc.extMap (euc2ProdToEuc4 (u_c j + r_c j • u, ρ' • v)))
    (p : StandardHandle) (hp : ‖(p.1 : Euc 2) - u_c j‖ = r_c j) (hpv : (p.2 : Euc 2) ∈ OpenD2) :
    let C' := C.thinNormal hρ'0 hρ'1 hr0 hr1
    ∃ W : Set M, IsOpen W ∧ C'.disc.extMap (handleToEuc4 p) ∈ W ∧
      W ⊆ C'.disc.extMap '' (handleToEuc4 '' (handleInterior ∩
            {q : StandardHandle | ∀ l, r_c l < ‖(q.1 : Euc 2) - u_c l‖})) ∪
          (torusMap '' modelPuncturedTorus4DInt) ∪
          C'.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u_c j‖ = r_c j} ∩
            {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})) := by
  intro C'
  set z₀ : Euc4 := handleToEuc4 p
  let e := chartAt Euc4 (C'.disc.extMap z₀)
  let locF : Euc4 → Euc4 := e ∘ C'.disc.extMap
  have hloc_cd : ContDiffAt ℝ ∞ locF z₀ := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ C'.disc.contMDiff_extMap.contMDiffAt)
  let eL : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ locF z₀).toLinearMap (C'.bij_fderiv p)).toContinuousLinearEquiv
  have hfd : HasFDerivAt locF (eL : Euc4 →L[ℝ] Euc4) z₀ := (hloc_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hloc_cd.toOpenPartialHomeomorph locF hfd (by simp)
  have hz₀_src : z₀ ∈ ph.source := hloc_cd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hph_coe : ∀ z, ph z = locF z := fun z => congrFun (hloc_cd.toOpenPartialHomeomorph_coe hfd (by simp)) z
  have hp_norm_r0 : ‖(p.1 : Euc 2)‖ < r₀ := by
    have htri := norm_add_le (u_c j) ((p.1 : Euc 2) - u_c j)
    rw [add_sub_cancel] at htri
    linarith [hu_in_r0 j, hr_pos j]
  have hp_other : ∀ l : Fin g, l ≠ j → r_c l < ‖(p.1 : Euc 2) - u_c l‖ := fun l hlj => by
    have hgap := hu_gap hlj
    have htri := norm_sub_le ((p.1 : Euc 2) - u_c l) ((p.1 : Euc 2) - u_c j)
    rw [show ((p.1 : Euc 2) - u_c l) - ((p.1 : Euc 2) - u_c j) = u_c j - u_c l by abel,
      norm_sub_rev (u_c j) (u_c l)] at htri
    linarith
  let Up : Set Euc4 :=
    ph.source ∩ (C'.disc.extMap ⁻¹' e.source) ∩
    {z : Euc4 | ‖euc4FstCLM z‖ < r₀} ∩
    {z : Euc4 | ‖euc4SndCLM z‖ < 1} ∩
    (⋂ l : {l : Fin g // l ≠ j}, {z : Euc4 | r_c l.1 < ‖euc4FstCLM z - u_c l.1‖}) ∩
    {z : Euc4 | (63 / 64 : ℝ) * r_c j < ‖euc4FstCLM z - u_c j‖ ∧
      ‖euc4FstCLM z - u_c j‖ < (65 / 64 : ℝ) * r_c j}
  have hUp_open : IsOpen Up :=
    ((((ph.open_source.inter (e.open_source.preimage C'.disc.contMDiff_extMap.continuous)).inter
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const)).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)).inter
      (isOpen_iInter_of_finite fun l =>
        isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm)).inter
      ((isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).inter
        (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const))
  have hz₀_Up : z₀ ∈ Up := by
    refine ⟨⟨⟨⟨⟨hz₀_src, mem_chart_source Euc4 _⟩, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1‖ < r₀
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp_norm_r0
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2‖ < 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_zero_iff.mp hpv
    · refine mem_iInter.mpr fun l => ?_
      change r_c l.1 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1 - u_c l.1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp_other l.1 l.2
    · change (63 / 64 : ℝ) * r_c j < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1 - u_c j‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hp]; linarith [hr_pos j]
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1 - u_c j‖ < (65 / 64 : ℝ) * r_c j
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hp]; linarith [hr_pos j]
  have hUp_sub_src : Up ⊆ ph.source := fun _ h => h.1.1.1.1.1
  let W : Set M := e.source ∩ e ⁻¹' (ph '' Up)
  have hW_open : IsOpen W :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      (ph.isOpen_image_of_subset_source hUp_open hUp_sub_src)
  have hW_mem : C'.disc.extMap z₀ ∈ W := ⟨mem_chart_source Euc4 _, ⟨z₀, hz₀_Up, hph_coe z₀⟩⟩
  refine ⟨W, hW_open, hW_mem, ?_⟩
  rintro y ⟨hy_src, ⟨z, hzUp, hphz⟩⟩
  have hy_eq : y = C'.disc.extMap z := by
    have hz_esrc : C'.disc.extMap z ∈ e.source := hzUp.1.1.1.1.2
    rw [hph_coe z] at hphz
    exact e.injOn hy_src hz_esrc hphz.symm
  rw [hy_eq]
  let x : Euc 2 := euc4FstCLM z
  let v : Euc 2 := euc4SndCLM z
  have hz_eq : z = euc2ProdToEuc4 (x, v) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
  have hx_lt_r0 : ‖x‖ < r₀ := hzUp.1.1.1.2
  have hv_lt_1 : ‖v‖ < 1 := hzUp.1.1.2
  have hother : ∀ l : Fin g, l ≠ j → r_c l < ‖x - u_c l‖ := fun l hlj =>
    Set.mem_iInter.mp hzUp.1.2 ⟨l, hlj⟩
  have hlo : (63 / 64 : ℝ) * r_c j < ‖x - u_c j‖ := hzUp.2.1
  have hx_lt_1 : ‖x‖ < 1 := hx_lt_r0.trans hr1
  let qH : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hx_lt_1.le⟩,
    ⟨v, mem_closedBall_zero_iff.mpr hv_lt_1.le⟩)
  have hqH_eq : handleToEuc4 qH = z := hz_eq.symm
  rcases lt_trichotomy ‖x - u_c j‖ (r_c j) with hlt | heq | hgt
  · left; right
    let u' : Euc 2 := (r_c j)⁻¹ • (x - u_c j)
    have hu'_norm : ‖u'‖ = (r_c j)⁻¹ * ‖x - u_c j‖ := by
      dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos j).le)]
    have hu'_ge : 63 / 64 ≤ ‖u'‖ := by
      rw [hu'_norm, inv_mul_eq_div, le_div_iff₀ (hr_pos j)]; linarith
    have hu'_lt : ‖u'‖ < 1 := by
      rw [hu'_norm, inv_mul_eq_div, div_lt_one (hr_pos j)]; exact hlt
    obtain ⟨w, hw_dom, hw_int, hw_eq⟩ := hseam_collar_eq u' v hu'_ge hu'_lt.le hv_lt_1.le
    refine ⟨w, hw_int hu'_lt hv_lt_1, ?_⟩
    rw [hw_eq, hz_eq, r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0 hr1 hx_lt_r0.le]
    congr 2
    dsimp only [u']; rw [smul_smul, mul_inv_cancel₀ (hr_pos j).ne', one_smul, add_sub_cancel]
  · right
    exact ⟨z, ⟨qH, ⟨heq, mem_ball_zero_iff.mpr hv_lt_1⟩, hqH_eq⟩, rfl⟩
  · left; left
    refine ⟨z, ⟨qH, ⟨⟨mem_ball_zero_iff.mpr hx_lt_1, mem_ball_zero_iff.mpr hv_lt_1⟩, fun l => ?_⟩, hqH_eq⟩, rfl⟩
    by_cases hlj : l = j
    · subst hlj; exact hgt
    · exact hother l hlj

end PuncturedCapThinning

/-! ## Section 2: Multi-Puncture Cap-to-Fresh-Torus Tubing Engine & Global Resolution Assembler -/

section MultiPunctureCapTubing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Single smooth puncture route on a candidate Stage-2 cap `C : SmoothCap4D b` routing a puncture
at center `u_s ∈ OpenD2` through a regular embedded 4D guide box `E '' close3GuideBox L R_cap ε_cap`
into a fresh parallel Clifford torus `swarmLiftParTorus Qv hLift l_t false α ρ_par`! -/
structure SwarmRound2CapPunctureRoute
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D b) where
  l_t : Qv.Q.S.κ
  α : ℝ
  ρ_par : ℝ
  hα0 : 0 < α
  hα : α ≤ 1 / 200
  hρ0 : 0 < ρ_par
  hρ : ρ_par ≤ α / 8
  E : Euc4 → M
  U_E : Set Euc4
  hUE_open : IsOpen U_E
  hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E
  hE_bij : ∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p)
  hE_inj : Set.InjOn E U_E
  L : ℝ
  R_cap : ℝ
  ε_cap : ℝ
  r_H : ℝ
  r_start_max : ℝ
  ρ_max_in : ℝ
  hL : 0 < L
  hRcap : 0 < R_cap
  hεcap : 0 < ε_cap
  hrH0 : 0 < r_H
  hrH_lt : r_H < 1 / 4
  hrs_max : 0 < r_start_max
  hρ_max_in : 0 < ρ_max_in
  hBox_sub : close3GuideBox L R_cap ε_cap ⊆ U_E
  u_s : Euc 2
  hu_s_rH : ‖u_s‖ + r_H / 2 < 1
  H_start : Euc4 → Euc4
  H_end : Euc4 → Euc4
  hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H)
  hHs0 : H_start 0 = 0
  hHs_bij : Function.Bijective (fderiv ℝ H_start 0)
  hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))
  hHs_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
    (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0
  hHs_sub : ∀ z ∈ Metric.ball (0 : Euc4) r_H, H_start z ∈ U_E
  hHs_eq : ∀ u v : Euc 2, euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) r_H →
    E (H_start (euc2ProdToEuc4 (u, v))) = C.disc.extMap (euc2ProdToEuc4 (u_s + u, v))
  hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H)
  hHe0 : H_end 0 = 0
  hHe_bij : Function.Bijective (fderiv ℝ H_end 0)
  hAe_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_end 0).comp (euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))
  hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
    (euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u, 0)))).1 ≠ 0
  hHe_sub : ∀ z ∈ Metric.ball (0 : Euc4) r_H,
    euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end z ∈ U_E
  hHe_eq : ∀ u v : Euc 2, euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) r_H →
    E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end (euc2ProdToEuc4 (u, v))) =
      (swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap
        (torusChordMap (euc2ProdToEuc4 (u, tgReflX2D false v)))
  hBox_disj_far : Disjoint (E '' close3GuideBox L R_cap ε_cap)
    ((swarmLiftParTorus Qv hLift l_t false
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        (swarmFullThickTorus4D \ close3ChordBall (r_H / 2)))
  /-- Far cap framing avoids the guide box, and the entire cap framing avoids the fresh torus. -/
  hBox_disj_cap_far : Disjoint
    (C.disc.framing '' {p : StandardHandle | r_H / 2 < ‖(p.1 : Euc 2) - u_s‖})
    (E '' close3GuideBox L R_cap ε_cap)
  hTorus_disj_cap : Disjoint
    (Set.range C.disc.framing)
    ((swarmLiftParTorus Qv hLift l_t false
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        swarmFullThickTorus4D)

namespace SwarmRound2CapPunctureRoute

/-- Explicit ambient body envelope of a single puncture route: guide box union fresh parallel torus. -/
def env
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmRound2CapPunctureRoute Qv hLift C) : Set M :=
  R.E '' close3GuideBox R.L R.R_cap R.ε_cap ∪
    (swarmLiftParTorus Qv hLift R.l_t false
      (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
      (by linarith [R.hα, R.hρ])).torusMap '' swarmFullThickTorus4D

lemma parTorus_image_eq_false
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmRound2CapPunctureRoute Qv hLift C) (sgn : Bool) :
    let hα16 : |R.α| ≤ 1 / 16 := by rw [abs_of_pos R.hα0]; linarith [R.hα]
    let hρ32 : R.ρ_par ≤ 1 / 32 := by linarith [R.hα, R.hρ]
    (swarmLiftParTorus Qv hLift R.l_t sgn hα16 R.hρ0 hρ32).torusMap '' swarmFullThickTorus4D =
    (swarmLiftParTorus Qv hLift R.l_t false hα16 R.hρ0 hρ32).torusMap '' swarmFullThickTorus4D := by
  intro hα16 hρ32
  have hEq : swarmParTorusMap sgn R.α R.ρ_par '' swarmFullThickTorus4D =
      swarmParTorusMap false R.α R.ρ_par '' swarmFullThickTorus4D := by
    have h0 := swarmParTorusMap_far_image_eq sgn R.α R.ρ_par 0
    have hempty : close3ChordBall (0 : ℝ) = ∅ := by
      ext z; simp only [close3ChordBall, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _; exact norm_nonneg _
    simpa [hempty] using h0
  change ((Qv.Q.cornerChart R.l_t).chart.scaledEmbed ∘ swarmParTorusMap sgn R.α R.ρ_par) '' swarmFullThickTorus4D =
    ((Qv.Q.cornerChart R.l_t).chart.scaledEmbed ∘ swarmParTorusMap false R.α R.ρ_par) '' swarmFullThickTorus4D
  rw [Set.image_comp, Set.image_comp, hEq]

end SwarmRound2CapPunctureRoute

/-- **Multi-Puncture Cap-to-Fresh-Torus Tubing Theorem (`swarm_round2Prod_punctured_capBranch_of_routes`)**:
Given ANY candidate Stage-2 cap `C : SmoothCap4D b` on a Stage-1 thickening `S_lower` with `g ≥ 1`
disjoint routes `R : Fin g → SwarmRound2CapPunctureRoute Qv hLift C` whose puncture centers cover
every self-intersection of `C.disc.core`, invokes hot `exists_close3_glued_parTorus_family` on each
puncture, selects ONE uniform normal width `ρ'` and thinning radius `r₀`, attaches the fresh
parallel subcaps (or caller-supplied top caps matching `hbasisA`/`hbasisB`), and builds a literal
`.punctured` **`SwarmTwoRoundCapBranchData b S_lower`** with exact envelope containment and
star-union diameter control! -/
theorem swarm_round2Prod_punctured_capBranch_of_routes
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    (C : SmoothCap4D b) {g : ℕ} (hg : 1 ≤ g)
    (R : Fin g → SwarmRound2CapPunctureRoute Qv hLift C)
    (hu_gap_max : Pairwise fun j₁ j₂ => (R j₁).r_start_max + (R j₂).r_start_max < ‖(R j₁).u_s - (R j₂).u_s‖)
    (hCore_inj_off : Set.InjOn C.disc.core {u : ClosedD2 | ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s})
    (hEnv_pw : Pairwise fun j₁ j₂ : Fin g => Disjoint (R j₁).env (R j₂).env)
    (hEnv_K : ∀ j, Disjoint (R j).env (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hC_open_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) S_lower)
    (hEnv_lower : ∀ j, Disjoint (R j).env S_lower)
    -- Explicit top caps `(CA j sgn, CB j sgn)` matching `swarmParSubCap` for each puncture `j`
    -- and sign `sgn : Bool`.
    (CA : ∀ (j : Fin g) (sgn : Bool),
      SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
        (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
        (offset := 8 * (R j).α)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
    (CB : ∀ (j : Fin g) (sgn : Bool),
      SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
        (offset := -(8 * (R j).α))
        (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
    (hCA_fin : ∀ j sgn, (CA j sgn).disc.doublePoints.Finite)
    (hCB_fin : ∀ j sgn, (CB j sgn).disc.doublePoints.Finite)
    (hCA_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CA j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).env))
    (hCB_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CB j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).env))
    (hCA_sm : ∀ j sgn, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (Set.range (CA j sgn).disc.framing))
    (hCB_sm : ∀ j sgn, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (Set.range (CB j sgn).disc.framing))
    (hC_small : HasControlDiameter r (swarmTwoRoundBranchSubRadius η_branch) (Set.range C.disc.framing))
    (hEnv_small : ∀ j, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (R j).env) :
    ∃ (B : SwarmTwoRoundCapBranchData b S_lower) (sgn : Fin g → Bool),
      B.bodyEnv ⊆ Set.range C.disc.framing ∪ ⋃ j, (R j).env ∧
      B.openCapsEnv = (⋃ j, swarmTwoRoundOpenCap (CA j (sgn j))) ∪ (⋃ j, swarmTwoRoundOpenCap (CB j (sgn j))) ∧
      HasControlDiameter r η_branch (B.bodyEnv ∪ B.openCapsEnv) := by
  classical
  -- Step 1: Invoke `exists_close3_glued_parTorus_family` independently on each puncture `j : Fin g`.
  have hFam (j : Fin g) :=
    exists_close3_glued_parTorus_family Qv hLift (R j).l_t (R j).hα0 (R j).hα (R j).hρ0 (R j).hρ
      (R j).hUE_open (R j).hE_cd (R j).hE_bij (R j).hE_inj
      (R j).hL (R j).hRcap (R j).hεcap (R j).hrH0 (R j).hrH_lt (R j).hrs_max (R j).hρ_max_in
      (R j).hBox_sub (R j).hHs_cd (R j).hHs0 (R j).hHs_bij (R j).hAs_bij (R j).hHs_axis
      (R j).hHs_sub (R j).hHs_eq (R j).hHe_cd (R j).hHe0 (R j).hHe_bij (R j).hAe_bij
      (R j).hHe_axis (R j).hHe_sub (R j).hHe_eq (R j).hBox_disj_far
  choose sgn r_punc ρ_nmax y_min hrp0 hrp_max hrp_rH hρn0 hρn_in hρn_le1 hρn_rH hymin hGlue using hFam
  -- Step 2: Punctured base `K_base` has injective 2D core, so extract automatic 4D injectivity `(r_inj, ρ_inj)`.
  let K_base : Set ClosedD2 := {u : ClosedD2 | ∀ j : Fin g, r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖}
  have hKbase_cl : IsClosed K_base := by
    have hEq : K_base = ⋂ j : Fin g, {u : ClosedD2 | r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖} := by
      ext u; simp [K_base]
    rw [hEq]
    exact isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
  have hKbase_inj : Set.InjOn C.disc.core K_base :=
    hCore_inj_off.mono (by
      intro u hu j heq
      have hle := hu j
      rw [heq, sub_self, norm_zero] at hle
      linarith [hrp0 j])
  obtain ⟨r_inj, ρ_inj, hrinj0, hrinj1, hρinj0, hρinj1, hThinInj⟩ :=
    C.exists_thinNormal_injOn_punctured_v5 hKbase_cl hKbase_inj
  -- Step 3: Pick ONE uniform normal width `ρ'` and ONE uniform thinning radius `r₀ < 1`.
  have hFin_ne : (Finset.univ : Finset (Fin g)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let ρ' : ℝ := min ρ_inj (Finset.univ.inf' hFin_ne ρ_nmax)
  have hρ'0 : 0 < ρ' := lt_min hρinj0 ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρn0 j)
  have hρ'_le_inj : ρ' ≤ ρ_inj := min_le_left _ _
  have hρ'1 : ρ' ≤ 1 := hρ'_le_inj.trans hρinj1
  have hρ'_le_nmax : ∀ j : Fin g, ρ' ≤ ρ_nmax j := fun j =>
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  let m_rad : ℝ := Finset.univ.sup' hFin_ne fun j => ‖(R j).u_s‖ + (R j).r_H / 2
  have hm_lt1 : m_rad < 1 := (Finset.sup'_lt_iff hFin_ne).mpr fun j _ => (R j).hu_s_rH
  let r₀ : ℝ := max r_inj ((m_rad + 1) / 2)
  have hr0_pos : 0 < r₀ := lt_of_lt_of_le hrinj0 (le_max_left _ _)
  have hr0_lt1 : r₀ < 1 := max_lt hrinj1 (by linarith)
  have hr_inj_le : r_inj ≤ r₀ := le_max_left _ _
  have hu_rH_lt_r0 : ∀ j : Fin g, ‖(R j).u_s‖ + (R j).r_H / 2 < r₀ := fun j => by
    have hle : ‖(R j).u_s‖ + (R j).r_H / 2 ≤ m_rad :=
      Finset.le_sup' (f := fun j => ‖(R j).u_s‖ + (R j).r_H / 2) (Finset.mem_univ j)
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hu_65_lt_r0 : ∀ j : Fin g, ‖(R j).u_s‖ + (65 / 64 : ℝ) * r_punc j < r₀ := fun j => by
    linarith [hrp0 j, hrp_rH j, hu_rH_lt_r0 j, (R j).hrH0]
  have hu_in : ∀ j : Fin g, ‖(R j).u_s‖ + r_punc j < 1 := fun j => by
    have := hu_65_lt_r0 j; have := hrp0 j; linarith
  have hu_gap : Pairwise fun j₁ j₂ => r_punc j₁ + r_punc j₂ < ‖(R j₁).u_s - (R j₂).u_s‖ :=
    fun j₁ j₂ hne => by linarith [hu_gap_max hne, hrp_max j₁, hrp_max j₂]
  -- Step 4: Instantiate uniform thinned base cap `C'` and all `g` glued neck-tori `G j` at width `ρ'`!
  let C' : SmoothCap4D b := C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
  let G (j : Fin g) := Classical.choice (hGlue j ρ' hρ'0 (hρ'_le_nmax j))
  -- Step 5: Verify image containment of `G j` inside `(R j).env`!
  have hG_sub_env (j : Fin g) : (G j).torusMap '' modelPuncturedTorus4D ⊆ (R j).env := by
    refine (G j).himage_subset.trans (union_subset ?_ ?_)
    · exact (Set.image_mono (by exact fun _ hp => hp.1)).trans subset_union_left
    · refine ((Set.image_mono sdiff_subset).trans ?_).trans subset_union_right
      rw [(R j).parTorus_image_eq_false (sgn j)]
  have hC'_sub : Set.range C'.disc.framing ⊆ Set.range C.disc.framing :=
    C.thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1
  -- Step 6: Verify exact seam gluing, exact base-torus intersection, and seam openness!
  have hseam_glue' : ∀ (j : Fin g) (p : attachingRegion),
      C'.disc.extMap (handleToEuc4 (⟨(R j).u_s + r_punc j • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖
            ≤ ‖(R j).u_s‖ + ‖r_punc j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      (G j).torusMap (torusThickMap
        ((G j).seamParam ⟨p.1.1.1, p.2⟩).1.1.1 ((G j).seamParam ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    intro j p
    have hnorm_le : ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖ ≤ r₀ := by
      have h1 : ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖ ≤ ‖(R j).u_s‖ + r_punc j := by
        calc ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖
            ≤ ‖(R j).u_s‖ + ‖r_punc j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
      linarith [hu_65_lt_r0 j, hrp0 j]
    change C'.disc.extMap (euc2ProdToEuc4 ((R j).u_s + r_punc j • (p.1.1 : Euc 2), p.1.2.1)) = _
    rw [r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hnorm_le]
    exact (G j).hseam_glue p
  have hbase_inter : ∀ j : Fin g,
      (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, r_punc l ≤ ‖(p.1 : Euc 2) - (R l).u_s‖})) ∩
        ((G j).torusMap '' modelPuncturedTorus4D) =
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (R j).u_s‖ = r_punc j}) := by
    intro j
    ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp_all, rfl⟩, rfl⟩, ⟨z, hz_dom, hz_eq⟩⟩
      rcases (G j).himage_cases z hz_dom with ⟨hz_cd, hq_lo, hq_hi, pE, hpE_box, _, hz_E⟩ | ⟨w, hw_diff, _, hz_par⟩
      · rcases eq_or_lt_of_le hq_lo with hq_eq | hq_gt
        · obtain ⟨u, v, hu1, hv1, hz_st⟩ := (G j).hbdry_eq_start z hz_dom hz_cd hq_eq.symm
          have hu_le_r0 : ‖(R j).u_s + r_punc j • u‖ ≤ r₀ := by
            have h1 : ‖(R j).u_s + r_punc j • u‖ ≤ ‖(R j).u_s‖ + r_punc j := by
              calc ‖(R j).u_s + r_punc j • u‖ ≤ ‖(R j).u_s‖ + ‖r_punc j • u‖ := norm_add_le _ _
                _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le, hu1, mul_one]
            linarith [hu_65_lt_r0 j, hrp0 j]
          let qH : StandardHandle :=
            (⟨(R j).u_s + r_punc j • u, mem_closedBall_zero_iff.mpr (hu_le_r0.trans hr0_lt1.le)⟩,
             ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)
          refine ⟨handleToEuc4 qH, ⟨qH, ?_, rfl⟩, ?_⟩
          · change ‖(R j).u_s + r_punc j • u - (R j).u_s‖ = r_punc j
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hrp0 j).le, hu1, mul_one]
          · change C'.disc.extMap (euc2ProdToEuc4 ((R j).u_s + r_punc j • u, v)) = _
            rw [r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hu_le_r0, ← hz_st, hz_eq]
        · exfalso
          by_cases hnear : ‖(p.1 : Euc 2) - (R j).u_s‖ ≤ (R j).r_H / 2
          · have hp_le_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
              have htri := norm_add_le (R j).u_s ((p.1 : Euc 2) - (R j).u_s)
              rw [add_sub_cancel] at htri
              linarith [hu_rH_lt_r0 j]
            have hp_ext : C'.disc.extMap (handleToEuc4 p) =
                C.disc.extMap (euc2ProdToEuc4 ((R j).u_s + ((p.1 : Euc 2) - (R j).u_s), ρ' • (p.2 : Euc 2))) := by
              rw [add_sub_cancel]
              exact r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp_le_r0
            have hws : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ' := by
              rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
              exact mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)
            exact (G j).hneck_disj_start_near z hz_dom hz_cd hq_gt hq_hi
              ((p.1 : Euc 2) - (R j).u_s) (ρ' • (p.2 : Euc 2)) (hp_all j) hnear hws (hz_eq.trans hp_ext)
          · push Not at hnear
            have hp_in_C : C'.disc.extMap (handleToEuc4 p) ∈
                C.disc.framing '' {q : StandardHandle | (R j).r_H / 2 < ‖(q.1 : Euc 2) - (R j).u_s‖} := by
              rw [C'.disc.extMap_eq p]
              let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
              have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
              have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
              exact ⟨(p.1, ⟨s • (p.2 : Euc 2), by
                rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
                nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩), hnear, rfl⟩
            exact Set.disjoint_left.mp (R j).hBox_disj_cap_far hp_in_C ⟨pE, hpE_box, hz_E.symm.trans hz_eq⟩
      · exfalso
        have hp_in_C : C'.disc.extMap (handleToEuc4 p) ∈ Set.range C.disc.framing := by
          rw [C'.disc.extMap_eq p]; exact hC'_sub ⟨p, rfl⟩
        have hz_in_T : (G j).torusMap z ∈
            (swarmLiftParTorus Qv hLift (R j).l_t false
              (show |(R j).α| ≤ 1 / 16 by rw [abs_of_pos (R j).hα0]; linarith [(R j).hα]) (R j).hρ0
              (by linarith [(R j).hα, (R j).hρ])).torusMap '' swarmFullThickTorus4D := by
          rw [← (R j).parTorus_image_eq_false (sgn j), hz_par]
          exact ⟨w, hw_diff.1, rfl⟩
        exact Set.disjoint_left.mp (R j).hTorus_disj_cap hp_in_C (hz_eq ▸ hz_in_T)
    · rintro ⟨_, ⟨p, hp_eq, rfl⟩, rfl⟩
      have hp_eq' : ‖(p.1 : Euc 2) - (R j).u_s‖ = r_punc j := hp_eq
      refine ⟨?_, ?_⟩
      · refine ⟨handleToEuc4 p, ⟨p, fun l => ?_, rfl⟩, rfl⟩
        by_cases hlj : l = j
        · subst hlj; exact hp_eq'.ge
        · have hgap := hu_gap hlj
          have htri := norm_sub_le ((p.1 : Euc 2) - (R l).u_s) ((p.1 : Euc 2) - (R j).u_s)
          rw [show ((p.1 : Euc 2) - (R l).u_s) - ((p.1 : Euc 2) - (R j).u_s) = (R j).u_s - (R l).u_s by abel,
            norm_sub_rev (R j).u_s (R l).u_s] at htri
          linarith [hp_eq']
      · let u' : Euc 2 := (r_punc j)⁻¹ • ((p.1 : Euc 2) - (R j).u_s)
        have hu'_norm : ‖u'‖ = 1 := by
          dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrp0 j).le), hp_eq',
            inv_mul_cancel₀ (hrp0 j).ne']
        obtain ⟨z, hz_dom, -, hz_eq⟩ := (G j).hseam_collar_eq u' (p.2 : Euc 2)
          (by rw [hu'_norm]; norm_num) hu'_norm.le (mem_closedBall_zero_iff.mp p.2.2)
        have hp_le_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
          have htri := norm_add_le (R j).u_s ((p.1 : Euc 2) - (R j).u_s)
          rw [add_sub_cancel] at htri
          linarith [hp_eq', hu_65_lt_r0 j, hrp0 j]
        refine ⟨z, hz_dom, ?_⟩
        rw [hz_eq]
        have hu_rec : (R j).u_s + r_punc j • u' = (p.1 : Euc 2) := by
          dsimp only [u']; rw [smul_smul, mul_inv_cancel₀ (hrp0 j).ne', one_smul, add_sub_cancel]
        rw [hu_rec]
        exact (r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp_le_r0).symm
  -- Step 7: Assemble the literal `.punctured` `SwarmTwoRoundCapBranchData`!
  have hC'_open_sub : C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
    have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
    exact ⟨(p.1, ⟨s • (p.2 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩), hp, rfl⟩
  have hBodySub :
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, r_punc l ≤ ‖(p.1 : Euc 2) - (R l).u_s‖}) ∪
        (⋃ l : Fin g, (G l).torusMap '' modelPuncturedTorus4D) ⊆
      Set.range C.disc.framing ∪ ⋃ l, (R l).env := by
    refine union_subset ?_ ?_
    · rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
      rw [C'.disc.extMap_eq p]; exact Or.inl (hC'_sub ⟨p, rfl⟩)
    · exact (iUnion_mono hG_sub_env).trans subset_union_right
  let bA (j : Fin g) :=
    (preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc (sgn j)
      (offset := 8 * (R j).α)
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
      (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])
  let bB (j : Fin g) :=
    (preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc (sgn j)
      (offset := -(8 * (R j).α))
      (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
      (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])
  let B : SwarmTwoRoundCapBranchData b S_lower :=
    .punctured C' g hg (fun j => (R j).u_s) r_punc hrp0 hu_in hu_gap
      (hThinInj hρ'0 hρ'1 hr0_pos hr0_lt1 hr_inj_le hρ'_le_inj)
      (fun j => (G j).torusMap) (fun j => (G j).torusOpenDom)
      (fun j => (G j).htor_open) (fun j => (G j).htor_cd) (fun j => (G j).htor_bij)
      (fun j => (G j).htor_dom) (fun j => (G j).htor_inj)
      (fun j₁ j₂ hne => (hEnv_pw hne).mono (hG_sub_env j₁) (hG_sub_env j₂))
      (fun j => (hEnv_K j).mono_left (hG_sub_env j))
      (fun j => (G j).seamParam) hseam_glue' hbase_inter
      (fun j p hp hpv => r2p_seam_open_of_close3 C hρ'0 hρ'1 hr0_pos hr0_lt1
        (fun l => (R l).u_s) r_punc hrp0 hu_65_lt_r0 hu_gap j (G j).hseam_collar_eq p hp hpv)
      bA bB
      (fun j p => ((Qv.capSmooth (R j).l_t (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubCap
        (sgn j) (offset := 8 * (R j).α)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])).disc.agrees_boundary p |>.symm.trans ((G j).hbasisA p).symm)
      (fun j p => ((Qv.capSmooth (R j).l_t (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubCap
        (sgn j) (offset := -(8 * (R j).α))
        (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])).disc.agrees_boundary p |>.symm.trans ((G j).hbasisB p).symm)
      (fun j => CA j (sgn j)) (fun j => CB j (sgn j))
      (fun j => (hCA_disj_env j (sgn j)).mono_right hBodySub)
      (fun j => (hCB_disj_env j (sgn j)).mono_right hBodySub)
      (fun j => hCA_fin j (sgn j)) (fun j => hCB_fin j (sgn j))
      (hC_open_lower.mono_left hC'_open_sub)
      (fun j => (hEnv_lower j).mono_left (hG_sub_env j))
  refine ⟨B, sgn, ?_, rfl, ?_⟩
  · refine union_subset ?_ (iUnion_mono hG_sub_env |>.trans subset_union_right)
    exact ((Set.image_subset_range _ _).trans hC'_sub).trans subset_union_left
  · exact B.small_of_pieces
      ⟨hC_small.mono ((Set.image_subset_range _ _).trans hC'_sub),
       fun j => (hEnv_small j).mono (hG_sub_env j),
       fun j => hCA_sm j (sgn j), fun j => hCB_sm j (sgn j)⟩

/-- Per-branch routed Stage-2 cap choice for a single attaching boundary `b` on `S_lower`:
either `.embedded` OR `.routedPunctured` (`g ≥ 1` guide-box routes into fresh parallel Clifford tori). -/
inductive SwarmRound2CapRouteChoice
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (S_lower : Set M)
    (η_branch : ControlRadius) where
  | embedded
      (C : SmoothCap4D b)
      (hInj : Function.Injective C.disc.framing)
      (hOpen_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) S_lower)
      (hSmall : HasControlDiameter r η_branch (Set.range C.disc.framing))
  | routedPunctured
      (C : SmoothCap4D b) (g : ℕ) (hg : 1 ≤ g)
      (R : Fin g → SwarmRound2CapPunctureRoute Qv hLift C)
      (hu_gap_max : Pairwise fun j₁ j₂ => (R j₁).r_start_max + (R j₂).r_start_max < ‖(R j₁).u_s - (R j₂).u_s‖)
      (hCore_inj_off : Set.InjOn C.disc.core {u : ClosedD2 | ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s})
      (hEnv_pw : Pairwise fun j₁ j₂ : Fin g => Disjoint (R j₁).env (R j₂).env)
      (hEnv_K : ∀ j, Disjoint (R j).env (stage3WhitneyObstacle P Qv.Q.S.F'))
      (hC_open_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) S_lower)
      (hEnv_lower : ∀ j, Disjoint (R j).env S_lower)
      (CA : ∀ (j : Fin g) (sgn : Bool),
        SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
          (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
          (offset := 8 * (R j).α)
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
          (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
      (CB : ∀ (j : Fin g) (sgn : Bool),
        SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
          (offset := -(8 * (R j).α))
          (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
          (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
      (hCA_fin : ∀ j sgn, (CA j sgn).disc.doublePoints.Finite)
      (hCB_fin : ∀ j sgn, (CB j sgn).disc.doublePoints.Finite)
      (hCA_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CA j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).env))
      (hCB_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CB j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).env))
      (hCA_sm : ∀ j sgn, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (Set.range (CA j sgn).disc.framing))
      (hCB_sm : ∀ j sgn, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (Set.range (CB j sgn).disc.framing))
      (hC_small : HasControlDiameter r (swarmTwoRoundBranchSubRadius η_branch) (Set.range C.disc.framing))
      (hEnv_small : ∀ j, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (R j).env)

namespace SwarmRound2CapRouteChoice

/-- Explicit coarse body envelope of a routed Stage-2 cap choice. -/
def bodyEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    {η_branch : ControlRadius}
    (ch : SwarmRound2CapRouteChoice Qv hLift S_lower (b := b) η_branch) : Set M :=
  match ch with
  | .embedded C .. => Set.range C.disc.framing
  | .routedPunctured C _ _ R .. => Set.range C.disc.framing ∪ ⋃ j, (R j).env

/-- Explicit coarse open-caps envelope of a routed Stage-2 cap choice (covering both signs). -/
def openCapsEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    {η_branch : ControlRadius}
    (ch : SwarmRound2CapRouteChoice Qv hLift S_lower (b := b) η_branch) : Set M :=
  match ch with
  | .embedded C .. => C.disc.framing '' handleInterior
  | .routedPunctured _ _ _ _ _ _ _ _ _ _ CA CB .. =>
      (⋃ j, ⋃ sgn : Bool, swarmTwoRoundOpenCap (CA j sgn)) ∪
      (⋃ j, ⋃ sgn : Bool, swarmTwoRoundOpenCap (CB j sgn))

/-- Realize a single `SwarmRound2CapRouteChoice` as a literal `SwarmTwoRoundCapBranchData`
preserving exact body/open-cap envelope containment and `η_branch` diameter control! -/
theorem realize
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    {η_branch : ControlRadius}
    (ch : SwarmRound2CapRouteChoice Qv hLift S_lower (b := b) η_branch) :
    ∃ B : SwarmTwoRoundCapBranchData b S_lower,
      B.bodyEnv ⊆ ch.bodyEnv ∧
      B.openCapsEnv ⊆ ch.openCapsEnv ∧
      HasControlDiameter r η_branch (B.bodyEnv ∪ B.openCapsEnv) := by
  cases ch with
  | embedded C hInj hOpen hSm =>
    exact ⟨.embedded C hInj hOpen, Subset.rfl, Subset.rfl,
      hSm.mono (union_subset Subset.rfl (Set.image_subset_range _ _))⟩
  | routedPunctured C g hg R hu_gap hCore hEnv_pw hEnv_K hC_low hEnv_low
      CA CB hCA_fin hCB_fin hCA_disj hCB_disj hCA_sm hCB_sm hC_sm hEnv_sm =>
    obtain ⟨B, sgn, hB_sub, hO_eq, hSm⟩ :=
      swarm_round2Prod_punctured_capBranch_of_routes Qv hLift C hg R hu_gap hCore hEnv_pw hEnv_K
        hC_low hEnv_low CA CB hCA_fin hCB_fin hCA_disj hCB_disj hCA_sm hCB_sm hC_sm hEnv_sm
    refine ⟨B, hB_sub, ?_, hSm⟩
    rw [hO_eq]
    exact union_subset_union
      (iUnion_mono fun j => subset_iUnion (fun s : Bool => swarmTwoRoundOpenCap (CA j s)) (sgn j))
      (iUnion_mono fun j => subset_iUnion (fun s : Bool => swarmTwoRoundOpenCap (CB j s)) (sgn j))

end SwarmRound2CapRouteChoice

/-- **Global Routed Stage-2 Branch Specification (`SwarmRound2RoutedStage2Spec`)**:
Supplies a `SwarmRound2CapRouteChoice` (`.embedded` or `g ≥ 1` `.routedPunctured` via
`Close3_01_NeckGlue`) for every `.parallelTorus` A/B basis boundary of `S1`, with coarse
envelope disjointness! -/
structure SwarmRound2RoutedStage2Spec
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (η_branch : ControlRadius) where
  hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g
  choiceA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmRound2CapRouteChoice Qv hLift (b := (S1.T k).stage.toThickened.basisA j)
        (S1.T k).stage.toThickened.thickening η_branch
  choiceB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmRound2CapRouteChoice Qv hLift (b := (S1.T k).stage.toThickened.basisB j)
        (S1.T k).stage.toThickened.thickening η_branch
  parBodies_pw :
    Pairwise fun (x y : Σ k : Qv.Q.S.κ,
        {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
          S1.isParTorus k ((Sum.elim id id i).cast (hG_eq k))}) =>
      Disjoint
        (match x.2.1, x.2.2 with
          | .inl j, h => (choiceA x.1 j h).bodyEnv
          | .inr j, h => (choiceB x.1 j h).bodyEnv)
        (match y.2.1, y.2.2 with
          | .inl j, h => (choiceA y.1 j h).bodyEnv
          | .inr j, h => (choiceB y.1 j h).bodyEnv)
  parBody_disj_foreign_stage1 : ∀ k l, k ≠ l →
    ∀ (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint (choiceA k j h).bodyEnv (S1.T l).stage.toThickened.thickening ∧
      Disjoint (choiceB k j h).bodyEnv (S1.T l).stage.toThickened.thickening
  par_disj_localFill : ∀ (k₁ : Qv.Q.S.κ) (j₁ : Fin (S1.T k₁).stage.toThickened.genus)
    (h₁ : S1.isParTorus k₁ (j₁.cast (hG_eq k₁))) (k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.C k₂).g),
    match S1.kind k₂ j₂ with
    | .localFill .. =>
        let LB := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})
        Disjoint ((choiceA k₁ j₁ h₁).bodyEnv ∪ (choiceA k₁ j₁ h₁).openCapsEnv) LB ∧
        Disjoint ((choiceB k₁ j₁ h₁).bodyEnv ∪ (choiceB k₁ j₁ h₁).openCapsEnv) LB
    | .parallelTorus .. => True
  parOpenCaps_disj_stage1 : ∀ k l (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint (choiceA k j h).openCapsEnv (S1.T l).stage.toThickened.thickening ∧
    Disjoint (choiceB k j h).openCapsEnv (S1.T l).stage.toThickened.thickening
  parOpenCaps_disj_parBodies : ∀ (k₁ k₂ : Qv.Q.S.κ)
    (j₁ : Fin (S1.T k₁).stage.toThickened.genus) (h₁ : S1.isParTorus k₁ (j₁.cast (hG_eq k₁)))
    (j₂ : Fin (S1.T k₂).stage.toThickened.genus) (h₂ : S1.isParTorus k₂ (j₂.cast (hG_eq k₂))),
    Disjoint (choiceA k₁ j₁ h₁).openCapsEnv (choiceA k₂ j₂ h₂).bodyEnv ∧
    Disjoint (choiceA k₁ j₁ h₁).openCapsEnv (choiceB k₂ j₂ h₂).bodyEnv ∧
    Disjoint (choiceB k₁ j₁ h₁).openCapsEnv (choiceA k₂ j₂ h₂).bodyEnv ∧
    Disjoint (choiceB k₁ j₁ h₁).openCapsEnv (choiceB k₂ j₂ h₂).bodyEnv
  parOwnCollar : ∀ k (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((choiceA k j h).bodyEnv ∪ (choiceA k j h).openCapsEnv)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
    Disjoint ((choiceB k j h).bodyEnv ∪ (choiceB k j h).openCapsEnv)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf)
  parForeignCollar : ∀ k l, k ≠ l →
    ∀ (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint ((choiceA k j h).bodyEnv ∪ (choiceA k j h).openCapsEnv)
        (Set.range (Qv.Q.S.outerCollar l).collarMap) ∧
      Disjoint ((choiceB k j h).bodyEnv ∪ (choiceB k j h).openCapsEnv)
        (Set.range (Qv.Q.S.outerCollar l).collarMap)

/-- **Global Multi-Punctured `SwarmTwoRoundBranchResolution` Producer
(`swarm_round2Prod_branchResolution_of_routedCaps`)**:
Realizes ANY `SwarmRound2RoutedStage2Spec S1 η_branch` into a literal
`R : SwarmTwoRoundBranchResolution S1 η_branch` preserving exact coarse body/open-cap envelope
inclusions! -/
theorem swarm_round2Prod_branchResolution_of_routedCaps
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (sp : SwarmRound2RoutedStage2Spec S1 η_branch) :
    ∃ R : SwarmTwoRoundBranchResolution S1 η_branch,
      (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
        R.totalBodyEnv k (.inl j) ⊆ (sp.choiceA k j h).bodyEnv ∧
        R.totalOpenCapsEnv k (.inl j) ⊆ (sp.choiceA k j h).openCapsEnv) ∧
      (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
        R.totalBodyEnv k (.inr j) ⊆ (sp.choiceB k j h).bodyEnv ∧
        R.totalOpenCapsEnv k (.inr j) ⊆ (sp.choiceB k j h).openCapsEnv) := by
  classical
  have hRealA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sp.hG_eq k))) := (sp.choiceA k j h).realize
  have hRealB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sp.hG_eq k))) := (sp.choiceB k j h).realize
  choose bA hbA_sub hoA_sub hsmA using hRealA
  choose bB hbB_sub hoB_sub hsmB using hRealB
  have hPar_loc : ∀ (k₁ : Qv.Q.S.κ) (j₁ : Fin (S1.T k₁).stage.toThickened.genus)
      (h₁ : S1.isParTorus k₁ (j₁.cast (sp.hG_eq k₁))) (k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.C k₂).g),
      match S1.kind k₂ j₂ with
      | .localFill .. =>
          let LB := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})
          Disjoint ((bA k₁ j₁ h₁).bodyEnv ∪ (bA k₁ j₁ h₁).openCapsEnv) LB ∧
          Disjoint ((bB k₁ j₁ h₁).bodyEnv ∪ (bB k₁ j₁ h₁).openCapsEnv) LB
      | .parallelTorus .. => True := by
    intro k₁ j₁ h₁ k₂ j₂
    have hloc := sp.par_disj_localFill k₁ j₁ h₁ k₂ j₂
    cases hk : S1.kind k₂ j₂ with
    | localFill _ _ _ _ _ _ _ _ =>
      simp only [hk] at hloc ⊢
      exact ⟨hloc.1.mono_left (union_subset_union (hbA_sub k₁ j₁ h₁) (hoA_sub k₁ j₁ h₁)),
             hloc.2.mono_left (union_subset_union (hbB_sub k₁ j₁ h₁) (hoB_sub k₁ j₁ h₁))⟩
    | parallelTorus _ _ _ _ _ _ _ _ _ => trivial
  let R : SwarmTwoRoundBranchResolution S1 η_branch := {
    hG_eq := sp.hG_eq
    branchA := bA
    branchB := bB
    parBodies_pw := fun x y hxy => by
      have hpw := sp.parBodies_pw hxy
      rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩ <;> rcases y with ⟨ky, ⟨jy | jy, hy⟩⟩ <;> dsimp only at hpw ⊢
      · exact hpw.mono (hbA_sub kx jx hx) (hbA_sub ky jy hy)
      · exact hpw.mono (hbA_sub kx jx hx) (hbB_sub ky jy hy)
      · exact hpw.mono (hbB_sub kx jx hx) (hbA_sub ky jy hy)
      · exact hpw.mono (hbB_sub kx jx hx) (hbB_sub ky jy hy)
    parBody_disj_foreign_stage1 := fun k l hkl j h =>
      ⟨(sp.parBody_disj_foreign_stage1 k l hkl j h).1.mono_left (hbA_sub k j h),
       (sp.parBody_disj_foreign_stage1 k l hkl j h).2.mono_left (hbB_sub k j h)⟩
    par_disj_localFill := hPar_loc
    parOpenCaps_disj_stage1 := fun k l j h =>
      ⟨(sp.parOpenCaps_disj_stage1 k l j h).1.mono_left (hoA_sub k j h),
       (sp.parOpenCaps_disj_stage1 k l j h).2.mono_left (hoB_sub k j h)⟩
    parOpenCaps_disj_parBodies := fun k₁ k₂ j₁ h₁ j₂ h₂ =>
      let h := sp.parOpenCaps_disj_parBodies k₁ k₂ j₁ h₁ j₂ h₂
      ⟨h.1.mono (hoA_sub k₁ j₁ h₁) (hbA_sub k₂ j₂ h₂),
       h.2.1.mono (hoA_sub k₁ j₁ h₁) (hbB_sub k₂ j₂ h₂),
       h.2.2.1.mono (hoB_sub k₁ j₁ h₁) (hbA_sub k₂ j₂ h₂),
       h.2.2.2.mono (hoB_sub k₁ j₁ h₁) (hbB_sub k₂ j₂ h₂)⟩
    parOwnCollar := fun k j h =>
      ⟨(sp.parOwnCollar k j h).1.mono_left (union_subset_union (hbA_sub k j h) (hoA_sub k j h)),
       (sp.parOwnCollar k j h).2.mono_left (union_subset_union (hbB_sub k j h) (hoB_sub k j h))⟩
    parForeignCollar := fun k l hkl j h =>
      ⟨(sp.parForeignCollar k l hkl j h).1.mono_left (union_subset_union (hbA_sub k j h) (hoA_sub k j h)),
       (sp.parForeignCollar k l hkl j h).2.mono_left (union_subset_union (hbB_sub k j h) (hoB_sub k j h))⟩
    parSmall := fun k j h => ⟨hsmA k j h, hsmB k j h⟩ }
  refine ⟨R, fun k j h => ?_, fun k j h => ?_⟩
  · unfold SwarmTwoRoundBranchResolution.totalBodyEnv SwarmTwoRoundBranchResolution.totalOpenCapsEnv
    dsimp only [R]; simp only [h, ↓reduceDIte]
    exact ⟨hbA_sub k j h, hoA_sub k j h⟩
  · unfold SwarmTwoRoundBranchResolution.totalBodyEnv SwarmTwoRoundBranchResolution.totalOpenCapsEnv
    dsimp only [R]; simp only [h, ↓reduceDIte]
    exact ⟨hbB_sub k j h, hoB_sub k j h⟩

end MultiPunctureCapTubing



end SwarmV5

end Poincare4DModern.Core


