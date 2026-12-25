import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_01A_ShiftAndContract4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03A_Stage6ShiftLift4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — UniDual Part 1: `r₆.support ∪ K_caps`-Clear Stage-6 Lifts
(`OAI_SwarmP1BDirect_Step3_UniDual_01_Stage6Lift4D`)

Builds the `r₆.support ∪ K_caps`-disjoint Stage-6 polar lifts feeding directly into
`fplus_lift_oaiTower_step_coreAvoid` (`FPlus_01B`) and `UniDual_02_DualFactory4D`:
1. **`UniDualStage6AvoidSpec` & `UniDualStage6AvoidSpec.toFPlus`**:
   Strengthens `FPlusPolarLiftCoreSpec 0 (Tower.attach r₆ h₆) W U_box Φ` with:
   - globally injective framing `Function.Injective G.disc.framing` (embedded cap!),
   - `Disjoint (Set.range G.disc.framing) K_caps` (even BEFORE taking `subGrope`!),
   - `Disjoint (G.subGrope α ρ).1.carrier (Φ '' r₆.support ∪ K_caps)` AND
     `Disjoint (G.subGropeRot α ρ).1.carrier (Φ '' r₆.support ∪ K_caps)` for all
     `0 < |α| ≤ gropeShiftBound 0`, `0 < ρ ≤ |Real.sin α| / 4`.
2. **`p1bStep3_uniDual_embeddedDisk_to_smoothCap_M` & `p1bStep3_uniDual_stage6_of_shiftedDisk`**:
   Glues ANY `+i*s`-shifted embedded disk `d_in` spanning `g_s_r0 (z, w) = g (r₀ • z, w + i * s)`
   (`7/8 < r₀ < 1`) onto `r₆.surface.attachingBoundary.chart` via `uniDual_diagShift`, producing an
   embedded disk `d_cap` (`DiffeoOn`, `SameBoundaryGerm`) and certifying `UniDualStage6AvoidSpec`!
3. **Both Concrete Stage-6 Lift Theorems**:
   - **`p1bStep3_uniDual_stage6_modeI_embedded_coreAvoid`**: under the sharp hypothesis
     `hFirstUntwisted : ∀ p : r₆.surface.sites.sites, r₆.surface.outletRotation (p, .first) = 1`
     (necessary by `p1bStep3_uniDual_twisted_stage6_matrix_obstruction`), shifts BOTH `r₆.surface`
     and embedded `.first` caps `r₆.cap p` into `w.im > 0`, contracts via
     `p1bStep3_asymContract_embedded_4d` inside `U_box \ (r₆.support ∪ Φ⁻¹(K_caps))`, and emits
     `UniDualStage6AvoidSpec` (and `FPlusPolarLiftCoreSpec 0`)!
   - **`p1bStep3_uniDual_stage6_modeII_embedded_coreAvoid`**: 100% UNCONDITIONAL for arbitrary
     twisted `r₆ : TowerStage .partiallyCapped` (ANY `.first`-cap twist `k ∈ ℤ`!) given embedded
     `.second`-outlet auxiliary disks `D_aux`, shifts `r₆.surface` + `D_aux` into `w.im > 0`,
     contracts via `p1bStep3_asymContractB_embedded_4d` inside `U_box \ (r₆.support ∪ Φ⁻¹(K_caps))`,
     and emits `UniDualStage6AvoidSpec` (and `FPlusPolarLiftCoreSpec 0`)!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Strengthened Stage-6 Avoidance Spec (`UniDualStage6AvoidSpec`) -/

section Stage6AvoidSpec

/-- Strengthened Stage-6 polar lift specification: globally framing-injective Stage-6 cap `G`,
100% disjoint from `K_caps` (even unshifted), whose `(G.subGrope α ρ).1.carrier` AND
`(G.subGropeRot α ρ).1.carrier` are **100% disjoint** from `Φ '' r₆.support ∪ K_caps` for every
nonzero shift `0 < |α| ≤ gropeShiftBound 0`, `0 < ρ ≤ |Real.sin α| / 4`! -/
def UniDualStage6AvoidSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (W U_box : Set complexTwoSpace) (Φ : complexTwoSpace → M) (K_caps : Set M) : Prop :=
  ∃ η_max : ℝ, 0 < η_max ∧ η_max ≤ 1 / 2 ∧
    ∀ {η : ℝ}, 0 < η → η < η_max →
      ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace),
        0 < ρ_max ∧
        IsCompact K_body ∧ K_body ⊆ U_box ∧
        Disjoint (Φ '' K_body) K_caps ∧
        ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
          ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
            (_hTW_cd : ContDiff ℝ ∞ TW)
            (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
            (_hTW_inj : Function.Injective TW)
            (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
            (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
            (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
            {sgn : ℝ} (_hsgn : |sgn| = 1),
            (∀ p : attachingRegion,
              b.map p = Φ ((Tower.attach r₆ h₆).attachingBoundary.chart
                (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
            ∃ G : SmoothModelGrope4D b 0,
              Function.Injective G.disc.framing ∧
              SmoothModelGrope4D.bodyCarrier G ⊆ Φ '' W ∧
              Disjoint (Set.range G.disc.framing) K_caps ∧
              (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ ((Tower.attach r₆ h₆).attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.capsCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ ((Tower.attach r₆ h₆).attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.openCapsCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
                  y = Φ ((Tower.attach r₆ h₆).attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ {α ρ : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ gropeShiftBound 0)
                (hρs0 : 0 < ρ) (hρs : ρ ≤ |Real.sin α| / 4),
                have hρ32 : ρ ≤ 1 / 32 :=
                  fplus_rho_le_32 ((hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)) hρs
                Disjoint (G.subGrope hα hρs0 hρ32).1.carrier (Φ '' r₆.support ∪ K_caps) ∧
                Disjoint (G.subGropeRot hα hρs0 hρ32).1.carrier (Φ '' r₆.support ∪ K_caps))

/-- Direct forgetful bridge into `FPlusPolarLiftCoreSpec 0`, feeding `fplus_lift_oaiTower_step_coreAvoid`! -/
lemma UniDualStage6AvoidSpec.toFPlus
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {r₆ : TowerStage .partiallyCapped} {h₆ : r₆.Outlet → Tower}
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M} {K_caps : Set M}
    (hSpec : UniDualStage6AvoidSpec (K := K) r₆ h₆ W U_box Φ K_caps) :
    FPlusPolarLiftCoreSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ := by
  obtain ⟨η_max, hη0, hη1, hBody⟩ := hSpec
  refine ⟨η_max, hη0, hη1, fun {η} hη_pos hη_lt => ?_⟩
  obtain ⟨ρ_max, K_body, hρ0, hK_cpt, hK_sub, _, hRun⟩ := hBody hη_pos hη_lt
  refine ⟨ρ_max, K_body, hρ0, hK_cpt, hK_sub,
    fun ρ_base hρb0 hρb_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  obtain ⟨G, _, hW, _, hB, hC, hO, hAv⟩ :=
    hRun ρ_base hρb0 hρb_lt hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  refine ⟨G, hW, hB, hC, hO, fun hα0 hα hρs0 hρs => ?_⟩
  have hsub : Φ '' fplusTowerBody (Tower.attach r₆ h₆) ⊆ Φ '' r₆.support ∪ K_caps :=
    (image_mono (r₆.surface.attachingBoundary_subset_image.trans subset_union_left)).trans subset_union_left
  exact ⟨(hAv hα0 hα hρs0 hρs).1.mono_right hsub, (hAv hα0 hα hρs0 hρs).2.mono_right hsub⟩

end Stage6AvoidSpec

/-! ## Section 2 — Embedded Disk Lift in `M` & Diagonal-Shift Collar Glue -/

section EmbeddedLiftAndCollarGlue

set_option maxHeartbeats 1200000 in
/-- Lift ANY embedded framed disk `d : ambientSelfMap` (`DiffeoOn d (zeroSlice closedUnitDisk)`,
`SameBoundaryGerm d g.chart`, `d '' zeroSlice (ball 0 1) ⊆ U_box`) into a globally framing-injective
`SmoothCap4D b` in `M` with **EXACT formula** `C.disc.framing p = Φ (d (polarCollarMap ...))`
for EVERY `p : StandardHandle`! -/
theorem p1bStep3_uniDual_embeddedDisk_to_smoothCap_M
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (g : FramedCircle) (d : ambientSelfMap)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hg_W : g.support ⊆ W)
    (_hUbox_disj_bdy : Disjoint U_box g.support)
    (hd_dif : DiffeoOn d (zeroSlice closedUnitDisk))
    (hd_germ : SameBoundaryGerm d g.chart)
    (hd_open : d '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_box)
    {K_caps : Set M} (hK_cl : IsClosed K_caps)
    (hd_disj_K : Disjoint (Φ '' (d '' zeroSlice closedUnitDisk)) K_caps)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ (K_in : Set complexTwoSpace) (ρ_max : ℝ),
      IsCompact K_in ∧ K_in ⊆ U_box ∧ Disjoint (Φ '' K_in) K_caps ∧ 0 < ρ_max ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
          ∃ C : SmoothCap4D b,
            Function.Injective C.disc.framing ∧
            Set.range C.disc.framing ⊆ Φ '' W ∧
            Disjoint (Set.range C.disc.framing) K_caps ∧
            (∀ p : StandardHandle,
              C.disc.framing p = Φ (d (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
            (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 →
              C.disc.framing p ∈ Φ '' K_in ∨
              (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                C.disc.framing p = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))))) := by
  classical
  have hKd_cpt : IsCompact (zeroSlice closedUnitDisk) :=
    isCompact_closedUnitDisk.prod isCompact_singleton
  obtain ⟨O_d0, hOd0_open, hKd_Od0, hOd0_emb⟩ := hd_dif.embeddingOn.extends_to_open hKd_cpt
  let O_d : Set complexTwoSpace := {x ∈ O_d0 | LocalDiffeoAt d x}
  have hOd_open : IsOpen O_d := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    filter_upwards [hOd0_open.mem_nhds hx.1, hx.2.near] with y hy hld; exact ⟨hy, hld⟩
  have hKd_Od : zeroSlice closedUnitDisk ⊆ O_d := fun x hx => ⟨hKd_Od0 hx, hd_dif.localDiffeoAt x hx⟩
  have hOd_inj : InjOn d O_d := hOd0_emb.injOn.mono fun _ h => h.1
  have hd_cont_Od : ContinuousOn d O_d := fun x hx => hx.2.smoothAt.continuousAt.continuousWithinAt
  have hKd_W : zeroSlice closedUnitDisk ⊆ O_d ∩ d ⁻¹' (W ∩ Φ ⁻¹' K_capsᶜ) := by
    intro x hx
    have hdW : d x ∈ W := by
      rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hx.1) with hlt | heq
      · exact hUbox_W (hd_open ⟨x, ⟨mem_ball_zero_iff.mpr hlt, hx.2⟩, rfl⟩)
      · have hac : x ∈ attachingCircle := attachingCircle_iff.mpr ⟨heq, hx.2⟩
        have hEq : d x = g.chart x :=
          mem_of_mem_nhds (s := {y | d y = g.chart y}) (mem_nhdsSet_iff_forall.mp hd_germ x hac)
        rw [hEq]; exact hg_W ⟨x, hac, rfl⟩
    exact ⟨hKd_Od hx, hdW, Set.disjoint_left.mp hd_disj_K ⟨d x, ⟨x, hx, rfl⟩, rfl⟩⟩
  have hWK_open : IsOpen (W ∩ Φ ⁻¹' K_capsᶜ) :=
    hΦ_cd.continuousOn.isOpen_inter_preimage hWo hK_cl.isOpen_compl
  have hOdWK_open : IsOpen (O_d ∩ d ⁻¹' (W ∩ Φ ⁻¹' K_capsᶜ)) :=
    hd_cont_Od.isOpen_inter_preimage hOd_open hWK_open
  obtain ⟨ρ_d, hρd_pos, hρd_thick⟩ := hKd_cpt.exists_thickening_subset_open hOdWK_open hKd_W
  obtain ⟨e_g, hg_src, _, hg_eq⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  obtain ⟨V_g, hVg_open, hatt_Vg, hVg_eq⟩ := _root_.mem_nhdsSet_iff_exists.mp hd_germ
  obtain ⟨ε_g0, hεg0_pos, hεg0_thick⟩ :=
    (isCompact_unitCircleSet.prod isCompact_singleton).exists_thickening_subset_open
      (hVg_open.inter (e_g.open_source.inter hOdWK_open))
      (fun x hx => ⟨hatt_Vg (zeroSlice_unitCircleSet ▸ hx),
        hg_src (zeroSlice_unitCircleSet ▸ hx),
        hKd_W ⟨mem_closedUnitDisk_iff.mpr (mem_unitCircleSet.mp hx.1).le, hx.2⟩⟩)
  let ε_g : ℝ := min (η / 8) (min (ε_g0 / 8) (ρ_d / 8))
  have hεg_pos : 0 < ε_g := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεg_lt_η : ε_g ≤ η / 8 := min_le_left _ _
  have hεg_lt_ε0 : ε_g ≤ ε_g0 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  let K_core0 : Set complexTwoSpace := closedBall (0 : ℂ) (1 - ε_g / 2) ×ˢ ({(0 : ℂ)} : Set ℂ)
  have hKcore0_cpt : IsCompact K_core0 := (isCompact_closedBall _ _).prod isCompact_singleton
  have hKcore0_sub : K_core0 ⊆ O_d ∩ d ⁻¹' (U_box ∩ Φ ⁻¹' K_capsᶜ) := fun ⟨z, w⟩ ⟨hz, hw⟩ => by
    have hw0 : w = 0 := hw; subst hw0
    have hlt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
    refine ⟨hKd_Od ⟨mem_closedUnitDisk_iff.mpr hlt1.le, rfl⟩,
      hd_open ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt1, rfl⟩, rfl⟩,
      Set.disjoint_left.mp hd_disj_K ⟨d (z, 0), ⟨(z, 0), ⟨mem_closedUnitDisk_iff.mpr hlt1.le, rfl⟩, rfl⟩, rfl⟩⟩
  have hUboxK_open : IsOpen (U_box ∩ Φ ⁻¹' K_capsᶜ) :=
    (hΦ_cd.continuousOn.mono hUbox_W).isOpen_inter_preimage hUbox_o hK_cl.isOpen_compl
  obtain ⟨ρ_in, hρin_pos, hρin_thick⟩ := hKcore0_cpt.exists_thickening_subset_open
    (hd_cont_Od.isOpen_inter_preimage hOd_open hUboxK_open) hKcore0_sub
  let K_in : Set complexTwoSpace := d '' (closedBall (0 : ℂ) (1 - ε_g / 2) ×ˢ closedBall (0 : ℂ) (ρ_in / 2))
  have hKin_mem_thick : closedBall (0 : ℂ) (1 - ε_g / 2) ×ˢ closedBall (0 : ℂ) (ρ_in / 2) ⊆
      Metric.thickening ρ_in K_core0 := fun ⟨z, w⟩ ⟨hz, hw⟩ =>
    Metric.mem_thickening_iff.mpr ⟨(z, 0), ⟨hz, rfl⟩, by
      rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
      exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) (by linarith)⟩
  have hKin_cpt : IsCompact K_in :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (hd_cont_Od.mono (hKin_mem_thick.trans (hρin_thick.trans inter_subset_left)))
  have hKin_sub : K_in ⊆ U_box := by
    rintro _ ⟨x, hx, rfl⟩; exact (hρin_thick (hKin_mem_thick hx)).2.1
  have hKin_disj_K : Disjoint (Φ '' K_in) K_caps := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hK
    exact (hρin_thick (hKin_mem_thick hx)).2.2 hK
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  let ρ_max : ℝ := min (η / 8) (min (1 / (4 * C_η)) (min ((1 - η / 2) / 2)
    (min (ρ_d / 8) (min (ε_g / 4) (ρ_in / 8)))))
  have hρmax_pos : 0 < ρ_max :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  refine ⟨K_in, ρ_max, hKin_cpt, hKin_sub, hKin_disj_K, hρmax_pos,
    fun ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq => ?_⟩
  have hρC : ρ_base * C_η ≤ 1 / 4 := by
    have h1 : ρ_base ≤ 1 / (4 * C_η) := le_of_lt (lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : ρ_base * C_η ≤ (1 / (4 * C_η)) * C_η := mul_le_mul_of_nonneg_right h1 hC_pos.le
    rw [show (1 / (4 * C_η)) * C_η = 1 / 4 by field_simp [hC_pos.ne']] at h2; exact h2
  have hρ_rad : ρ_base < (1 - η / 2) / 2 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_d8 : ρ_base < ρ_d / 8 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_εg4 : ρ_base < ε_g / 4 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hρ_in8 : ρ_base < ρ_in / 8 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨hU_pol_open, hpol_cd, hpol_bij, hpol_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 hsgn hC_pos hC_bd hρC hρ_rad
  let baseCoord : Euc4 → complexTwoSpace := fun z => p1bStep3_polarCollarMap η ρ_base sgn (TW z)
  let U_pol : Set Euc4 := {z : Euc4 | |(euc4ToEuc2Prod z).2 1| < 3 / 2}
  have hbc_cd : ContDiffOn ℝ ∞ baseCoord U_pol :=
    hpol_cd.comp hTW_cd.contDiffOn fun z hz => by show |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2; rw [hTW_snd]; exact hz
  have hbc_bij : ∀ z ∈ U_pol, Function.Bijective (fderiv ℝ baseCoord z) := fun z hz => by
    have hTW_in : TW z ∈ U_pol := by show |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2; rw [hTW_snd]; exact hz
    have h1 := (hpol_cd.contDiffAt (hU_pol_open.mem_nhds hTW_in)).differentiableAt (by simp)
    have h2 := hTW_cd.differentiable (by simp) z
    change Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ_base sgn ∘ TW) z)
    rw [fderiv_comp z h1 h2]; exact (hpol_bij (TW z) hTW_in).comp (hTW_bij z)
  let U_dom : Set Euc4 := U_pol ∩ baseCoord ⁻¹' (O_d ∩ d ⁻¹' (W ∩ Φ ⁻¹' K_capsᶜ))
  have hUdom_open : IsOpen U_dom := hbc_cd.continuousOn.isOpen_inter_preimage hU_pol_open hOdWK_open
  have hHandle_sub : handleToEuc4 '' (univ : Set StandardHandle) ⊆ U_dom := by
    rintro _ ⟨p, -, rfl⟩
    have hu_le : ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ ≤ 1 := by
      rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv_le : ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).2‖ ≤ 1 := by
      rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| < 3 / 2 := by
      have h1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)
      have h2 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
        simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
      linarith
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad hu_le hv_le
    have hbc_eq : baseCoord (handleToEuc4 p) = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    refine ⟨hv1, hρd_thick (Metric.mem_thickening_iff.mpr ⟨((baseCoord (handleToEuc4 p)).1, 0),
      ⟨mem_closedUnitDisk_iff.mpr (by rw [hbc_eq]; exact hbd.1.trans hu_le), rfl⟩, ?_⟩)⟩
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _), hbc_eq]
    linarith [hbd.2.1]
  let F : Euc4 → M := fun z => Φ (d (baseCoord z))
  have hF_reg : ∀ z ∈ U_dom, ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    intro z hz
    have hreg_d := hz.2.1.2.flat
    have hd_cd : ContDiffAt ℝ ∞ d (baseCoord z) := hreg_d.smoothNear.contDiffAt
    have hd_bij : Function.Bijective (fderiv ℝ d (baseCoord z)) := by
      obtain ⟨e_d, he_d⟩ := hreg_d.2; rw [he_d.fderiv]; exact e_d.bijective
    have hbc_at : ContDiffAt ℝ ∞ baseCoord z := hbc_cd.contDiffAt (hU_pol_open.mem_nhds hz.1)
    have hcomp_cd : ContDiffAt ℝ ∞ (d ∘ baseCoord) z := hd_cd.comp z hbc_at
    have hcomp_bij : Function.Bijective (fderiv ℝ (d ∘ baseCoord) z) := by
      rw [fderiv_comp z (hd_cd.differentiableAt (by simp)) (hbc_at.differentiableAt (by simp))]
      exact hd_bij.comp (hbc_bij z hz.1)
    exact p1bStep3_contMDiff_comp_chart hWo hΦ_cd hΦ_bij hcomp_cd hcomp_bij hz.2.2.1
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUdom_open hHandle_sub
      (fun z hz => (hF_reg z hz).1.contMDiffWithinAt)
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := by
    intro p
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq p]
    rw [hev.fderiv_eq]; exact (hF_reg _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)).2
  have hE_inj : Function.Injective (fun p : StandardHandle => E_glob (handleToEuc4 p)) := by
    intro p₁ p₂ hEq
    change E_glob (handleToEuc4 p₁) = E_glob (handleToEuc4 p₂) at hEq
    rw [hE_eq p₁, hE_eq p₂] at hEq
    have hz1 := hHandle_sub ⟨p₁, mem_univ _, rfl⟩
    have hz2 := hHandle_sub ⟨p₂, mem_univ _, rfl⟩
    have h1 := hOd_inj hz1.2.1 hz2.2.1 (hΦ_inj hz1.2.2.1 hz2.2.2.1 hEq)
    have hv1 : |(euc4ToEuc2Prod (TW (handleToEuc4 p₁))).2 1| ≤ 3 / 2 := by rw [hTW_snd]; exact le_of_lt hz1.1
    have hv2 : |(euc4ToEuc2Prod (TW (handleToEuc4 p₂))).2 1| ≤ 3 / 2 := by rw [hTW_snd]; exact le_of_lt hz2.1
    exact isEmbedding_handleToEuc4.injective (hTW_inj (hpol_inj hv1 hv2 h1))
  have hZone : ∀ p : StandardHandle,
      (‖(p.1 : Euc2)‖ < 1 - ε_g / 2 → d (baseCoord (handleToEuc4 p)) ∈ K_in) ∧
      (1 - ε_g / 2 ≤ ‖(p.1 : Euc2)‖ → baseCoord (handleToEuc4 p) ∈ V_g ∧
        d (baseCoord (handleToEuc4 p)) = g.chart (baseCoord (handleToEuc4 p))) := by
    intro p
    have hu_le : ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ ≤ 1 := by
      rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv_le : ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).2‖ ≤ 1 := by
      rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad hu_le hv_le
    have hbc_eq : baseCoord (handleToEuc4 p) = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    constructor
    · intro hlt
      have h1 : ‖(baseCoord (handleToEuc4 p)).1‖ ≤ 1 - ε_g / 2 := by
        rw [hbc_eq]; exact hbd.1.trans (by rw [hTW_norm]; simpa [handleToEuc4] using hlt.le)
      have h2 : ‖(baseCoord (handleToEuc4 p)).2‖ ≤ ρ_in / 2 := by
        rw [hbc_eq]; linarith [hbd.2.1]
      exact ⟨baseCoord (handleToEuc4 p), ⟨mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr h2⟩, rfl⟩
    · intro hge
      have h1 : 1 - ε_g / 2 - ρ_base ≤ ‖(baseCoord (handleToEuc4 p)).1‖ := by
        have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ := by
          rw [hTW_norm]; simpa [handleToEuc4] using (by linarith : 1 - η / 2 < ‖(p.1 : Euc2)‖)
        change 1 - ε_g / 2 - ρ_base ≤ ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))).1‖
        rw [p1bStep3_polarCollarMap_eq_outer hgt]
        have hch := p1bStep3_collarChi_mem_Icc η ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖
        have hcos := Real.cos_le_one ((euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1 / 8)
        have hprod : p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ *
            Real.cos ((euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1 / 8) ≤ 1 := by
          nlinarith [hch.1, hch.2, hcos]
        have hpos_r : 0 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ -
            ρ_base * p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ *
              Real.cos ((euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1 / 8) := by nlinarith
        dsimp only [p1bStep3_radNorm2D]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le (by linarith)),
          LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
        have hnorm_ge : 1 - ε_g / 2 ≤ ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ := by
          rw [hTW_norm]; simpa [handleToEuc4] using hge
        nlinarith [hprod]
      have h1_le : ‖(baseCoord (handleToEuc4 p)).1‖ ≤ 1 := by rw [hbc_eq]; exact hbd.1.trans hu_le
      have h2_le : ‖(baseCoord (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := by rw [hbc_eq]; exact hbd.2.1
      have hrad1 : ‖(radialDirection (baseCoord (handleToEuc4 p)).1).val‖ = 1 := unitSphere.unit _
      have hdist1 : dist (baseCoord (handleToEuc4 p)).1 (radialDirection (baseCoord (handleToEuc4 p)).1).val =
          |‖(baseCoord (handleToEuc4 p)).1‖ - 1| := by
        rw [dist_eq_norm]
        have hsub : (baseCoord (handleToEuc4 p)).1 - (radialDirection (baseCoord (handleToEuc4 p)).1).val =
            (‖(baseCoord (handleToEuc4 p)).1‖ - 1) • (radialDirection (baseCoord (handleToEuc4 p)).1).val := by
          rw [sub_smul, one_smul, scale_radialDirection]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
      have hmem : baseCoord (handleToEuc4 p) ∈ V_g := (hεg0_thick (Metric.mem_thickening_iff.mpr
        ⟨((radialDirection (baseCoord (handleToEuc4 p)).1).val, 0),
          ⟨mem_unitCircleSet.mpr hrad1, rfl⟩, by
            rw [Prod.dist_eq, hdist1, dist_zero_right, abs_of_nonpos (by linarith)]
            exact max_lt (by linarith) (by linarith)⟩)).1
      exact ⟨hmem, hVg_eq hmem⟩
  let D : CInfFramedDisc b :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change E_glob (handleToEuc4 p.1) = b.map p
        rw [hE_eq p.1, hb_eq p]; dsimp only [F]
        have hge : 1 - ε_g / 2 ≤ ‖(p.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith
        rw [((hZone p.1).2 hge).2]
      disjoint_K := hW_K.mono_left (by
        rintro _ ⟨p, rfl⟩; change E_glob (handleToEuc4 p) ∈ Φ '' W
        rw [hE_eq p]; exact mem_image_of_mem Φ (hHandle_sub ⟨p, mem_univ _, rfl⟩).2.2.1)
      locally_injective := fun p => ⟨univ, univ_mem, hE_inj.injOn⟩
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  have hopen_disj : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
    have hpq : p = q.1 := hE_inj (hEq.symm.trans (D.agrees_boundary q).symm)
    have hlt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    have heq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [hpq, heq1] at hlt1; exact lt_irrefl 1 hlt1
  refine ⟨⟨D, hE_bij, hopen_disj⟩, hE_inj, ?_, ?_, fun p => hE_eq p, fun p _ => ?_⟩
  · rintro _ ⟨p, rfl⟩; change E_glob (handleToEuc4 p) ∈ Φ '' W
    rw [hE_eq p]; exact mem_image_of_mem Φ (hHandle_sub ⟨p, mem_univ _, rfl⟩).2.2.1
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    change E_glob (handleToEuc4 p) ∈ K_caps at hK
    rw [hE_eq p] at hK
    exact (hHandle_sub ⟨p, mem_univ _, rfl⟩).2.2.2 hK
  · by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - ε_g / 2
    · left
      change E_glob (handleToEuc4 p) ∈ Φ '' K_in
      rw [hE_eq p]; exact mem_image_of_mem Φ ((hZone p).1 hlt)
    · push Not at hlt
      right
      refine ⟨by linarith, ?_⟩
      change E_glob (handleToEuc4 p) = _
      rw [hE_eq p]; dsimp only [F]; rw [((hZone p).2 hlt).2]

set_option maxHeartbeats 1600000 in
/-- **Diagonal-Shift Collar Glue Engine (`p1bStep3_uniDual_stage6_of_shiftedDisk`)**:
Turns ANY embedded `+i*s`-shifted disk `d_in` spanning `g_s_r0 (z, w) = g (r₀ • z, w + i * s)`
(`7/8 < r₀ < 1`, interior in `U_in ⊆ U_box \ (r₆.support ∪ Φ⁻¹(K_caps) ∪ A_collar)`) into a
globally embedded disk `d_cap` (`DiffeoOn`, `SameBoundaryGerm d_cap g.chart`, interior in `U_box`)
AND certifies `UniDualStage6AvoidSpec (K := K) r₆ h₆ W U_box Φ K_caps`! -/
theorem p1bStep3_uniDual_stage6_of_shiftedDisk
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M} {K_caps : Set M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    (hK_cl : IsClosed K_caps)
    {e_r : OpenPartialHomeomorph (r₆.surface.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf : Set r₆.surface.sites.ambientSurface} {ρ_tube : ℝ}
    (he_dif : DiffeoOn (⇑e_r) e_r.source) (he_eq : ⇑e_r = r₆.surface.chart)
    (hU_sub : r₆.surface.sites.surface ⊆ U_surf)
    (htube_sub : U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r₆.surface.chart ⁻¹' W)
    {η₀ r₀ δ_buf s : ℝ}
    (hη₀_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₀)
    (hr₀_78 : 7 / 8 < r₀) (hr₀_lt1 : r₀ < 1)
    (hδbuf_pos : 0 < δ_buf) (hbuf_78 : 7 / 8 < r₀ - δ_buf) (hbuf_η : 1 - η₀ < r₀ - δ_buf)
    (hs_pos : 0 < s) (hs_tube : 4 * s < ρ_tube)
    (hTube_disj_caps : ∀ z w : ℂ, r₀ - δ_buf ≤ ‖z‖ → ‖z‖ ≤ 1 → ‖w‖ ≤ 4 * s →
      r₆.surface.attachingBoundary.chart (z, w) ∉ r₆.capInteriors ∧
      Φ (r₆.surface.attachingBoundary.chart (z, w)) ∉ K_caps)
    (hBand_in_Ubox : ∀ z w : ℂ, r₀ ≤ ‖z‖ → ‖z‖ ≤ (r₀ + 2) / 3 → ‖w‖ ≤ 4 * s →
      r₆.surface.attachingBoundary.chart (z, w) ∈ U_box)
    {U_in : Set complexTwoSpace} (d_in : ambientSelfMap)
    (hUin_o : IsOpen U_in) (hUin_sub : U_in ⊆ U_box)
    (hUin_disj_r6 : Disjoint U_in r₆.support)
    (hUin_disj_K : Disjoint (Φ '' U_in) K_caps)
    (hUin_disj_col : Disjoint U_in
      {y | ∃ z : ℂ, r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧
        y = r₆.surface.attachingBoundary.chart (z, uniDual_diagShift s
          (1 - Real.smoothTransition ((‖z‖ - (2 * r₀ + 1) / 3) / (((r₀ + 2) / 3) - (2 * r₀ + 1) / 3))))})
    (hdin_dif : DiffeoOn d_in (zeroSlice closedUnitDisk))
    (hdin_germ : SameBoundaryGerm d_in
      (fun q => r₆.surface.attachingBoundary.chart (r₀ • q.1, q.2 + Complex.I * (s : ℂ))))
    (hdin_open : d_in '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_in) :
    UniDualStage6AvoidSpec (K := K) r₆ h₆ W U_box Φ K_caps := by
  classical
  have hr₀_pos : 0 < r₀ := by linarith
  let r₁ : ℝ := (2 * r₀ + 1) / 3
  let r₂ : ℝ := (r₀ + 2) / 3
  have hr01 : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr12 : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr21 : r₂ < 1 := by dsimp [r₂]; linarith
  let χ_rad : ℝ → ℝ := fun r => 1 - Real.smoothTransition ((r - r₁) / (r₂ - r₁))
  have hχ_cd : ContDiff ℝ ∞ χ_rad :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχ_one : ∀ r, r ≤ r₁ → χ_rad r = 1 := fun r hr => by
    dsimp [χ_rad]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]
  have hχ_zero : ∀ r, r₂ ≤ r → χ_rad r = 0 := fun r hr => by
    dsimp [χ_rad]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)), sub_self]
  let S_diag : ambientSelfMap := fun q => (q.1, q.2 + uniDual_diagShift s (χ_rad ‖q.1‖))
  let S_diag_inv : ambientSelfMap := fun q => (q.1, q.2 - uniDual_diagShift s (χ_rad ‖q.1‖))
  have hSdiag_ld : ∀ q : complexTwoSpace, q.1 ≠ 0 → LocalDiffeoAt S_diag q := by
    intro q hq0
    have hsm1 : SmoothAt S_diag q := by
      refine smoothAt_iff.mpr (Filter.eventually_of_mem
        ((isOpen_ne.preimage continuous_fst).mem_nhds hq0) fun p hp => ?_)
      have hcd_n : ContDiffAt ℝ ∞ (fun x : complexTwoSpace => ‖x.1‖) p :=
        (contDiffAt_norm (𝕜 := ℝ) hp).comp p contDiffAt_fst
      exact contDiffAt_fst.prodMk (contDiffAt_snd.add
        ((uniDual_diagShift_contDiff s).contDiffAt.comp _ (hχ_cd.contDiffAt.comp p hcd_n)))
    have hsm2 : SmoothAt S_diag_inv (S_diag q) := by
      refine smoothAt_iff.mpr (Filter.eventually_of_mem
        ((isOpen_ne.preimage continuous_fst).mem_nhds hq0) fun p hp => ?_)
      have hcd_n : ContDiffAt ℝ ∞ (fun x : complexTwoSpace => ‖x.1‖) p :=
        (contDiffAt_norm (𝕜 := ℝ) hp).comp p contDiffAt_fst
      exact contDiffAt_fst.prodMk (contDiffAt_snd.sub
        ((uniDual_diagShift_contDiff s).contDiffAt.comp _ (hχ_cd.contDiffAt.comp p hcd_n)))
    exact (show InverseGerms S_diag S_diag_inv q from
      ⟨⟨hsm1, hsm2, Eventually.of_forall fun p => by simp [S_diag, S_diag_inv]⟩,
       Eventually.of_forall fun p => by simp [S_diag, S_diag_inv]⟩).localDiffeoAt
  have hmem_pd : ∀ z : ℂ, r₀ - δ_buf ≤ ‖z‖ → ‖z‖ ≤ 1 → z ∈ r₆.surface.sites.puncturedDisk := by
    intro z hlo hhi
    refine ⟨mem_closedUnitDisk_iff.mpr hhi, fun hmem => ?_⟩
    rcases mem_iUnion₂.mp hmem with ⟨p, hp, u, hu, hzu⟩
    have hdist : ‖z - p.center‖ < p.radius := by
      rw [← hzu]; change ‖(p.center + p.radius • u) - p.center‖ < p.radius
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.radius_pos.le]
      nlinarith [mem_ball_zero_iff.mp hu, p.radius_pos]
    have htri : ‖z‖ ≤ ‖z - p.center‖ + ‖p.center‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - p.center) p.center
    linarith [hη₀_sites p hp, p.radius_pos]
  let d_cap : ambientSelfMap := fun q =>
    if ‖q.1‖ < r₀ then d_in ((r₀⁻¹ : ℝ) • q.1, q.2)
    else r₆.surface.attachingBoundary.chart (S_diag q)
  have hAtt_ld : ∀ z w : ℂ, r₀ - δ_buf ≤ ‖z‖ → ‖z‖ ≤ 1 → ‖w‖ < ρ_tube →
      LocalDiffeoAt r₆.surface.attachingBoundary.chart (z, w) := by
    intro z w hlo hhi hw
    have hz_pd := hmem_pd z hlo hhi
    have htb_ld : LocalDiffeoAt r₆.surface.sites.thickenedBase (z, w) :=
      (r₆.surface.sites.diffeoOn_planeInclusion.localDiffeoAt z
        (r₆.surface.sites.puncturedDisk_subset_chart hz_pd)).prodMap (InverseGerms.identity w).localDiffeoAt
    have hsrc : r₆.surface.sites.thickenedBase (z, w) ∈ e_r.source :=
      (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hz_pd), mem_ball_zero_iff.mpr hw⟩).1
    rw [FramedSurface.attachingBoundary_eq]
    exact htb_ld.join (he_eq ▸ he_dif.localDiffeoAt _ hsrc)
  obtain ⟨V_in, hVin_open, hatt_Vin, hVin_eq⟩ := _root_.mem_nhdsSet_iff_exists.mp hdin_germ
  obtain ⟨ε_in0, hεin0_pos, hεin0_thick⟩ :=
    isCompact_attachingCircle.exists_thickening_subset_open hVin_open hatt_Vin
  have hdcap_ld : ∀ q ∈ zeroSlice closedUnitDisk, LocalDiffeoAt d_cap q := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    rcases lt_trichotomy ‖z‖ r₀ with hlt | heq | hgt
    · have hev : d_cap =ᶠ[𝓝 (z, (0 : ℂ))] (d_in ∘ radialScaling r₀⁻¹) := by
        filter_upwards [(isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hlt] with q hq
        have hq' : ‖q.1‖ < r₀ := hq
        simp only [d_cap, hq', ↓reduceIte, Function.comp_apply, radialScaling_eq]
      have hsc_mem : radialScaling r₀⁻¹ (z, (0 : ℂ)) ∈ zeroSlice closedUnitDisk := by
        refine ⟨mem_closedUnitDisk_iff.mpr ?_, rfl⟩
        simp only [radialScaling_eq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le]
        have : ‖z‖ / r₀ < 1 := (div_lt_one hr₀_pos).mpr hlt
        simpa [div_eq_inv_mul] using this.le
      exact ((radialScaling_localDiffeoAt (inv_ne_zero hr₀_pos.ne') (z, 0)).join
        (hdin_dif.localDiffeoAt _ hsc_mem)).congrNear hev
    · have hinv_ac : ((r₀⁻¹ : ℝ) • z, (0 : ℂ)) ∈ attachingCircle :=
        attachingCircle_iff.mpr ⟨by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le, heq, inv_mul_cancel₀ hr₀_pos.ne'], rfl⟩
      have hO_nhd : {q : complexTwoSpace | ((r₀⁻¹ : ℝ) • q.1, q.2) ∈ V_in ∧ ‖q.1‖ < r₁} ∈ 𝓝 (z, (0 : ℂ)) :=
        ((hVin_open.preimage (radialScaling r₀⁻¹).continuous).inter
          (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)).mem_nhds
            ⟨hatt_Vin hinv_ac, show ‖z‖ < r₁ by linarith⟩
      have hev : d_cap =ᶠ[𝓝 (z, (0 : ℂ))]
          (fun q => r₆.surface.attachingBoundary.chart (q.1, q.2 + Complex.I * (s : ℂ))) := by
        filter_upwards [hO_nhd] with q ⟨hqV, hqr1⟩
        dsimp only [d_cap]; split_ifs with hltq
        · rw [hVin_eq hqV]
          dsimp only
          have hmul : r₀ • ((r₀⁻¹ : ℝ) • q.1) = q.1 := by
            rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
          rw [hmul]
        · dsimp only [S_diag]
          rw [hχ_one ‖q.1‖ hqr1.le, uniDual_diagShift_one le_rfl]
      have hsh_ld : LocalDiffeoAt (fun q : complexTwoSpace => (q.1, q.2 + Complex.I * (s : ℂ))) (z, 0) :=
        (show InverseGerms (fun q : complexTwoSpace => (q.1, q.2 + Complex.I * (s : ℂ)))
            (fun q : complexTwoSpace => (q.1, q.2 - Complex.I * (s : ℂ))) (z, 0) from
          ⟨⟨by fun_prop, by fun_prop, Eventually.of_forall fun p => by simp⟩,
           Eventually.of_forall fun p => by simp⟩).localDiffeoAt
      have hnorm_is : ‖Complex.I * (s : ℂ)‖ < ρ_tube := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
        linarith
      exact (hsh_ld.join (by
        simpa [zero_add] using hAtt_ld z (Complex.I * (s : ℂ)) (by linarith) hz1 hnorm_is)).congrNear hev
    · have hev : d_cap =ᶠ[𝓝 (z, (0 : ℂ))] (r₆.surface.attachingBoundary.chart ∘ S_diag) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hgt] with q hq
        have hq' : r₀ < ‖q.1‖ := hq
        simp only [d_cap, not_lt.mpr hq'.le, ↓reduceIte, Function.comp_apply]
      have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
      have hwn : ‖uniDual_diagShift s (χ_rad ‖z‖)‖ < ρ_tube :=
        lt_of_le_of_lt (uniDual_diagShift_norm_le hs_pos.le _) (by linarith)
      exact ((hSdiag_ld (z, 0) hz0).join
        (by simpa [S_diag] using hAtt_ld z (uniDual_diagShift s (χ_rad ‖z‖)) (by linarith) hz1 hwn)).congrNear hev
  have hdcap_inj : InjOn d_cap (zeroSlice closedUnitDisk) := by
    rintro ⟨z₁, w₁⟩ ⟨hz₁, hw₁⟩ ⟨z₂, w₂⟩ ⟨hz₂, hw₂⟩ hEq
    have hw1 : w₁ = 0 := hw₁; subst hw1
    have hw2 : w₂ = 0 := hw₂; subst hw2
    have h1_le : ‖z₁‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz₁
    have h2_le : ‖z₂‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz₂
    by_cases h1 : ‖z₁‖ < r₀ <;> by_cases h2 : ‖z₂‖ < r₀
    · simp only [d_cap, h1, h2, ↓reduceIte] at hEq
      have hz1' : ((r₀⁻¹ : ℝ) • z₁, (0 : ℂ)) ∈ zeroSlice closedUnitDisk :=
        ⟨mem_closedUnitDisk_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le]
          have : ‖z₁‖ / r₀ < 1 := (div_lt_one hr₀_pos).mpr h1
          simpa [div_eq_inv_mul] using this.le), rfl⟩
      have hz2' : ((r₀⁻¹ : ℝ) • z₂, (0 : ℂ)) ∈ zeroSlice closedUnitDisk :=
        ⟨mem_closedUnitDisk_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le]
          have : ‖z₂‖ / r₀ < 1 := (div_lt_one hr₀_pos).mpr h2
          simpa [div_eq_inv_mul] using this.le), rfl⟩
      have heq' := congrArg Prod.fst (hdin_dif.injOn hz1' hz2' hEq)
      exact Prod.ext (smul_right_injective ℂ (inv_ne_zero hr₀_pos.ne') heq') rfl
    · exfalso
      simp only [d_cap, h1, h2, ↓reduceIte] at hEq
      have hmem1 : d_in ((r₀⁻¹ : ℝ) • z₁, 0) ∈ U_in := hdin_open ⟨((r₀⁻¹ : ℝ) • z₁, 0),
        ⟨mem_ball_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le]
          have : ‖z₁‖ / r₀ < 1 := (div_lt_one hr₀_pos).mpr h1
          simpa [div_eq_inv_mul] using this), rfl⟩, rfl⟩
      have hmem2 : r₆.surface.attachingBoundary.chart (S_diag (z₂, 0)) ∈
          {y | ∃ z : ℂ, r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧
            y = r₆.surface.attachingBoundary.chart (z, uniDual_diagShift s
              (1 - Real.smoothTransition ((‖z‖ - (2 * r₀ + 1) / 3) / (((r₀ + 2) / 3) - (2 * r₀ + 1) / 3))))} :=
        ⟨z₂, not_lt.mp h2, h2_le, by simp [S_diag, χ_rad, r₁, r₂]⟩
      exact Set.disjoint_left.mp hUin_disj_col hmem1 (hEq ▸ hmem2)
    · exfalso
      simp only [d_cap, h1, h2, ↓reduceIte] at hEq
      have hmem2 : d_in ((r₀⁻¹ : ℝ) • z₂, 0) ∈ U_in := hdin_open ⟨((r₀⁻¹ : ℝ) • z₂, 0),
        ⟨mem_ball_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le]
          have : ‖z₂‖ / r₀ < 1 := (div_lt_one hr₀_pos).mpr h2
          simpa [div_eq_inv_mul] using this), rfl⟩, rfl⟩
      have hmem1 : r₆.surface.attachingBoundary.chart (S_diag (z₁, 0)) ∈
          {y | ∃ z : ℂ, r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧
            y = r₆.surface.attachingBoundary.chart (z, uniDual_diagShift s
              (1 - Real.smoothTransition ((‖z‖ - (2 * r₀ + 1) / 3) / (((r₀ + 2) / 3) - (2 * r₀ + 1) / 3))))} :=
        ⟨z₁, not_lt.mp h1, h1_le, by simp [S_diag, χ_rad, r₁, r₂]⟩
      exact Set.disjoint_left.mp hUin_disj_col hmem2 (hEq.symm ▸ hmem1)
    · simp only [d_cap, h1, h2, ↓reduceIte] at hEq
      have hz1_pd := hmem_pd z₁ (by linarith [not_lt.mp h1]) h1_le
      have hz2_pd := hmem_pd z₂ (by linarith [not_lt.mp h2]) h2_le
      have hsrc1 : (r₆.surface.sites.planeInclusion z₁, uniDual_diagShift s (χ_rad ‖z₁‖)) ∈ e_r.source :=
        (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hz1_pd),
          mem_ball_zero_iff.mpr (lt_of_le_of_lt (uniDual_diagShift_norm_le hs_pos.le _) (by linarith))⟩).1
      have hsrc2 : (r₆.surface.sites.planeInclusion z₂, uniDual_diagShift s (χ_rad ‖z₂‖)) ∈ e_r.source :=
        (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hz2_pd),
          mem_ball_zero_iff.mpr (lt_of_le_of_lt (uniDual_diagShift_norm_le hs_pos.le _) (by linarith))⟩).1
      have heq_p := e_r.injOn hsrc1 hsrc2 (by
        rw [congrFun he_eq, congrFun he_eq]; simpa [S_diag, FramedSurface.attachingBoundary_eq, HandleSites.thickenedBase] using hEq)
      exact Prod.ext (r₆.surface.sites.diffeoOn_planeInclusion.injOn
        (r₆.surface.sites.puncturedDisk_subset_chart hz1_pd)
        (r₆.surface.sites.puncturedDisk_subset_chart hz2_pd) (congrArg Prod.fst heq_p)) rfl
  have hdcap_dif : DiffeoOn d_cap (zeroSlice closedUnitDisk) := ⟨hdcap_ld, hdcap_inj⟩
  have hdcap_germ : SameBoundaryGerm d_cap r₆.surface.attachingBoundary.chart := by
    apply eventually_nhdsSet_iff_forall.mpr
    rintro _ ⟨x, rfl⟩
    have hgt : r₂ < ‖(circleInPlane x).1‖ := by rw [circleInPlane, unitSphere.unit]; exact hr21
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hgt] with q hq
    have hq' : r₂ < ‖q.1‖ := hq
    have hge_r0 : ¬ ‖q.1‖ < r₀ := not_lt.mpr (by linarith)
    simp only [d_cap, hge_r0, ↓reduceIte, S_diag, hχ_zero ‖q.1‖ hq'.le, uniDual_diagShift_zero le_rfl, add_zero]
  have hdcap_open : d_cap '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_box := by
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hlt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    by_cases hlt0 : ‖z‖ < r₀
    · simp only [d_cap, hlt0, ↓reduceIte]
      exact hUin_sub (hdin_open ⟨((r₀⁻¹ : ℝ) • z, 0), ⟨mem_ball_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le]
        have : ‖z‖ / r₀ < 1 := (div_lt_one hr₀_pos).mpr hlt0
        simpa [div_eq_inv_mul] using this), rfl⟩, rfl⟩)
    · push Not at hlt0
      simp only [d_cap, not_lt.mpr hlt0, ↓reduceIte, S_diag, zero_add]
      by_cases hle2 : ‖z‖ ≤ r₂
      · exact hBand_in_Ubox z (uniDual_diagShift s (χ_rad ‖z‖)) hlt0 hle2
          ((uniDual_diagShift_norm_le hs_pos.le _).trans (by linarith))
      · push Not at hle2
        rw [hχ_zero ‖z‖ hle2.le, uniDual_diagShift_zero le_rfl]
        have hz_pd := hmem_pd z (by linarith) hlt1.le
        refine hUbox_sub (Or.inl ⟨⟨r₆.surface.sites.planeInclusion z,
          r₆.surface.sites.plane_mem_surface hz_pd, rfl⟩, ?_⟩)
        rintro ⟨u, hu, hEq⟩
        obtain ⟨hu1, hu2⟩ := attachingCircle_iff.mp hu
        have hu_pd := hmem_pd u.1 (by linarith) hu1.le
        have hEq' : r₆.surface.parametrization (r₆.surface.sites.planeInclusion u.1) =
            r₆.surface.parametrization (r₆.surface.sites.planeInclusion z) := by
          have : r₆.surface.chart (r₆.surface.sites.planeInclusion u.1, u.2) =
              r₆.surface.chart (r₆.surface.sites.planeInclusion z, 0) := hEq
          rwa [hu2] at this
        have hpl := r₆.surface.embeddingOn_parametrization.injOn
          (r₆.surface.sites.plane_mem_surface hu_pd) (r₆.surface.sites.plane_mem_surface hz_pd) hEq'
        have huz := r₆.surface.sites.diffeoOn_planeInclusion.injOn
          (r₆.surface.sites.puncturedDisk_subset_chart hu_pd)
          (r₆.surface.sites.puncturedDisk_subset_chart hz_pd) hpl
        rw [huz] at hu1; linarith
  have hdcap_disj_K : Disjoint (Φ '' (d_cap '' zeroSlice closedUnitDisk)) K_caps := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩, rfl⟩ hK
    have hw0 : w = 0 := hw; subst hw0
    by_cases hlt0 : ‖z‖ < r₀
    · simp only [d_cap, hlt0, ↓reduceIte] at hK
      have hmem : d_in ((r₀⁻¹ : ℝ) • z, 0) ∈ U_in := hdin_open ⟨((r₀⁻¹ : ℝ) • z, 0),
        ⟨mem_ball_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le]
          have : ‖z‖ / r₀ < 1 := (div_lt_one hr₀_pos).mpr hlt0
          simpa [div_eq_inv_mul] using this), rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hUin_disj_K ⟨_, hmem, rfl⟩ hK
    · push Not at hlt0
      simp only [d_cap, not_lt.mpr hlt0, ↓reduceIte, S_diag, zero_add] at hK
      exact (hTube_disj_caps z (uniDual_diagShift s (χ_rad ‖z‖)) (by linarith)
        (mem_closedUnitDisk_iff.mp hz) ((uniDual_diagShift_norm_le hs_pos.le _).trans (by linarith))).2 hK
  -- Prep inner thickness `δ_in` and `ρ_u` so every `d_cap pc` splits cleanly into `U_in` vs collar tube!
  let δ_in : ℝ := min (δ_buf / 2) (r₀ * (ε_in0 / 4))
  have hδin_pos : 0 < δ_in := lt_min (by positivity) (by positivity)
  have hδin_lt : δ_in < r₀ := by
    have : δ_in ≤ δ_buf / 2 := min_le_left _ _; linarith
  obtain ⟨O_din0, hOdin0_open, hKdin_sub, _⟩ := hdin_dif.embeddingOn.extends_to_open
    (isCompact_closedUnitDisk.prod isCompact_singleton)
  let O_din : Set complexTwoSpace := {x ∈ O_din0 | LocalDiffeoAt d_in x}
  have hOdin_open : IsOpen O_din := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    filter_upwards [hOdin0_open.mem_nhds hx.1, hx.2.near] with y hy hld; exact ⟨hy, hld⟩
  have hdin_cont : ContinuousOn d_in O_din := fun x hx => hx.2.smoothAt.continuousAt.continuousWithinAt
  let K_in_dom : Set complexTwoSpace := closedBall (0 : ℂ) (1 - δ_in / r₀) ×ˢ ({(0 : ℂ)} : Set ℂ)
  have hKindom_sub : K_in_dom ⊆ O_din ∩ d_in ⁻¹' U_in := fun ⟨z, w⟩ ⟨hz, hw⟩ => by
    have hw0 : w = 0 := hw; subst hw0
    have hlt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz)
      (by have : 0 < δ_in / r₀ := div_pos hδin_pos hr₀_pos; linarith)
    exact ⟨⟨hKdin_sub ⟨mem_closedUnitDisk_iff.mpr hlt1.le, rfl⟩,
      hdin_dif.localDiffeoAt _ ⟨mem_closedUnitDisk_iff.mpr hlt1.le, rfl⟩⟩,
      hdin_open ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt1, rfl⟩, rfl⟩⟩
  obtain ⟨ρ_u, hρu_pos, hρu_thick⟩ :=
    ((isCompact_closedBall (0 : ℂ) (1 - δ_in / r₀)).prod isCompact_singleton).exists_thickening_subset_open
      (hdin_cont.isOpen_inter_preimage hOdin_open hUin_o) hKindom_sub
  refine ⟨1 / 2, by norm_num, le_rfl, fun {η} hη0 hη_lt => ?_⟩
  obtain ⟨K_in, ρ_cap, hKin_cpt, hKin_sub, hKin_disj_K, hρcap_pos, hCap⟩ :=
    p1bStep3_uniDual_embeddedDisk_to_smoothCap_M r₆.surface.attachingBoundary d_cap
      hWo hΦ_cd hΦ_bij hΦ_inj hW_K hUbox_o hUbox_W
      (r₆.surface.attachingBoundary_subset_image.trans (subset_union_left.trans hr₆_W))
      hUbox_disj_bdy hdcap_dif hdcap_germ hdcap_open hK_cl hdcap_disj_K hη0 hη_lt
  let ρ_max : ℝ := min ρ_cap (min (s / 4) (min (ρ_u / 4) (min (ε_in0 / 4) ((1 - η / 2) / 2))))
  have hρmax_pos : 0 < ρ_max :=
    lt_min hρcap_pos (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by linarith))))
  refine ⟨ρ_max, K_in, hρmax_pos, hKin_cpt, hKin_sub, hKin_disj_K,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_cap : ρ_base < ρ_cap := lt_of_lt_of_le hρ_lt (min_le_left _ _)
  have hρ_s4 : ρ_base < s / 4 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_u4 : ρ_base < ρ_u / 4 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_ε4 : ρ_base < ε_in0 / 4 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_rad : ρ_base < (1 - η / 2) / 2 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨C, hC_inj, hC_W, hC_disj_K, hC_eq, hC_zone⟩ :=
    hCap ρ_base hρ0 hρ_cap hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  -- Core avoidance helper for ANY `q : StandardHandle` satisfying the cone condition on `‖pc.1‖ ≥ r₀`!
  have hpt_avoid : ∀ (q : StandardHandle),
      (r₀ ≤ ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q))).1‖ →
        |(p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q))).2.re| ≠
        |(p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q))).2.im|) →
      C.disc.framing q ∉ Φ '' r₆.support ∪ K_caps := by
    intro q hcone hmem
    rcases hmem with ⟨y_r6, hy_r6, hEq⟩ | hK
    · rw [hC_eq q] at hEq
      set ztw := TW (handleToEuc4 q)
      set pc := p1bStep3_polarCollarMap η ρ_base sgn ztw
      have hu_le : ‖(euc4ToEuc2Prod ztw).1‖ ≤ 1 := by
        dsimp [ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact mem_closedBall_zero_iff.mp q.1.2
      have hv_le : ‖(euc4ToEuc2Prod ztw).2‖ ≤ 1 := by
        dsimp [ztw]; rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact mem_closedBall_zero_iff.mp q.2.2
      have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad hu_le hv_le
      have hpc_eq : pc = p1bStep3_polarCollarMap η ρ_base sgn
          (euc2ProdToEuc4 ((euc4ToEuc2Prod ztw).1, (euc4ToEuc2Prod ztw).2)) := by
        simp [pc, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hpc1_le : ‖pc.1‖ ≤ 1 := by rw [hpc_eq]; exact hbd.1.trans hu_le
      have hpc2_le : ‖pc.2‖ ≤ 2 * ρ_base := by rw [hpc_eq]; exact hbd.2.1
      have hpc_W : d_cap pc ∈ W := by
        have h1 := hC_W ⟨q, rfl⟩
        rw [hC_eq q] at h1
        rcases h1 with ⟨w, hwW, hwEq⟩
        -- wait: `d_cap pc` is itself in `W` directly from cases below!
        by_cases hlt0 : ‖pc.1‖ < r₀
        · by_cases hle_in : ‖pc.1‖ ≤ r₀ - δ_in
          · have hmem_u : d_in ((r₀⁻¹ : ℝ) • pc.1, pc.2) ∈ U_in := (hρu_thick (Metric.mem_thickening_iff.mpr
              ⟨((r₀⁻¹ : ℝ) • pc.1, 0), ⟨mem_closedBall_zero_iff.mpr (by
                rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le]
                have hdiv : ‖pc.1‖ / r₀ ≤ 1 - δ_in / r₀ := by
                  rw [le_sub_iff_add_le, ← add_div, div_le_one hr₀_pos]; linarith
                simpa [div_eq_inv_mul] using hdiv), rfl⟩, by
                  rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]; linarith⟩)).2
            simp only [d_cap, hlt0, ↓reduceIte]; exact hUbox_W (hUin_sub hmem_u)
          · push Not at hle_in
            have hrad1 : ‖(radialDirection ((r₀⁻¹ : ℝ) • pc.1)).val‖ = 1 := unitSphere.unit _
            have hnorm_sc : ‖(r₀⁻¹ : ℝ) • pc.1‖ = ‖pc.1‖ / r₀ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le, div_eq_inv_mul]
            have hmem_Vin : ((r₀⁻¹ : ℝ) • pc.1, pc.2) ∈ V_in := hεin0_thick (Metric.mem_thickening_iff.mpr
              ⟨((radialDirection ((r₀⁻¹ : ℝ) • pc.1)).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
                rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
                have hsub : (r₀⁻¹ : ℝ) • pc.1 - (radialDirection ((r₀⁻¹ : ℝ) • pc.1)).val =
                    (‖(r₀⁻¹ : ℝ) • pc.1‖ - 1) • (radialDirection ((r₀⁻¹ : ℝ) • pc.1)).val := by
                  rw [sub_smul, one_smul, scale_radialDirection]
                rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, hnorm_sc,
                  abs_of_nonpos (by rw [sub_nonpos, div_le_one hr₀_pos]; exact hlt0.le)]
                have h1 : 1 - ‖pc.1‖ / r₀ < δ_in / r₀ := by
                  rw [sub_lt_iff_lt_add, ← add_div, one_lt_div hr₀_pos]; linarith
                have h2 : δ_in / r₀ ≤ ε_in0 / 4 := by
                  rw [div_le_iff₀ hr₀_pos]; have := min_le_right (δ_buf / 2) (r₀ * (ε_in0 / 4)); linarith
                exact max_lt (by linarith) (by linarith)⟩)
            have hEq_d : d_cap pc = r₆.surface.attachingBoundary.chart (pc.1, pc.2 + Complex.I * (s : ℂ)) := by
              simp only [d_cap, hlt0, ↓reduceIte]
              rw [hVin_eq hmem_Vin]
              dsimp only
              have hmul : r₀ • ((r₀⁻¹ : ℝ) • pc.1) = pc.1 := by
                rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
              rw [hmul]
            rw [hEq_d]
            have hz_pd := hmem_pd pc.1 (by have : δ_in ≤ δ_buf / 2 := min_le_left _ _; linarith) hpc1_le
            have hwn : ‖pc.2 + Complex.I * (s : ℂ)‖ < ρ_tube := by
              calc ‖pc.2 + Complex.I * (s : ℂ)‖ ≤ ‖pc.2‖ + ‖Complex.I * (s : ℂ)‖ := norm_add_le _ _
                _ = ‖pc.2‖ + s := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
                _ < ρ_tube := by linarith
            exact (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hz_pd), mem_ball_zero_iff.mpr hwn⟩).2
        · push Not at hlt0
          simp only [d_cap, not_lt.mpr hlt0, ↓reduceIte, S_diag]
          have hz_pd := hmem_pd pc.1 (by linarith) hpc1_le
          have hwn : ‖pc.2 + uniDual_diagShift s (χ_rad ‖pc.1‖)‖ < ρ_tube := by
            calc ‖pc.2 + uniDual_diagShift s (χ_rad ‖pc.1‖)‖
                ≤ ‖pc.2‖ + ‖uniDual_diagShift s (χ_rad ‖pc.1‖)‖ := norm_add_le _ _
              _ ≤ 2 * ρ_base + 2 * s := add_le_add hpc2_le (uniDual_diagShift_norm_le hs_pos.le _)
              _ < ρ_tube := by linarith
          exact (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hz_pd), mem_ball_zero_iff.mpr hwn⟩).2
      have hEq_c : d_cap pc = y_r6 := hΦ_inj hpc_W (hr₆_W hy_r6) hEq.symm
      rw [← hEq_c] at hy_r6
      by_cases hlt0 : ‖pc.1‖ < r₀
      · by_cases hle_in : ‖pc.1‖ ≤ r₀ - δ_in
        · have hmem_u : d_in ((r₀⁻¹ : ℝ) • pc.1, pc.2) ∈ U_in := (hρu_thick (Metric.mem_thickening_iff.mpr
            ⟨((r₀⁻¹ : ℝ) • pc.1, 0), ⟨mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le]
              have hdiv : ‖pc.1‖ / r₀ ≤ 1 - δ_in / r₀ := by
                rw [le_sub_iff_add_le, ← add_div, div_le_one hr₀_pos]; linarith
              simpa [div_eq_inv_mul] using hdiv), rfl⟩, by
                rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]; linarith⟩)).2
          simp only [d_cap, hlt0, ↓reduceIte] at hy_r6
          exact Set.disjoint_left.mp hUin_disj_r6 hmem_u hy_r6
        · push Not at hle_in
          have hrad1 : ‖(radialDirection ((r₀⁻¹ : ℝ) • pc.1)).val‖ = 1 := unitSphere.unit _
          have hnorm_sc : ‖(r₀⁻¹ : ℝ) • pc.1‖ = ‖pc.1‖ / r₀ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le, div_eq_inv_mul]
          have hmem_Vin : ((r₀⁻¹ : ℝ) • pc.1, pc.2) ∈ V_in := hεin0_thick (Metric.mem_thickening_iff.mpr
            ⟨((radialDirection ((r₀⁻¹ : ℝ) • pc.1)).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
              rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
              have hsub : (r₀⁻¹ : ℝ) • pc.1 - (radialDirection ((r₀⁻¹ : ℝ) • pc.1)).val =
                  (‖(r₀⁻¹ : ℝ) • pc.1‖ - 1) • (radialDirection ((r₀⁻¹ : ℝ) • pc.1)).val := by
                rw [sub_smul, one_smul, scale_radialDirection]
              rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, hnorm_sc,
                abs_of_nonpos (by rw [sub_nonpos, div_le_one hr₀_pos]; exact hlt0.le)]
              have h1 : 1 - ‖pc.1‖ / r₀ < δ_in / r₀ := by
                rw [sub_lt_iff_lt_add, ← add_div, one_lt_div hr₀_pos]; linarith
              have h2 : δ_in / r₀ ≤ ε_in0 / 4 := by
                rw [div_le_iff₀ hr₀_pos]; have := min_le_right (δ_buf / 2) (r₀ * (ε_in0 / 4)); linarith
              exact max_lt (by linarith) (by linarith)⟩)
          have hEq_d : d_cap pc = r₆.surface.attachingBoundary.chart (pc.1, pc.2 + Complex.I * (s : ℂ)) := by
            simp only [d_cap, hlt0, ↓reduceIte]
            rw [hVin_eq hmem_Vin]
            dsimp only
            have hmul : r₀ • ((r₀⁻¹ : ℝ) • pc.1) = pc.1 := by
              rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
            rw [hmul]
          rw [hEq_d] at hy_r6
          have hwn4 : ‖pc.2 + Complex.I * (s : ℂ)‖ ≤ 4 * s := by
            calc ‖pc.2 + Complex.I * (s : ℂ)‖ ≤ ‖pc.2‖ + ‖Complex.I * (s : ℂ)‖ := norm_add_le _ _
              _ = ‖pc.2‖ + s := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
              _ ≤ 4 * s := by linarith
          rcases hy_r6 with ⟨a, ha, haEq⟩ | hcap
          · have hz_pd := hmem_pd pc.1 (by have : δ_in ≤ δ_buf / 2 := min_le_left _ _; linarith) hpc1_le
            have hsrc1 : (a, (0 : ℂ)) ∈ e_r.source :=
              (htube_sub ⟨hU_sub ha, mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith)⟩).1
            have hsrc2 : (r₆.surface.sites.planeInclusion pc.1, pc.2 + Complex.I * (s : ℂ)) ∈ e_r.source :=
              (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hz_pd), mem_ball_zero_iff.mpr (by linarith)⟩).1
            have heq_p := e_r.injOn hsrc1 hsrc2 (by rw [congrFun he_eq, congrFun he_eq]; exact haEq)
            have him := congrArg (fun p : r₆.surface.sites.ambientSurface × ℂ => p.2.im) heq_p
            simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul] at him
            have hpc2_im : |pc.2.im| ≤ 2 * ρ_base := (Complex.abs_im_le_norm pc.2).trans hpc2_le
            linarith [(abs_le.mp hpc2_im).1]
          · exact (hTube_disj_caps pc.1 (pc.2 + Complex.I * (s : ℂ))
              (by have : δ_in ≤ δ_buf / 2 := min_le_left _ _; linarith) hpc1_le hwn4).1 hcap
      · push Not at hlt0
        simp only [d_cap, not_lt.mpr hlt0, ↓reduceIte, S_diag] at hy_r6
        have hwn4 : ‖pc.2 + uniDual_diagShift s (χ_rad ‖pc.1‖)‖ ≤ 4 * s := by
          calc ‖pc.2 + uniDual_diagShift s (χ_rad ‖pc.1‖)‖
              ≤ ‖pc.2‖ + ‖uniDual_diagShift s (χ_rad ‖pc.1‖)‖ := norm_add_le _ _
            _ ≤ 2 * ρ_base + 2 * s := add_le_add hpc2_le (uniDual_diagShift_norm_le hs_pos.le _)
            _ ≤ 4 * s := by linarith
        rcases hy_r6 with ⟨a, ha, haEq⟩ | hcap
        · have hz_pd := hmem_pd pc.1 (by linarith) hpc1_le
          have hsrc1 : (a, (0 : ℂ)) ∈ e_r.source :=
            (htube_sub ⟨hU_sub ha, mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith)⟩).1
          have hsrc2 : (r₆.surface.sites.planeInclusion pc.1, pc.2 + uniDual_diagShift s (χ_rad ‖pc.1‖)) ∈ e_r.source :=
            (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hz_pd), mem_ball_zero_iff.mpr (by linarith)⟩).1
          have heq_p := e_r.injOn hsrc1 hsrc2 (by rw [congrFun he_eq, congrFun he_eq]; exact haEq)
          have h0 : pc.2 + uniDual_diagShift s (χ_rad ‖pc.1‖) = 0 := (congrArg Prod.snd heq_p).symm
          have hpc2_im : |pc.2.im| ≤ s / 2 :=
            ((Complex.abs_im_le_norm pc.2).trans hpc2_le).trans (by linarith)
          exact uniDual_diagShift_add_ne_zero hs_pos hpc2_im (hcone hlt0) h0
        · exact (hTube_disj_caps pc.1 (pc.2 + uniDual_diagShift s (χ_rad ‖pc.1‖))
            (by linarith) hpc1_le hwn4).1 hcap
    · exact Set.disjoint_left.mp hC_disj_K ⟨q, rfl⟩ hK
  refine ⟨C, hC_inj, ?_, hC_disj_K, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; rw [← C.disc.agrees_boundary p]; exact hC_W ⟨p.1, rfl⟩
  · rintro _ ⟨p, rfl⟩; exact Or.inr ⟨p.1, by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith, hb_eq p⟩
  · rintro _ ⟨p, rfl⟩
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1
    · rcases hC_zone p hlt with hK | ⟨hge, hEq⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hEq⟩
    · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      exact Or.inr ⟨p, by linarith, (C.disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩).trans (hb_eq _)⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    rcases hC_zone p hlt with hK | ⟨hge, hEq⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hlt, hEq⟩
  · intro α ρ hα0 hα hρs0 hρs
    have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
    have hcarrier_sub : ∀ {b' : FramedDiskBoundary M K} (D : SmoothCap4D b'),
        SmoothModelGrope4D.carrier (h := 0) D = Set.range D.disc.framing := fun D => by
      change Set.range _ ∪ Set.range D.disc.framing = Set.range D.disc.framing
      exact union_eq_right.mpr (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, D.disc.agrees_boundary p⟩)
    have hsub_disj : Disjoint (SmoothModelGrope4D.carrier (h := 0) (C.subCap hα16 hρs0 hρ32))
        (Φ '' r₆.support ∪ K_caps) := by
      rw [hcarrier_sub, Set.disjoint_left]; rintro _ ⟨p, rfl⟩
      let v' : ClosedD2 := ⟨WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1],
        mem_closedBall_zero_iff.mpr (by
          have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32
            (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
          rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this)⟩
      have heq : (C.subCap hα16 hρs0 hρ32).disc.framing p = C.disc.framing (p.1, v') := by
        rw [← (C.subCap hα16 hρs0 hρ32).disc.extMap_eq p, ← C.disc.extMap_eq (p.1, v')]; rfl
      rw [heq]
      refine hpt_avoid (p.1, v') fun _ => ne_of_lt (uniDual_polarCollar_unrot_cone hρ0 hsgn hα0 hα16 hρs0 hρs
        (mem_closedBall_zero_iff.mp p.2.2)
        (by rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4])).1
    have hrot_disj : Disjoint
        (SmoothModelGrope4D.carrier (h := 0) (C.rotNegPiDivTwo.subCap hα16 hρs0 hρ32))
        (Φ '' r₆.support ∪ K_caps) := by
      rw [hcarrier_sub, Set.disjoint_left]; rintro _ ⟨p, rfl⟩
      let v1 : Euc 2 := WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1]
      have hv1_le : ‖v1‖ ≤ 1 := by
        have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32
          (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
        rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this
      let zc := collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v1))
      have hnv2 : ‖(euc4ToEuc2Prod zc).2‖ = ‖v1‖ := by
        simp only [zc, collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
      let v2 : ClosedD2 := ⟨(euc4ToEuc2Prod zc).2, mem_closedBall_zero_iff.mpr (hnv2.symm ▸ hv1_le)⟩
      have heq : (C.rotNegPiDivTwo.subCap hα16 hρs0 hρ32).disc.framing p = C.disc.framing (p.1, v2) := by
        rw [← (C.rotNegPiDivTwo.subCap hα16 hρs0 hρ32).disc.extMap_eq p, ← C.disc.extMap_eq (p.1, v2)]
        change C.disc.extMap (collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4
          ((euc4ToEuc2Prod (handleToEuc4 p)).1,
            WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod (handleToEuc4 p)).2 0,
              Real.sin α + ρ * (euc4ToEuc2Prod (handleToEuc4 p)).2 1]))) =
          C.disc.extMap (handleToEuc4 (p.1, v2))
        apply congrArg C.disc.extMap
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v2, zc, collarRotMap, v1]
      rw [heq]
      refine hpt_avoid (p.1, v2) fun hr0_le => ?_
      have hu_ge : 7 / 8 ≤ ‖p.1.1‖ := by
        have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
          (u := (euc4ToEuc2Prod (TW (handleToEuc4 (p.1, v2)))).1)
          (v := (euc4ToEuc2Prod (TW (handleToEuc4 (p.1, v2)))).2)
          (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp v2.2)
        have h1 : ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (p.1, v2)))).1‖ ≤ ‖p.1.1‖ := by
          have hbc : p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (p.1, v2))) =
              p1bStep3_polarCollarMap η ρ_base sgn (euc2ProdToEuc4
                ((euc4ToEuc2Prod (TW (handleToEuc4 (p.1, v2)))).1,
                 (euc4ToEuc2Prod (TW (handleToEuc4 (p.1, v2)))).2)) := by
            simp [euc2ProdToEuc4_euc4ToEuc2Prod]
          rw [hbc]; exact hbd.1.trans (by rw [hTW_norm]; simp [handleToEuc4])
        linarith
      exact ne_of_gt (uniDual_polarCollar_rot_cone hρ0 hsgn hα0 hα16 hρs0 hρs hu_ge
        (mem_closedBall_zero_iff.mp p.2.2)
        (by rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4])).1
    constructor
    · exact hsub_disj
    · unfold SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.carrier
      dsimp only
      rw [eqRec_smoothModelGrope4D_bodyCarrier, eqRec_smoothModelGrope4D_capsCarrier]
      exact hrot_disj

end EmbeddedLiftAndCollarGlue

/-! ## Section 3 — Unified Shifted Stage-6 Builder + Mode-I & Mode-II Theorems -/

section ConcreteStage6Lifts

set_option maxHeartbeats 2400000 in
/-- **Unified Shifted Stage-6 Embedded Lift Engine (Mode I & Mode II)**:
Given ANY `r₆ : TowerStage .partiallyCapped`, factor `fac : TorusFactor` (`.first` or `.second`)
with `hUntwisted : ∀ p, r₆.surface.outletRotation (p, fac) = 1`, closed `K_caps` avoiding
`Φ '' (r₆.support \ B_out)` with `w.im = 0` near `B_out`, and embedded outlet disks `D_orig p`
whose compact cores `D_orig p '' zeroSlice (ball 0 1)` lie in `U_box \ (r₆.surface.image ∪ Φ⁻¹(K_caps))`,
are pairwise disjoint, and avoid other `(r₆.cap q).image` (plus when `fac = .second`, avoid all
`(r₆.cap q).image`), shifts BOTH `r₆.surface` (trimmed to `r₀ > 7/8`) AND `D_orig p` into `w.im > 0`,
contracts via `p1bStep3_uniDual_framedSurface_embedded_modelDisk`, and glues via
`p1bStep3_uniDual_stage6_of_shiftedDisk` to certify `UniDualStage6AvoidSpec`! -/
theorem p1bStep3_uniDual_stage6_embedded_coreAvoid_of_outletDisks
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (fac : TorusFactor)
    (hUntwisted : ∀ p : r₆.surface.sites.sites, r₆.surface.outletRotation (p, fac) = 1)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M} {K_caps : Set M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    (hK_cl : IsClosed K_caps)
    (hK_rest : Disjoint (Φ '' (r₆.support \ ⋃ o : r₆.Outlet, (r₆.outletCircle o).support)) K_caps)
    (hK_real : ∀ (o : r₆.Outlet) (ρ : ℝ), 0 < ρ → ∃ V_o : Set complexTwoSpace, IsOpen V_o ∧
      (r₆.outletCircle o).support ⊆ V_o ∧
      ∀ y ∈ V_o, Φ y ∈ K_caps → ∃ a ∈ r₆.surface.sites.surface, ∃ t : ℝ,
        |t| < ρ ∧ y = r₆.surface.chart (a, (t : ℂ)))
    (D_orig : r₆.surface.sites.sites → ambientSelfMap)
    (hD_dif : ∀ p, DiffeoOn (D_orig p) (zeroSlice closedUnitDisk))
    (hD_germ : ∀ p, SameBoundaryGerm (D_orig p) (r₆.surface.outgoingBoundary (p, fac)).chart)
    (hD_in_Ubox : ∀ p, D_orig p '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_box)
    (hD_disj_surf : ∀ p, Disjoint (D_orig p '' zeroSlice (ball (0 : ℂ) 1)) r₆.surface.image)
    (hD_disj_K : ∀ p, Disjoint (Φ '' (D_orig p '' zeroSlice (ball (0 : ℂ) 1))) K_caps)
    (hD_pw : Pairwise fun p₁ p₂ : r₆.surface.sites.sites =>
      Disjoint (D_orig p₁ '' zeroSlice closedUnitDisk) (D_orig p₂ '' zeroSlice closedUnitDisk))
    (hD_avoid_caps : ∀ (p q : r₆.surface.sites.sites),
      (fac = .second ∨ p ≠ q) →
      Disjoint (D_orig p '' zeroSlice (ball (0 : ℂ) 1)) (r₆.cap q.1).interiorImage)
    (hD_self_cap : ∀ p : r₆.surface.sites.sites, fac = .first →
      (r₆.cap p.1).interiorImage ⊆ D_orig p '' zeroSlice closedUnitDisk) :
    UniDualStage6AvoidSpec (K := K) r₆ h₆ W U_box Φ K_caps := by
  classical
  let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
  let _instO : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
  obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r₆.surface.sites
  obtain ⟨e_r, U_surf, ρ_tube, V_supp, _, he_dif, he_eq, _, hU_sub, hρt_pos, htube_sub,
    hVsupp_open, hBout_Vsupp, _, hVsupp_im⟩ :=
    p1bStep3_sub1E_stage6_realNormal_nbhd r₆ hWo hr₆_W
  -- Note: `V_supp` from `p1bStep3_sub1E_stage6_realNormal_nbhd` covers `B_out`, AND we also need
  -- `r₆.surface.image` covered by a `w.im = 0` neighborhood for ALL `r₆.support`!
  -- Split each `(r₆.cap p.1).image` into compact inner `K_cap_in p` (disjoint from `r₆.surface.image`) + collar (`w.im = 0`)!
  have hCap_split : ∀ p : r₆.surface.sites.sites,
      ∃ K_c : Set complexTwoSpace, IsCompact K_c ∧ Disjoint K_c r₆.surface.image ∧
        ∀ y ∈ (r₆.cap p.1).interiorImage, y ∉ K_c →
          y ∈ e_r '' (U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2)) ∧ (e_r.symm y).2.im = 0 := by
    intro p
    obtain ⟨V_g, hVg_open, hatt_Vg, hVg_eq⟩ := _root_.mem_nhdsSet_iff_exists.mp (r₆.boundaryMatches rfl p)
    obtain ⟨δ_g, hδg_pos, hδg_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVg_open hatt_Vg
    let δ : ℝ := min (δ_g / 2) (min (ρ_tube / 4) (1 / 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    let K_c : Set complexTwoSpace :=
      (r₆.cap p.1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - δ) ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hnoSites : (r₆.cap p.1).sites.sites = ∅ := r₆.capsHaveNoSites rfl p.1 p.2
    have hpd_all : ∀ z : ℂ, ‖z‖ ≤ 1 → z ∈ (r₆.cap p.1).sites.puncturedDisk := fun z hz =>
      ⟨mem_closedUnitDisk_iff.mpr hz, by
        rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]
        intro q hq; rw [hnoSites] at hq; exact hq.elim⟩
    have hKc_sub_int : K_c ⊆ (r₆.cap p.1).interiorImage := by
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
      refine ⟨⟨(r₆.cap p.1).sites.planeInclusion z,
        (r₆.cap p.1).sites.plane_mem_surface (hpd_all z hz_lt1.le), rfl⟩, ?_⟩
      rintro ⟨u, hu, hEq⟩
      obtain ⟨hu1, hu2⟩ := attachingCircle_iff.mp hu
      have hEq' : (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion u.1) =
          (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion z) := by
        have h0 : (r₆.cap p.1).chart ((r₆.cap p.1).sites.planeInclusion u.1, u.2) =
            (r₆.cap p.1).chart ((r₆.cap p.1).sites.planeInclusion z, 0) := hEq
        rwa [hu2] at h0
      have hpl := (r₆.cap p.1).embeddingOn_parametrization.injOn
        ((r₆.cap p.1).sites.plane_mem_surface (hpd_all u.1 hu1.le))
        ((r₆.cap p.1).sites.plane_mem_surface (hpd_all z hz_lt1.le)) hEq'
      have hz_eq := (r₆.cap p.1).sites.diffeoOn_planeInclusion.injOn
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart (hpd_all u.1 hu1.le))
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart (hpd_all z hz_lt1.le)) hpl
      rw [← hz_eq] at hz_lt1; linarith
    have hKc_cpt : IsCompact K_c :=
      ((isCompact_closedBall (0 : ℂ) (1 - δ)).prod isCompact_singleton).image_of_continuousOn
        ((r₆.cap p.1).diffeoOn.cont.comp ((r₆.cap p.1).sites.thickenedBase_diffeoOn.cont.mono
          fun ⟨z, w⟩ ⟨hz, hw⟩ => ⟨hpd_all z ((mem_closedBall_zero_iff.mp hz).trans (by linarith)), hw⟩)
          (fun ⟨z, w⟩ ⟨hz, hw⟩ => ⟨(r₆.cap p.1).sites.plane_mem_surface
            (hpd_all z ((mem_closedBall_zero_iff.mp hz).trans (by linarith))), hw⟩))
    refine ⟨K_c, hKc_cpt, (r₆.disjointFromSurface rfl p.1 p.2).symm.mono_left hKc_sub_int, fun y hy hy_nK => ?_⟩
    have hy_img : y ∈ (r₆.cap p.1).image := hy.1
    rcases hy_img with ⟨a, ha, rfl⟩
    rcases (r₆.cap p.1).sites.mem_surface_iff.mp ha with ⟨z, hz_pd, rfl⟩ | ⟨q, hq, _, _, _⟩
    · have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz_pd.1
      have hz_gt : 1 - δ < ‖z‖ := by
        by_contra hle; push Not at hle
        exact hy_nK ⟨(z, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, rfl⟩
      have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
      have hz_Vg : (z, (0 : ℂ)) ∈ V_g := hδg_thick (Metric.mem_thickening_iff.mpr
        ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
            rw [sub_smul, one_smul, scale_radialDirection]
          rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
          have : δ ≤ δ_g / 2 := min_le_left _ _; linarith⟩)
      have hEq_ch : (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion z) =
          r₆.surface.chart (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
            ((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) := by
        have h0 : (r₆.cap p.1).attachingBoundary.chart (z, 0) =
            (r₆.surface.outgoingBoundary (p, .first)).chart (z, 0) := hVg_eq hz_Vg
        rw [FramedSurface.outgoingBoundary_eq] at h0
        dsimp only [Function.comp_apply] at h0
        rw [HandleSites.outletChart_base] at h0
        exact h0
      have hgen_mem : r₆.surface.sites.generatingCircle p.1 .first (radialDirection z) ∈ r₆.surface.sites.surface :=
        (r₆.surface.sites.axisCircles_subset_interior
          (r₆.surface.sites.generatingCircle_axisCircles p.2 .first _)).1
      have ht_lt : ‖((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ < ρ_tube / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, TorusFactor.signedDistance, id_eq, abs_of_nonneg (by linarith)]
        have : δ ≤ ρ_tube / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
      have hpt_src : (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
          ((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) ∈ e_r.source :=
        (htube_sub ⟨hU_sub hgen_mem, mem_ball_zero_iff.mpr (by linarith)⟩).1
      have hEq_e : (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion z) =
          e_r (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
            ((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) := hEq_ch.trans (congrFun he_eq _).symm
      refine ⟨⟨_, ⟨hU_sub hgen_mem, mem_ball_zero_iff.mpr ht_lt⟩, hEq_e.symm⟩, ?_⟩
      rw [hEq_e, e_r.left_inv hpt_src]; simp
    · rw [hnoSites] at hq; exact hq.elim
  choose K_cap_in hKcap_cpt hKcap_disj hKcap_prop using hCap_split
  let K_caps_all : Set complexTwoSpace := ⋃ p : r₆.surface.sites.sites, K_cap_in p
  have hKcaps_cpt : IsCompact K_caps_all := isCompact_iUnion hKcap_cpt
  have hKcaps_disj_surf : Disjoint K_caps_all r₆.surface.image := disjoint_iUnion_left.mpr hKcap_disj
  obtain ⟨ρ_sep_caps, hρsc_pos, hSep_caps⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₆.surface hWo (r₆.body.trans hr₆_W) hKcaps_cpt hKcaps_disj_surf
  -- Also separate `r₆.surface.image` from `K_caps` using `hK_real` near `B_out` and `hK_rest` away from `B_out`!
  choose V_o hVo_open hBout_Vo hVo_real using fun o => hK_real o ρ_tube hρt_pos
  let V_real : Set complexTwoSpace := ⋃ o : r₆.Outlet, V_o o
  have hVreal_open : IsOpen V_real := isOpen_iUnion hVo_open
  have hBout_Vreal : (⋃ o : r₆.Outlet, (r₆.outletCircle o).support) ⊆ V_real :=
    iUnion_subset fun o => (hBout_Vo o).trans (subset_iUnion V_o o)
  have hVreal_K_im : ∀ y ∈ V_real, Φ y ∈ K_caps → (e_r.symm y).2.im = 0 := by
    intro y hy hK
    rcases mem_iUnion.mp hy with ⟨o, ho⟩
    obtain ⟨a, ha, t, ht_lt, hEq⟩ := hVo_real o y ho hK
    have hsrc : (a, (t : ℂ)) ∈ e_r.source := (htube_sub ⟨hU_sub ha, by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ht_lt⟩).1
    rw [hEq, ← congrFun he_eq, e_r.left_inv hsrc]; simp
  let O_surf_K : Set complexTwoSpace := V_real ∪ (W ∩ Φ ⁻¹' K_capsᶜ)
  have hOsurfK_open : IsOpen O_surf_K :=
    hVreal_open.union (hΦ_cd.continuousOn.isOpen_inter_preimage hWo hK_cl.isOpen_compl)
  have hSurf_OsurfK : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ O_surf_K := by
    rintro _ ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    by_cases hB : r₆.surface.chart (a, 0) ∈ ⋃ o : r₆.Outlet, (r₆.outletCircle o).support
    · exact Or.inl (hBout_Vreal hB)
    · refine Or.inr ⟨hr₆_W (r₆.body ⟨a, ha, rfl⟩), fun hK =>
        Set.disjoint_left.mp hK_rest ⟨r₆.surface.chart (a, 0), ⟨r₆.body ⟨a, ha, rfl⟩, hB⟩, rfl⟩ hK⟩
  obtain ⟨ρ_sep_K, hρsK_pos, hSep_K⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (r₆.body.trans hr₆_W)
      r₆.surface.sites.isCompact_surface Subset.rfl hOsurfK_open hSurf_OsurfK
  -- Pick `r₀ > max (1 - η₀ / 4) (15 / 16)` and `δ_buf` so `7/8 < r₀ - δ_buf` and `1 - η₀ < r₀ - δ_buf`!
  let r₀ : ℝ := max (1 - η₀ / 4) (15 / 16)
  have hr₀_78 : 7 / 8 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr₀_pos : 0 < r₀ := by linarith
  have hr₀_lt1 : r₀ < 1 := max_lt (by linarith) (by norm_num)
  let δ_buf : ℝ := min (η₀ / 8) (1 / 32)
  have hδbuf_pos : 0 < δ_buf := lt_min (by positivity) (by norm_num)
  have hbuf_78 : 7 / 8 < r₀ - δ_buf := by
    have h1 : 15 / 16 ≤ r₀ := le_max_right _ _
    have h2 : δ_buf ≤ 1 / 32 := min_le_right _ _; linarith
  have hbuf_η : 1 - η₀ < r₀ - δ_buf := by
    have h1 : 1 - η₀ / 4 ≤ r₀ := le_max_left _ _
    have h2 : δ_buf ≤ η₀ / 8 := min_le_left _ _; linarith
  have hmem_pd : ∀ z : ℂ, r₀ - δ_buf ≤ ‖z‖ → ‖z‖ ≤ 1 → z ∈ r₆.surface.sites.puncturedDisk := by
    intro z hlo hhi
    refine ⟨mem_closedUnitDisk_iff.mpr hhi, fun hmem => ?_⟩
    rcases mem_iUnion₂.mp hmem with ⟨p, hp, u, hu, hzu⟩
    have hdist : ‖z - p.center‖ < p.radius := by
      rw [← hzu]; change ‖(p.center + p.radius • u) - p.center‖ < p.radius
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.radius_pos.le]
      nlinarith [mem_ball_zero_iff.mp hu, p.radius_pos]
    have htri : ‖z‖ ≤ ‖z - p.center‖ + ‖p.center‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - p.center) p.center
    linarith [hη₀_sites p hp, p.radius_pos]
  -- Outer collar compact annulus `{r₀ - δ_buf ≤ ‖z‖ ≤ 1}` avoids `r₆.capInteriors` and `Φ⁻¹(K_caps)`!
  let A_buf_surf : Set r₆.surface.sites.ambientSurface :=
    r₆.surface.sites.planeInclusion '' {z : ℂ | r₀ - δ_buf ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hAbuf_cpt : IsCompact A_buf_surf := by
    have hcl : IsCompact {z : ℂ | r₀ - δ_buf ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1)
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
    exact hcl.image_of_continuousOn
      (r₆.surface.sites.diffeoOn_planeInclusion.cont.mono (by
      exact fun z hz =>
        r₆.surface.sites.puncturedDisk_subset_chart (hmem_pd z hz.1 hz.2)))
  have hAbuf_sub : A_buf_surf ⊆ r₆.surface.sites.surface := by
    rintro _ ⟨z, hz, rfl⟩; exact r₆.surface.sites.plane_mem_surface (hmem_pd z hz.1 hz.2)
  have hAbuf_disj_handles : ∀ z : ℂ, r₀ - δ_buf ≤ ‖z‖ → ‖z‖ ≤ 1 →
      r₆.surface.sites.planeInclusion z ∉ r₆.surface.sites.handles := by
    intro z hlo hhi hmem
    rcases mem_iUnion₂.mp hmem with ⟨p, hp, t, ht, hEq⟩
    obtain ⟨u, hu_c, hzu, -⟩ := r₆.surface.sites.exists_circle_coordinates hp (hmem_pd z hlo hhi).2 ht hEq.symm
    have hdist : ‖z - p.center‖ = p.radius := by
      rw [hzu]; change ‖(p.center + p.radius • u) - p.center‖ = p.radius
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.radius_pos.le, mem_unitCircleSet.mp hu_c, mul_one]
    have htri : ‖z‖ ≤ ‖z - p.center‖ + ‖p.center‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - p.center) p.center
    linarith [hη₀_sites p hp, p.radius_pos]
  let K_caps_cl : Set complexTwoSpace := ⋃ p : r₆.surface.sites.sites, (r₆.cap p.1).image
  have hKcapscl_cl : IsClosed K_caps_cl :=
    (isCompact_iUnion fun p : r₆.surface.sites.sites => (r₆.cap p.1).isCompact_image).isClosed
  have hAbuf_open_avoid : r₆.surface.chart '' (A_buf_surf ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
      (W ∩ Φ ⁻¹' K_capsᶜ) \ K_caps_cl := by
    rintro _ ⟨⟨_, w⟩, ⟨⟨z, ⟨hlo, hhi⟩, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_pd := hmem_pd z hlo hhi
    have hnot_Bout : r₆.surface.chart (r₆.surface.sites.planeInclusion z, 0) ∉
        ⋃ o : r₆.Outlet, (r₆.outletCircle o).support := by
      intro hmem; rcases mem_iUnion.mp hmem with ⟨o, ho⟩
      rw [TowerStage.outletCircle, FramedCircle.image_eq_range_circle] at ho
      rcases ho with ⟨θ, hθ⟩
      rw [FramedSurface.circle_outgoingBoundary] at hθ
      have hpl := r₆.surface.embeddingOn_parametrization.injOn
        (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o.1.1.2 o.1.2 θ)).1
        (r₆.surface.sites.plane_mem_surface hz_pd) hθ
      exact hAbuf_disj_handles z hlo hhi (hpl ▸ mem_iUnion₂.mpr
        ⟨o.1.1.1, o.1.1.2, _, axes_subset_puncturedTorus (coordinateCircle_axes o.1.2 θ), rfl⟩)
    refine ⟨⟨hr₆_W (r₆.body ⟨_, r₆.surface.sites.plane_mem_surface hz_pd, rfl⟩), fun hK =>
      Set.disjoint_left.mp hK_rest ⟨_, ⟨r₆.body ⟨_, r₆.surface.sites.plane_mem_surface hz_pd, rfl⟩, hnot_Bout⟩, rfl⟩ hK⟩,
      fun hcap => ?_⟩
    rcases mem_iUnion.mp hcap with ⟨p, hp⟩
    rw [(r₆.cap p.1).image_eq_interior_union_boundary] at hp
    rcases hp with hint | hbdy
    · exact Set.disjoint_left.mp (r₆.disjointFromSurface rfl p.1 p.2)
        ⟨_, r₆.surface.sites.plane_mem_surface hz_pd, rfl⟩ hint
    · rw [(r₆.boundaryMatches rfl p).framedCircle_image_eq, FramedCircle.image_eq_range_circle] at hbdy
      rcases hbdy with ⟨θ, hθ⟩
      rw [FramedSurface.circle_outgoingBoundary] at hθ
      have hpl := r₆.surface.embeddingOn_parametrization.injOn
        (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles p.2 .first θ)).1
        (r₆.surface.sites.plane_mem_surface hz_pd) hθ
      exact hAbuf_disj_handles z hlo hhi (hpl ▸ mem_iUnion₂.mpr
        ⟨p.1, p.2, _, axes_subset_puncturedTorus (coordinateCircle_axes .first θ), rfl⟩)
  obtain ⟨ρ_buf, hρbuf_pos, hρbuf_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (r₆.body.trans hr₆_W)
      hAbuf_cpt hAbuf_sub ((hΦ_cd.continuousOn.isOpen_inter_preimage hWo hK_cl.isOpen_compl).sdiff hKcapscl_cl)
      hAbuf_open_avoid
  -- Compact inner surface slice `surfaceOver (closedDisk r₂)` lies inside `U_box`!
  let r₂ : ℝ := (r₀ + 2) / 3
  have hr₂_lt1 : r₂ < 1 := by dsimp [r₂]; linarith
  let K_s_r2 : Set r₆.surface.sites.ambientSurface := r₆.surface.sites.surfaceOver (closedDisk r₂)
  have hKsr2_cpt : IsCompact K_s_r2 := by
    have hpd_cl : IsClosed r₆.surface.sites.puncturedPlane := r₆.surface.sites.puncturedPlane_closed
    exact ((isCompact_closedBall (0 : ℂ) r₂).inter_right hpd_cl |>.image_of_continuousOn
      (r₆.surface.sites.diffeoOn_planeInclusion.cont.mono (by
      exact fun z hz =>
        r₆.surface.sites.puncturedPlane_subset_chart hz.2))).union r₆.surface.sites.isCompact_handles
  have hKsr2_sub : K_s_r2 ⊆ r₆.surface.sites.surface := fun a ha =>
    (r₆.surface.sites.zeroSectionOver_sub hr₂_lt1.le
      (show (a, (0 : ℂ)) ∈ r₆.surface.sites.zeroSectionOver (closedDisk r₂) from ⟨ha, rfl⟩)).1
  have hKsr2_Ubox : r₆.surface.chart '' (K_s_r2 ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ U_box := by
    rintro _ ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine hUbox_sub (Or.inl ⟨⟨a, hKsr2_sub ha, rfl⟩, ?_⟩)
    rintro ⟨u, hu, hEq⟩
    obtain ⟨hu1, hu2⟩ := attachingCircle_iff.mp hu
    have hu_pd := hmem_pd u.1 (by linarith) hu1.le
    have hEq' : r₆.surface.parametrization (r₆.surface.sites.planeInclusion u.1) =
        r₆.surface.parametrization a := by
      have h0 : r₆.surface.chart (r₆.surface.sites.planeInclusion u.1, u.2) = r₆.surface.chart (a, 0) := hEq
      rwa [hu2] at h0
    have hpl := r₆.surface.embeddingOn_parametrization.injOn
      (r₆.surface.sites.plane_mem_surface hu_pd) (hKsr2_sub ha) hEq'
    rw [← hpl] at ha
    rcases ha with ⟨z', ⟨hz', hz'_pp⟩, hz'_eq⟩ | hhand
    · have huz := r₆.surface.sites.diffeoOn_planeInclusion.injOn
        (r₆.surface.sites.puncturedPlane_subset_chart hz'_pp)
        (r₆.surface.sites.puncturedDisk_subset_chart hu_pd) hz'_eq
      have : ‖z'‖ ≤ r₂ := closedDisk_mem.mp hz'
      rw [huz] at this; linarith
    · exact hAbuf_disj_handles u.1 (by linarith) hu1.le hhand
  obtain ⟨ρ_ubox, hρubox_pos, hρubox_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (r₆.body.trans hr₆_W)
      hKsr2_cpt hKsr2_sub hUbox_o hKsr2_Ubox
  -- Prepare pairwise-disjoint open neighborhoods `V_D p` around `D_orig p '' zeroSlice closedUnitDisk`
  -- and small shift bounds `s_D p` for each site `p`!
  let K_D : r₆.surface.sites.sites → Set complexTwoSpace := fun p => D_orig p '' zeroSlice closedUnitDisk
  have hKD_cpt : ∀ p, IsCompact (K_D p) := fun p =>
    (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn (hD_dif p).cont
  let A_buf_img : Set complexTwoSpace := r₆.surface.chart '' (A_buf_surf ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hAbuf_img_cpt : IsCompact A_buf_img :=
    (hAbuf_cpt.prod isCompact_singleton).image_of_continuousOn
      (r₆.surface.diffeoOn.cont.mono fun x hx => ⟨hAbuf_sub hx.1, hx.2⟩)
  have hKD_disj_Abuf : ∀ p, Disjoint (K_D p) A_buf_img := by
    intro p; rw [Set.disjoint_left]
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ ⟨⟨_, w'⟩, ⟨⟨z', ⟨hlo, hhi⟩, rfl⟩, hw'⟩, hEq⟩
    have hw0 : w = 0 := hw; subst hw0
    have hw0' : w' = 0 := hw'; subst hw0'
    rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hz) with hlt | heq
    · exact Set.disjoint_left.mp (hD_disj_surf p)
        ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩
        ⟨_, r₆.surface.sites.plane_mem_surface (hmem_pd z' hlo hhi), hEq⟩
    · have hac : (z, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨heq, rfl⟩
      have hge := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (hD_germ p) (z, 0) hac)
      rw [hge] at hEq
      have hmem_out : r₆.surface.chart (r₆.surface.sites.planeInclusion z', 0) ∈
          (r₆.surface.outgoingBoundary (p, fac)).support := ⟨(z, 0), hac, hEq.symm⟩
      rw [FramedCircle.image_eq_range_circle] at hmem_out
      rcases hmem_out with ⟨θ, hθ⟩
      rw [FramedSurface.circle_outgoingBoundary] at hθ
      have hpl := r₆.surface.embeddingOn_parametrization.injOn
        (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles p.2 fac θ)).1
        (r₆.surface.sites.plane_mem_surface (hmem_pd z' hlo hhi)) hθ
      exact hAbuf_disj_handles z' hlo hhi (hpl ▸ mem_iUnion₂.mpr
        ⟨p.1, p.2, _, axes_subset_puncturedTorus (coordinateCircle_axes fac θ), rfl⟩)
  obtain ⟨V_D, hVD_open, hKD_VD, hVD_disj_Abuf, hVD_pw⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hAbuf_img_cpt.isClosed K_D hKD_disj_Abuf
      (fun p₁ p₂ hne => by rw [(hKD_cpt p₁).isClosed.closure_eq]; exact hD_pw hne)
  choose W_D hWD_open hKD_WD hWD_cl_cpt hWD_cl_sub using fun p : r₆.surface.sites.sites =>
    p1bStep3_compact_sub_open_closure (hKD_cpt p) (hVD_open p) (hKD_VD p)
  have hWD_cl_disj_Abuf : Disjoint (⋃ p : r₆.surface.sites.sites, closure (W_D p)) A_buf_img :=
    disjoint_iUnion_left.mpr fun p => (hVD_disj_Abuf p).mono_left (hWD_cl_sub p)
  obtain ⟨ρ_buf_D, hρbufD_pos, hρbufD_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (r₆.body.trans hr₆_W)
      hAbuf_cpt hAbuf_sub (isCompact_iUnion hWD_cl_cpt).isClosed.isOpen_compl
      (Set.disjoint_right.mp hWD_cl_disj_Abuf)
  have hSite_shift : ∀ p : r₆.surface.sites.sites, ∃ s_p : ℝ, 0 < s_p ∧
      ∀ s : ℝ, 0 < s → s < s_p →
        let D_s : ambientSelfMap := fun q => D_orig p (q.1, q.2 + Complex.I * (s : ℂ))
        DiffeoOn D_s (zeroSlice closedUnitDisk) ∧
        SameBoundaryGerm D_s (fun q => (r₆.surface.outgoingBoundary (p, fac)).chart (q.1, q.2 + Complex.I * (s : ℂ))) ∧
        D_s '' zeroSlice closedUnitDisk ⊆ W_D p ∧
        D_s '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_box ∧
        Disjoint (D_s '' zeroSlice (ball (0 : ℂ) 1)) r₆.support ∧
        Disjoint (Φ '' (D_s '' zeroSlice (ball (0 : ℂ) 1))) K_caps ∧
        Disjoint (D_s '' zeroSlice (ball (0 : ℂ) 1))
          (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({Complex.I * (s : ℂ)} : Set ℂ))) := by
    intro p
    obtain ⟨O_p0, hOp0_open, hKp_Op0, hOp0_emb⟩ := (hD_dif p).embeddingOn.extends_to_open
      (isCompact_closedUnitDisk.prod isCompact_singleton)
    let O_p : Set complexTwoSpace := {x ∈ O_p0 | LocalDiffeoAt (D_orig p) x}
    have hOp_open : IsOpen O_p := by
      rw [isOpen_iff_mem_nhds]; intro x hx
      filter_upwards [hOp0_open.mem_nhds hx.1, hx.2.near] with y hy hld; exact ⟨hy, hld⟩
    have hOp_inj : InjOn (D_orig p) O_p := hOp0_emb.injOn.mono fun _ h => h.1
    have hDp_cont : ContinuousOn (D_orig p) O_p := fun x hx => hx.2.smoothAt.continuousAt.continuousWithinAt
    have hKp_WD : zeroSlice closedUnitDisk ⊆ O_p ∩ D_orig p ⁻¹' W_D p := fun x hx =>
      ⟨⟨hKp_Op0 hx, (hD_dif p).localDiffeoAt x hx⟩, hKD_WD p ⟨x, hx, rfl⟩⟩
    obtain ⟨ε_op, hεop_pos, hεop_thick⟩ := (isCompact_closedUnitDisk.prod isCompact_singleton).exists_thickening_subset_open
      (hDp_cont.isOpen_inter_preimage hOp_open (hWD_open p)) hKp_WD
    obtain ⟨V_gp, hVgp_open, hatt_Vgp, hVgp_eq⟩ := _root_.mem_nhdsSet_iff_exists.mp (hD_germ p)
    obtain ⟨ε_gp, hεgp_pos, hεgp_thick⟩ :=
      isCompact_attachingCircle.exists_thickening_subset_open hVgp_open hatt_Vgp
    let δ_p : ℝ := min (ε_gp / 4) (min (ρ_tube / 4) (min (ρ_sep_caps / 2) (min (ρ_sep_K / 2) (min (ρ_ubox / 2) (1 / 4)))))
    have hδp_pos : 0 < δ_p :=
      lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
        (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))))
    -- On `‖z‖ ≤ 1 - δ_p`, `D_orig p (z, 0)` lies in `U_box \ (r₆.surface.image ∪ Φ⁻¹(K_caps) ∪ other caps)`.
    let K_other_caps : Set complexTwoSpace :=
      ⋃ q ∈ {q : r₆.surface.sites.sites | fac = .second ∨ p ≠ q}, (r₆.cap q.1).image
    have hKoc_cl : IsClosed K_other_caps :=
      ((Set.toFinite _).isCompact_biUnion fun q _ => (r₆.cap q.1).isCompact_image).isClosed
    let U_in_p : Set complexTwoSpace :=
      (U_box ∩ Φ ⁻¹' K_capsᶜ) \ (r₆.surface.image ∪ K_other_caps)
    have hUinp_open : IsOpen U_in_p :=
      ((hΦ_cd.continuousOn.mono hUbox_W).isOpen_inter_preimage hUbox_o hK_cl.isOpen_compl).sdiff
        (r₆.surface.isCompact_image.isClosed.union hKoc_cl)
    let K_dom_p : Set complexTwoSpace := closedBall (0 : ℂ) (1 - δ_p) ×ˢ ({(0 : ℂ)} : Set ℂ)
    have hKdomp_sub : K_dom_p ⊆ O_p ∩ D_orig p ⁻¹' U_in_p := fun ⟨z, w⟩ ⟨hz, hw⟩ => by
      have hw0 : w = 0 := hw; subst hw0
      have hlt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
      have hmem_ball : D_orig p (z, 0) ∈ D_orig p '' zeroSlice (ball (0 : ℂ) 1) :=
        ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt1, rfl⟩, rfl⟩
      refine ⟨⟨hKp_Op0 ⟨mem_closedUnitDisk_iff.mpr hlt1.le, rfl⟩,
        (hD_dif p).localDiffeoAt _ ⟨mem_closedUnitDisk_iff.mpr hlt1.le, rfl⟩⟩,
        ⟨hD_in_Ubox p hmem_ball, fun hK => Set.disjoint_left.mp (hD_disj_K p) ⟨_, hmem_ball, rfl⟩ hK⟩, ?_⟩
      rintro (hsurf | hcap)
      · exact Set.disjoint_left.mp (hD_disj_surf p) hmem_ball hsurf
      · rcases mem_iUnion₂.mp hcap with ⟨q, hq_cond, hq_img⟩
        rw [(r₆.cap q.1).image_eq_interior_union_boundary] at hq_img
        rcases hq_img with hq_int | hq_bdy
        · exact Set.disjoint_left.mp (hD_avoid_caps p q hq_cond) hmem_ball hq_int
        · rw [(r₆.boundaryMatches rfl q).framedCircle_image_eq] at hq_bdy
          exact Set.disjoint_left.mp (hD_disj_surf p) hmem_ball
            ((r₆.surface.outgoingBoundary_subset_interior (q, .first) hq_bdy).1)
    obtain ⟨ε_inp, hεinp_pos, hεinp_thick⟩ :=
      ((isCompact_closedBall (0 : ℂ) (1 - δ_p)).prod isCompact_singleton).exists_thickening_subset_open
        (hDp_cont.isOpen_inter_preimage hOp_open hUinp_open) hKdomp_sub
    -- Separate compact image `D_orig p '' (closedBall 0 (1 - δ_p) ×ˢ closedBall 0 (ε_inp / 2))` from `r₆.surface.image` tube!
    let K_img_p : Set complexTwoSpace :=
      D_orig p '' (closedBall (0 : ℂ) (1 - δ_p) ×ˢ closedBall (0 : ℂ) (ε_inp / 2))
    have hKimgp_sub_thick : closedBall (0 : ℂ) (1 - δ_p) ×ˢ closedBall (0 : ℂ) (ε_inp / 2) ⊆
        Metric.thickening ε_inp K_dom_p := fun ⟨z, w⟩ ⟨hz, hw⟩ =>
      Metric.mem_thickening_iff.mpr ⟨(z, 0), ⟨hz, rfl⟩, by
        rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
        exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) (by linarith)⟩
    have hKimgp_cpt : IsCompact K_img_p :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
        (hDp_cont.mono (hKimgp_sub_thick.trans (hεinp_thick.trans inter_subset_left)))
    have hKimgp_disj_surf : Disjoint K_img_p r₆.surface.image := by
      rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hs
      exact (hεinp_thick (hKimgp_sub_thick hx)).2.2 (Or.inl hs)
    obtain ⟨ρ_surf_p, hρsp_pos, hSep_surf_p⟩ :=
      p1bStep3_oai_compact_disj_surfaceTube r₆.surface hWo (r₆.body.trans hr₆_W) hKimgp_cpt hKimgp_disj_surf
    let s_p : ℝ := min (ε_op / 2) (min (ε_gp / 4) (min (ε_inp / 2) (min ρ_surf_p (min (ρ_tube / 4)
      (min (ρ_sep_caps / 2) (min (ρ_sep_K / 2) (ρ_ubox / 2)))))))
    have hsp_pos : 0 < s_p :=
      lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min hρsp_pos
        (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))
    refine ⟨s_p, hsp_pos, fun s hs0 hs_lt => ?_⟩
    have hs_op : s < ε_op / 2 := lt_of_lt_of_le hs_lt (min_le_left _ _)
    have hs_gp : s < ε_gp / 4 := lt_of_lt_of_le hs_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hs_inp : s < ε_inp / 2 := lt_of_lt_of_le hs_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hs_sp : s < ρ_surf_p := lt_of_lt_of_le hs_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hs_tube : s < ρ_tube / 4 := lt_of_lt_of_le hs_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hs_sc : s < ρ_sep_caps / 2 := lt_of_lt_of_le hs_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    have hs_sK : s < ρ_sep_K / 2 := lt_of_lt_of_le hs_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
    have hs_ub : s < ρ_ubox / 2 := lt_of_lt_of_le hs_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
    let D_s : ambientSelfMap := fun q => D_orig p (q.1, q.2 + Complex.I * (s : ℂ))
    have hnorm_is : ‖Complex.I * (s : ℂ)‖ = s := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have hsh_sub_Op : ∀ z : ℂ, ‖z‖ ≤ 1 → (z, Complex.I * (s : ℂ)) ∈ O_p ∧ D_orig p (z, Complex.I * (s : ℂ)) ∈ W_D p := fun z hz =>
      hεop_thick (Metric.mem_thickening_iff.mpr ⟨(z, 0), ⟨mem_closedUnitDisk_iff.mpr hz, rfl⟩, by
        rw [Prod.dist_eq, dist_self, dist_zero_right, hnorm_is, max_eq_right hs0.le]; linarith⟩)
    have hDs_dif : DiffeoOn D_s (zeroSlice closedUnitDisk) := by
      refine ⟨fun ⟨z, w⟩ ⟨hz, hw⟩ => ?_, fun ⟨z₁, w₁⟩ ⟨hz₁, hw₁⟩ ⟨z₂, w₂⟩ ⟨hz₂, hw₂⟩ hEq => ?_⟩
      · have hw0 : w = 0 := hw; subst hw0
        have htr : LocalDiffeoAt (fun q : complexTwoSpace => (q.1, q.2 + Complex.I * (s : ℂ))) (z, 0) :=
          (show InverseGerms (fun q : complexTwoSpace => (q.1, q.2 + Complex.I * (s : ℂ)))
              (fun q : complexTwoSpace => (q.1, q.2 - Complex.I * (s : ℂ))) (z, 0) from
            ⟨⟨by fun_prop, by fun_prop, Eventually.of_forall fun q => by simp⟩,
             Eventually.of_forall fun q => by simp⟩).localDiffeoAt
        exact htr.join (by simpa [zero_add] using (hsh_sub_Op z (mem_closedUnitDisk_iff.mp hz)).1.2)
      · have hw1 : w₁ = 0 := hw₁; subst hw1
        have hw2 : w₂ = 0 := hw₂; subst hw2
        have h1 := hOp_inj (hsh_sub_Op z₁ (mem_closedUnitDisk_iff.mp hz₁)).1
          (hsh_sub_Op z₂ (mem_closedUnitDisk_iff.mp hz₂)).1 (by simpa [D_s] using hEq)
        exact Prod.ext (Prod.mk.inj h1).1 rfl
    have hDs_germ : SameBoundaryGerm D_s
        (fun q => (r₆.surface.outgoingBoundary (p, fac)).chart (q.1, q.2 + Complex.I * (s : ℂ))) := by
      apply eventually_nhdsSet_iff_forall.mpr
      rintro _ ⟨x, rfl⟩
      have hmem : (x.val, Complex.I * (s : ℂ)) ∈ V_gp := hεgp_thick (Metric.mem_thickening_iff.mpr
        ⟨(x.val, 0), attachingCircle_iff.mpr ⟨unitSphere.unit _, rfl⟩, by
          rw [Prod.dist_eq, dist_self, dist_zero_right, hnorm_is, max_eq_right hs0.le]; linarith⟩)
      have hnhd : (fun q : complexTwoSpace => (q.1, q.2 + Complex.I * (s : ℂ))) ⁻¹' V_gp ∈ 𝓝 (circleInPlane x) :=
        (hVgp_open.preimage (continuous_fst.prodMk (continuous_snd.add continuous_const))).mem_nhds
          (by simpa [circleInPlane] using hmem)
      filter_upwards [hnhd] with q hq
      exact hVgp_eq hq
    have hCol_out : ∀ z : ℂ, 1 - δ_p < ‖z‖ → ‖z‖ < 1 →
        let a_t := r₆.surface.sites.torusInclusion p.1 (fac.coordinateCircle (radialDirection z))
        let w_t := toComplex (fac.signedDistance (1 - ‖z‖)) s
        D_s (z, 0) = r₆.surface.chart (a_t, w_t) ∧
        a_t ∈ K_s_r2 ∧ ‖w_t‖ ≤ 2 * min (min (ρ_sep_caps / 2) (ρ_sep_K / 2)) (min (ρ_ubox / 2) (ρ_tube / 4)) ∧
        w_t.re ≠ 0 ∧ w_t.im = s := by
      intro z hlo hlt a_t w_t
      have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
      have hdist1 : dist z (radialDirection z).val = |‖z‖ - 1| := by
        rw [dist_eq_norm]
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, scale_radialDirection]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
      have hmem_Vgp : (z, Complex.I * (s : ℂ)) ∈ V_gp := hεgp_thick (Metric.mem_thickening_iff.mpr
        ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
          rw [Prod.dist_eq, hdist1, dist_zero_right, hnorm_is, abs_of_nonpos (by linarith)]
          have hδ_gp : δ_p ≤ ε_gp / 4 := min_le_left _ _
          exact max_lt (by linarith) (by linarith)⟩)
      have hEq_d : D_s (z, 0) = r₆.surface.chart (a_t, w_t) := by
        change D_orig p (z, 0 + Complex.I * (s : ℂ)) = _
        rw [zero_add, hVgp_eq hmem_Vgp, FramedSurface.outgoingBoundary_eq, hUntwisted p]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq,
          TorusFactor.outletCoordinates, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, Prod.map_apply,
          circleParam_zero]
        congr 1; apply Prod.ext
        · rfl
        · apply Complex.ext <;> simp [w_t, toComplex]
      have ha_mem : a_t ∈ K_s_r2 := Or.inr (mem_iUnion₂.mpr
        ⟨p.1, p.2, _, axes_subset_puncturedTorus (coordinateCircle_axes fac _), rfl⟩)
      have hwt_sq : ‖w_t‖ ^ 2 = (1 - ‖z‖) ^ 2 + s ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        cases fac <;> simp [w_t, TorusFactor.signedDistance, toComplex] <;> ring
      have hwt_le : ‖w_t‖ ≤ (1 - ‖z‖) + s := by nlinarith [norm_nonneg w_t, hs0]
      have hδ_tube : δ_p ≤ ρ_tube / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_sc : δ_p ≤ ρ_sep_caps / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hδ_sK : δ_p ≤ ρ_sep_K / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hδ_ub : δ_p ≤ ρ_ubox / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hmin_bd : ‖w_t‖ ≤ 2 * min (min (ρ_sep_caps / 2) (ρ_sep_K / 2)) (min (ρ_ubox / 2) (ρ_tube / 4)) := by
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
          mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
          mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
      refine ⟨hEq_d, ha_mem, hmin_bd, ?_, by simp [w_t, toComplex]⟩
      cases fac <;> simp [w_t, TorusFactor.signedDistance, toComplex] <;> linarith
    refine ⟨hDs_dif, hDs_germ, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      simpa [D_s] using (hsh_sub_Op z (mem_closedUnitDisk_iff.mp hz)).2
    · rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hlt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      change D_s (z, 0) ∈ U_box
      by_cases hle : ‖z‖ ≤ 1 - δ_p
      · change D_orig p (z, 0 + Complex.I * (s : ℂ)) ∈ U_box
        rw [zero_add]
        exact (hεinp_thick (hKimgp_sub_thick (a := (z, Complex.I * (s : ℂ)))
          ⟨mem_closedBall_zero_iff.mpr hle,
            mem_closedBall_zero_iff.mpr (by rw [hnorm_is]; exact hs_inp.le)⟩)).2.1.1
      · obtain ⟨hEq_d, ha_mem, hbd, _, _⟩ := hCol_out z (lt_of_not_ge hle) hlt1
        rw [hEq_d]
        have hle_ub : ‖toComplex (fac.signedDistance (1 - ‖z‖)) s‖ ≤ 2 * ρ_ubox := by
          have := hbd.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num))
          linarith
        exact hρubox_sub ⟨_, ⟨ha_mem, mem_closedBall_zero_iff.mpr hle_ub⟩, rfl⟩
    · rw [Set.disjoint_left]; rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ hr6
      have hw0 : w = 0 := hw; subst hw0
      have hlt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      change D_s (z, 0) ∈ r₆.support at hr6
      by_cases hle : ‖z‖ ≤ 1 - δ_p
      · have hmem_u := (hεinp_thick (hKimgp_sub_thick (a := (z, Complex.I * (s : ℂ)))
          ⟨mem_closedBall_zero_iff.mpr hle,
            mem_closedBall_zero_iff.mpr (by rw [hnorm_is]; exact hs_inp.le)⟩)).2
        change D_orig p (z, 0 + Complex.I * (s : ℂ)) ∈ r₆.support at hr6
        rw [zero_add] at hr6
        rcases hr6 with hsurf | ⟨_, q, hq, hq_int⟩
        · exact hmem_u.2 (Or.inl hsurf)
        · by_cases hcond : fac = .second ∨ p ≠ ⟨q, hq⟩
          · exact hmem_u.2 (Or.inr (mem_iUnion₂.mpr ⟨⟨q, hq⟩, hcond, hq_int.1⟩))
          · push Not at hcond
            have hfac1 : fac = .first := by cases fac; rfl; exact (hcond.1 rfl).elim
            have hqp : p.1 = q := congrArg Subtype.val hcond.2
            have hmem_self : D_orig p (z, Complex.I * (s : ℂ)) ∈ D_orig p '' zeroSlice closedUnitDisk :=
              hD_self_cap p hfac1 (hqp.symm ▸ hq_int)
            rcases hmem_self with ⟨x₀, hx₀, hx₀Eq⟩
            have h1 := hOp_inj (hsh_sub_Op z hlt1.le).1 (hKp_WD hx₀).1 hx₀Eq.symm
            have h2 : Complex.I * (s : ℂ) = 0 := (congrArg Prod.snd h1).trans hx₀.2
            have h3 := congrArg Complex.im h2
            simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, one_mul, Complex.zero_im] at h3
            linarith
      · obtain ⟨hEq_d, ha_mem, hbd, _, him⟩ := hCol_out z (lt_of_not_ge hle) hlt1
        rw [hEq_d] at hr6
        set a_t := r₆.surface.sites.torusInclusion p.1 (fac.coordinateCircle (radialDirection z))
        set w_t := toComplex (fac.signedDistance (1 - ‖z‖)) s
        have hwt_tube : ‖w_t‖ < ρ_tube := by
          have := hbd.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
          linarith
        have hsrc_t : (a_t, w_t) ∈ e_r.source :=
          (htube_sub ⟨hU_sub (hKsr2_sub ha_mem), mem_ball_zero_iff.mpr hwt_tube⟩).1
        rcases hr6 with ⟨a, ha, haEq⟩ | ⟨_, q, hq, hq_int⟩
        · have hsrc_a : (a, (0 : ℂ)) ∈ e_r.source :=
            (htube_sub ⟨hU_sub ha, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hρt_pos)⟩).1
          have heq_p := e_r.injOn hsrc_a hsrc_t (by rw [congrFun he_eq, congrFun he_eq]; exact haEq)
          have h0 := congrArg (fun x : r₆.surface.sites.ambientSurface × ℂ => x.2.im) heq_p
          simp only [Complex.zero_im] at h0; linarith
        · have hnot_Kc : r₆.surface.chart (a_t, w_t) ∉ K_cap_in ⟨q, hq⟩ := fun hmem => by
            have hle_sc : ‖w_t‖ ≤ 2 * ρ_sep_caps := by
              have := hbd.trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num))
              linarith
            exact Set.disjoint_left.mp hSep_caps (mem_iUnion.mpr ⟨⟨q, hq⟩, hmem⟩)
              ⟨(a_t, w_t), ⟨hKsr2_sub ha_mem, mem_closedBall_zero_iff.mpr hle_sc⟩, rfl⟩
          have him0 := (hKcap_prop ⟨q, hq⟩ _ hq_int hnot_Kc).2
          rw [← congrFun he_eq, e_r.left_inv hsrc_t] at him0; linarith
    · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩, rfl⟩ hK
      have hw0 : w = 0 := hw; subst hw0
      have hlt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      change Φ (D_s (z, 0)) ∈ K_caps at hK
      by_cases hle : ‖z‖ ≤ 1 - δ_p
      · change Φ (D_orig p (z, 0 + Complex.I * (s : ℂ))) ∈ K_caps at hK
        rw [zero_add] at hK
        exact (hεinp_thick (hKimgp_sub_thick (a := (z, Complex.I * (s : ℂ)))
          ⟨mem_closedBall_zero_iff.mpr hle,
            mem_closedBall_zero_iff.mpr (by rw [hnorm_is]; exact hs_inp.le)⟩)).2.1.2 hK
      · obtain ⟨hEq_d, ha_mem, hbd, _, him⟩ := hCol_out z (lt_of_not_ge hle) hlt1
        rw [hEq_d] at hK
        set a_t := r₆.surface.sites.torusInclusion p.1 (fac.coordinateCircle (radialDirection z))
        set w_t := toComplex (fac.signedDistance (1 - ‖z‖)) s
        have hle_sK : ‖w_t‖ ≤ 2 * ρ_sep_K := by
          have := hbd.trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num))
          linarith
        have hwt_tube : ‖w_t‖ < ρ_tube := by
          have := hbd.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
          linarith
        have hsrc_t : (a_t, w_t) ∈ e_r.source :=
          (htube_sub ⟨hU_sub (hKsr2_sub ha_mem), mem_ball_zero_iff.mpr hwt_tube⟩).1
        rcases hSep_K ⟨(a_t, w_t), ⟨hKsr2_sub ha_mem, mem_closedBall_zero_iff.mpr hle_sK⟩, rfl⟩ with hVr | ⟨_, hnotK⟩
        · have him0 := hVreal_K_im _ hVr hK
          rw [← congrFun he_eq, e_r.left_inv hsrc_t] at him0; linarith
        · exact hnotK hK
    · rw [Set.disjoint_left]; rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ ⟨⟨a, w'⟩, ⟨ha, hw'⟩, hEq⟩
      have hw0 : w = 0 := hw; subst hw0
      have hws : w' = Complex.I * (s : ℂ) := hw'; subst hws
      have hlt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      change r₆.surface.chart (a, Complex.I * (s : ℂ)) = D_s (z, 0) at hEq
      by_cases hle : ‖z‖ ≤ 1 - δ_p
      · have hmem_K : D_s (z, 0) ∈ K_img_p := ⟨(z, Complex.I * (s : ℂ)),
          ⟨mem_closedBall_zero_iff.mpr hle, mem_closedBall_zero_iff.mpr (by rw [hnorm_is]; exact hs_inp.le)⟩,
          by simp [D_s]⟩
        exact Set.disjoint_left.mp hSep_surf_p hmem_K ⟨(a, Complex.I * (s : ℂ)),
          ⟨ha, mem_closedBall_zero_iff.mpr (by rw [hnorm_is]; linarith)⟩, hEq⟩
      · obtain ⟨hEq_d, ha_mem, hbd, hre_ne, _⟩ := hCol_out z (lt_of_not_ge hle) hlt1
        rw [hEq_d] at hEq
        set a_t := r₆.surface.sites.torusInclusion p.1 (fac.coordinateCircle (radialDirection z))
        set w_t := toComplex (fac.signedDistance (1 - ‖z‖)) s
        have hwt_tube : ‖w_t‖ < ρ_tube := by
          have := hbd.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
          linarith
        have hsrc_a : (a, Complex.I * (s : ℂ)) ∈ e_r.source :=
          (htube_sub ⟨hU_sub ha, mem_ball_zero_iff.mpr (by rw [hnorm_is]; linarith)⟩).1
        have hsrc_t : (a_t, w_t) ∈ e_r.source :=
          (htube_sub ⟨hU_sub (hKsr2_sub ha_mem), mem_ball_zero_iff.mpr hwt_tube⟩).1
        have heq_p := e_r.injOn hsrc_a hsrc_t (by rw [congrFun he_eq, congrFun he_eq]; exact hEq)
        have hre := congrArg (fun x : r₆.surface.sites.ambientSurface × ℂ => x.2.re) heq_p
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, one_mul, sub_self] at hre
        exact hre_ne hre.symm
  choose s_D hsD_pos hsD_prop using hSite_shift
  let S_all : Finset ℝ :=
    insert (ρ_tube / 8) (insert (ρ_buf / 4) (insert (ρ_buf_D / 2) (insert (ρ_ubox / 4)
      (insert (ρ_sep_caps / 2) (insert (ρ_sep_K / 2) (Finset.univ.image s_D))))))
  have hSall_pos : 0 < S_all.min' (Finset.insert_nonempty _ _) := by
    rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_all, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | ⟨p, rfl⟩
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · exact hsD_pos p
  let s : ℝ := (S_all.min' (Finset.insert_nonempty _ _)) / 2
  have hs_pos : 0 < s := half_pos hSall_pos
  have hs_lt_min : s < S_all.min' (Finset.insert_nonempty _ _) := half_lt_self hSall_pos
  have hs_tube : 4 * s < ρ_tube := by
    have : s < ρ_tube / 8 := lt_of_lt_of_le hs_lt_min (Finset.min'_le S_all _ (by simp [S_all])); linarith
  have hs_buf : 4 * s ≤ 2 * ρ_buf := by
    have : s < ρ_buf / 4 := lt_of_lt_of_le hs_lt_min (Finset.min'_le S_all _ (by simp [S_all])); linarith
  have hs_bufD : 2 * s ≤ 2 * ρ_buf_D := by
    have : s < ρ_buf_D / 2 := lt_of_lt_of_le hs_lt_min (Finset.min'_le S_all _ (by simp [S_all])); linarith
  have hs_ubox : 4 * s ≤ 2 * ρ_ubox := by
    have : s < ρ_ubox / 4 := lt_of_lt_of_le hs_lt_min (Finset.min'_le S_all _ (by simp [S_all])); linarith
  have hs_sc : s ≤ 2 * ρ_sep_caps := by
    have : s < ρ_sep_caps / 2 := lt_of_lt_of_le hs_lt_min (Finset.min'_le S_all _ (by simp [S_all])); linarith
  have hs_sK : s ≤ 2 * ρ_sep_K := by
    have : s < ρ_sep_K / 2 := lt_of_lt_of_le hs_lt_min (Finset.min'_le S_all _ (by simp [S_all])); linarith
  have hs_site : ∀ p : r₆.surface.sites.sites, s < s_D p := fun p =>
    lt_of_lt_of_le hs_lt_min (Finset.min'_le S_all _ (by
      simp only [S_all, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, rfl⟩)))))))
  have hnorm_is : ‖Complex.I * (s : ℂ)‖ = s := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
  -- Build trimmed `+i*s`-shifted `FramedSurface` `S_s`!
  let z0 : ScaledDisk := ScaledDisk.centered hr₀_pos
  obtain ⟨S_s, hBij, hTw_eq, hSs_img, hSs_bdy, hSs_out⟩ :=
    p1bStep3_uniDual_shiftedTrimmed_framedSurface r₆.surface he_dif he_eq hU_sub
      (htube_sub.trans inter_subset_left) hr₀_pos hr₀_lt1
      (fun p hp => lt_trans (hη₀_sites p hp) (by linarith)) hs_pos.le (by linarith)
  -- Define `A_collar` and the open interior room `U_in`!
  let r₁ : ℝ := (2 * r₀ + 1) / 3
  let χ_rad : ℝ → ℝ := fun r => 1 - Real.smoothTransition ((r - r₁) / (r₂ - r₁))
  let A_collar : Set complexTwoSpace :=
    {y | ∃ z : ℂ, r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ y = r₆.surface.attachingBoundary.chart (z, uniDual_diagShift s (χ_rad ‖z‖))}
  have hAcol_cpt : IsCompact A_collar := by
    let f_col : ℂ → complexTwoSpace := fun z =>
      r₆.surface.attachingBoundary.chart (z, uniDual_diagShift s (χ_rad ‖z‖))
    have hAeq : A_collar = f_col '' closedUnitAnnulus r₀ := by
      ext y; constructor
      · rintro ⟨z, hlo, hhi, rfl⟩; exact ⟨z, ⟨hlo, hhi⟩, rfl⟩
      · rintro ⟨z, ⟨hlo, hhi⟩, rfl⟩; exact ⟨z, hlo, hhi, rfl⟩
    rw [hAeq]
    have hdom_cpt : IsCompact (closedUnitAnnulus r₀) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1)
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
    have hf_cont : ContinuousOn f_col (closedUnitAnnulus r₀) := by
      have harg_cont : ContinuousOn (fun z : ℂ =>
          (r₆.surface.sites.planeInclusion z, uniDual_diagShift s (χ_rad ‖z‖))) (closedUnitAnnulus r₀) :=
        (r₆.surface.sites.diffeoOn_planeInclusion.cont.mono (by
        exact fun z hz =>
          r₆.surface.sites.puncturedDisk_subset_chart (hmem_pd z (by linarith [hz.1]) hz.2))).prodMk
          ((uniDual_diagShift_contDiff s).continuous.comp
            ((continuous_const.sub (Real.smoothTransition.continuous.comp
              ((continuous_norm.sub continuous_const).div_const _))))).continuousOn
      exact (he_eq ▸ e_r.continuousOn).comp harg_cont fun z hz =>
        (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface (hmem_pd z (by linarith [hz.1]) hz.2)),
          mem_ball_zero_iff.mpr (lt_of_le_of_lt (uniDual_diagShift_norm_le hs_pos.le _) (by linarith))⟩).1
    exact hdom_cpt.image_of_continuousOn hf_cont
  have hr6_cpt : IsCompact r₆.support := by
    rw [r₆.support_eq_caps_union rfl]
    exact r₆.surface.isCompact_image.union (r₆.surface.sites.finite.isCompact_biUnion fun p _ => (r₆.cap p).isCompact_image)
  let U_in : Set complexTwoSpace := (U_box ∩ Φ ⁻¹' K_capsᶜ) \ (r₆.support ∪ A_collar)
  have hUin_o : IsOpen U_in :=
    ((hΦ_cd.continuousOn.mono hUbox_W).isOpen_inter_preimage hUbox_o hK_cl.isOpen_compl).sdiff
      (hr6_cpt.isClosed.union hAcol_cpt.isClosed)
  have hUin_sub : U_in ⊆ U_box := fun _ h => h.1.1
  have hUin_disj_r6 : Disjoint U_in r₆.support := Set.disjoint_left.mpr fun _ h hr => h.2 (Or.inl hr)
  have hUin_disj_K : Disjoint (Φ '' U_in) K_caps := by
    rw [Set.disjoint_left]; rintro _ ⟨_, h, rfl⟩ hK; exact h.1.2 hK
  have hUin_disj_col : Disjoint U_in A_collar := Set.disjoint_left.mpr fun _ h hc => h.2 (Or.inr hc)
  have hAcol_disj_WD : ∀ p : r₆.surface.sites.sites, Disjoint (W_D p) A_collar := by
    intro p; rw [Set.disjoint_left]; intro y hyW ⟨z, hlo, hhi, hEq⟩
    have hmem_tube : y ∈ r₆.surface.chart '' (A_buf_surf ×ˢ closedBall (0 : ℂ) (2 * ρ_buf_D)) := by
      rw [hEq]
      refine ⟨(r₆.surface.sites.planeInclusion z, uniDual_diagShift s (χ_rad ‖z‖)),
        ⟨⟨z, ⟨by linarith, hhi⟩, rfl⟩,
         mem_closedBall_zero_iff.mpr ((uniDual_diagShift_norm_le hs_pos.le _).trans hs_bufD)⟩, rfl⟩
    exact hρbufD_sub hmem_tube (mem_iUnion.mpr ⟨p, subset_closure hyW⟩)
  -- Build `g_s : FramedCircle` matching `S_s.attachingBoundary` first!
  let g_s_fn : ambientSelfMap := fun q => r₆.surface.attachingBoundary.chart (r₀ • q.1, q.2 + Complex.I * (s : ℂ))
  have hgs_dif : DiffeoOn g_s_fn attachingCircle := by
    refine ⟨fun ⟨z, w⟩ hzw => ?_, fun ⟨z₁, w₁⟩ h1 ⟨z₂, w₂⟩ h2 hEq => ?_⟩
    · obtain ⟨hz1, hw0⟩ := attachingCircle_iff.mp hzw; subst hw0
      have hpre : LocalDiffeoAt (fun q : complexTwoSpace => (r₀ • q.1, q.2 + Complex.I * (s : ℂ))) (z, 0) :=
        (show InverseGerms (fun q : complexTwoSpace => (r₀ • q.1, q.2 + Complex.I * (s : ℂ)))
            (fun q : complexTwoSpace => ((r₀⁻¹ : ℝ) • q.1, q.2 - Complex.I * (s : ℂ))) (z, 0) from
          ⟨⟨by fun_prop, by fun_prop, Eventually.of_forall fun q => by
              change ((r₀⁻¹ : ℝ) • (r₀ • q.1), (q.2 + Complex.I * (s : ℂ)) - Complex.I * (s : ℂ)) = q
              exact Prod.ext (by rw [smul_smul, inv_mul_cancel₀ hr₀_pos.ne', one_smul]) (by ring)⟩,
           Eventually.of_forall fun q => by
              change (r₀ • ((r₀⁻¹ : ℝ) • q.1), (q.2 - Complex.I * (s : ℂ)) + Complex.I * (s : ℂ)) = q
              exact Prod.ext (by rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]) (by ring)⟩).localDiffeoAt
      have hz_pd := hmem_pd (r₀ • z) (by rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le, hz1, mul_one]; linarith)
        (by rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le, hz1, mul_one]; exact hr₀_lt1.le)
      have htb_ld : LocalDiffeoAt r₆.surface.sites.thickenedBase (r₀ • z, Complex.I * (s : ℂ)) :=
        (r₆.surface.sites.diffeoOn_planeInclusion.localDiffeoAt _
          (r₆.surface.sites.puncturedDisk_subset_chart hz_pd)).prodMap (InverseGerms.identity _).localDiffeoAt
      have hsrc : r₆.surface.sites.thickenedBase (r₀ • z, Complex.I * (s : ℂ)) ∈ e_r.source :=
        (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hz_pd), by
          dsimp only [HandleSites.thickenedBase, Prod.map_apply, id_eq]
          rw [mem_ball_zero_iff, hnorm_is]; linarith⟩).1
      have hch_ld : LocalDiffeoAt r₆.surface.attachingBoundary.chart (r₀ • z, Complex.I * (s : ℂ)) := by
        rw [FramedSurface.attachingBoundary_eq]
        exact htb_ld.join (he_eq ▸ he_dif.localDiffeoAt _ hsrc)
      exact hpre.join (by simpa [zero_add] using hch_ld)
    · obtain ⟨hz1, hw1⟩ := attachingCircle_iff.mp h1; subst hw1
      obtain ⟨hz2, hw2⟩ := attachingCircle_iff.mp h2; subst hw2
      have hz1_pd := hmem_pd (r₀ • z₁) (by rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le, hz1, mul_one]; linarith)
        (by rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le, hz1, mul_one]; exact hr₀_lt1.le)
      have hz2_pd := hmem_pd (r₀ • z₂) (by rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le, hz2, mul_one]; linarith)
        (by rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le, hz2, mul_one]; exact hr₀_lt1.le)
      have hsrc1 : (r₆.surface.sites.planeInclusion (r₀ • z₁), Complex.I * (s : ℂ)) ∈ e_r.source :=
        (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hz1_pd), mem_ball_zero_iff.mpr (by rw [hnorm_is]; linarith)⟩).1
      have hsrc2 : (r₆.surface.sites.planeInclusion (r₀ • z₂), Complex.I * (s : ℂ)) ∈ e_r.source :=
        (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hz2_pd), mem_ball_zero_iff.mpr (by rw [hnorm_is]; linarith)⟩).1
      have heq_p := e_r.injOn hsrc1 hsrc2 (by
        rw [congrFun he_eq, congrFun he_eq]; simpa [g_s_fn, FramedSurface.attachingBoundary_eq, HandleSites.thickenedBase] using hEq)
      have hrz := r₆.surface.sites.diffeoOn_planeInclusion.injOn
        (r₆.surface.sites.puncturedDisk_subset_chart hz1_pd)
        (r₆.surface.sites.puncturedDisk_subset_chart hz2_pd) (congrArg Prod.fst heq_p)
      exact Prod.ext (smul_right_injective ℂ hr₀_pos.ne' hrz) rfl
  let g_s : FramedCircle := ⟨g_s_fn, hgs_dif, S_s.boundaryFraming.congrNear hSs_bdy⟩
  have hSs_bdy_gs : SameBoundaryGerm S_s.attachingBoundary.chart g_s.chart := hSs_bdy
  -- Verify `S_s.interiorImage ⊆ U_in`!
  have hSs_int_Uin : S_s.interiorImage ⊆ U_in := by
    intro y ⟨hy_img, hy_nbdy⟩
    rw [hSs_img] at hy_img
    rcases hy_img with ⟨⟨a, w⟩, ⟨ha_ov, hw⟩, rfl⟩
    have hws : w = Complex.I * (s : ℂ) := hw; subst hws
    have ha_r2 : a ∈ K_s_r2 := by
      rcases ha_ov with ⟨z, ⟨hz, hz_pp⟩, rfl⟩ | hhand
      · exact Or.inl ⟨z, ⟨closedDisk_mem.mpr ((closedDisk_mem.mp hz).trans (by dsimp [r₂]; linarith)), hz_pp⟩, rfl⟩
      · exact Or.inr hhand
    have ha_s : a ∈ r₆.surface.sites.surface := hKsr2_sub ha_r2
    have hsrc_as : (a, Complex.I * (s : ℂ)) ∈ e_r.source :=
      (htube_sub ⟨hU_sub ha_s, mem_ball_zero_iff.mpr (by rw [hnorm_is]; linarith)⟩).1
    refine ⟨⟨hρubox_sub ⟨(a, Complex.I * (s : ℂ)), ⟨ha_r2, mem_closedBall_zero_iff.mpr (by rw [hnorm_is]; linarith)⟩, rfl⟩,
      fun hK => ?_⟩, ?_⟩
    · rcases hSep_K ⟨(a, Complex.I * (s : ℂ)), ⟨ha_s, mem_closedBall_zero_iff.mpr (by rw [hnorm_is]; exact hs_sK)⟩, rfl⟩ with hVr | ⟨_, hnotK⟩
      · have him0 := hVreal_K_im _ hVr hK
        rw [← congrFun he_eq, e_r.left_inv hsrc_as] at him0
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, one_mul] at him0; linarith
      · exact hnotK hK
    · rintro (hr6 | ⟨z, hlo, hhi, hEq⟩)
      · rcases hr6 with ⟨a', ha', haEq⟩ | ⟨_, q, hq, hq_int⟩
        · have hsrc_a' : (a', (0 : ℂ)) ∈ e_r.source :=
            (htube_sub ⟨hU_sub ha', mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hρt_pos)⟩).1
          have heq_p := e_r.injOn hsrc_a' hsrc_as (by rw [congrFun he_eq, congrFun he_eq]; exact haEq)
          have him0 := congrArg (fun x : r₆.surface.sites.ambientSurface × ℂ => x.2.im) heq_p
          simp only [Complex.zero_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, one_mul] at him0; linarith
        · have hnot_Kc : r₆.surface.chart (a, Complex.I * (s : ℂ)) ∉ K_cap_in ⟨q, hq⟩ := fun hmem =>
            Set.disjoint_left.mp hSep_caps (mem_iUnion.mpr ⟨⟨q, hq⟩, hmem⟩)
              ⟨(a, Complex.I * (s : ℂ)), ⟨ha_s, mem_closedBall_zero_iff.mpr (by rw [hnorm_is]; exact hs_sc)⟩, rfl⟩
          have him0 := (hKcap_prop ⟨q, hq⟩ _ hq_int hnot_Kc).2
          rw [← congrFun he_eq, e_r.left_inv hsrc_as] at him0
          simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, one_mul] at him0; linarith
      · have hz_pd := hmem_pd z (by linarith) hhi
        have hsrc_z : (r₆.surface.sites.planeInclusion z, uniDual_diagShift s (χ_rad ‖z‖)) ∈ e_r.source :=
          (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hz_pd),
            mem_ball_zero_iff.mpr (lt_of_le_of_lt (uniDual_diagShift_norm_le hs_pos.le _) (by linarith))⟩).1
        have heq_p := e_r.injOn hsrc_as hsrc_z (by
          rw [congrFun he_eq, congrFun he_eq]; exact hEq)
        have ha_eq : a = r₆.surface.sites.planeInclusion z := congrArg Prod.fst heq_p
        have hz_le_r0 : ‖z‖ ≤ r₀ := by
          rw [ha_eq] at ha_ov
          rcases ha_ov with ⟨z', ⟨hz', hz'_pp⟩, hz'_eq⟩ | hhand
          · have hzz' := r₆.surface.sites.diffeoOn_planeInclusion.injOn
              (r₆.surface.sites.puncturedPlane_subset_chart hz'_pp)
              (r₆.surface.sites.puncturedDisk_subset_chart hz_pd) hz'_eq
            rw [← hzz']; exact closedDisk_mem.mp hz'
          · exact (hAbuf_disj_handles z (by linarith) hhi hhand).elim
        have hz_eq_r0 : ‖z‖ = r₀ := le_antisymm hz_le_r0 hlo
        have hmem_bdy : r₆.surface.chart (a, Complex.I * (s : ℂ)) ∈ S_s.attachingBoundary.support := by
          rw [hSs_bdy_gs.framedCircle_image_eq]
          refine ⟨((r₀⁻¹ : ℝ) • z, 0), attachingCircle_iff.mpr ⟨by
            rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le, hz_eq_r0, inv_mul_cancel₀ hr₀_pos.ne'], rfl⟩, ?_⟩
          change r₆.surface.attachingBoundary.chart (r₀ • ((r₀⁻¹ : ℝ) • z), 0 + Complex.I * (s : ℂ)) = _
          rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul, zero_add, ha_eq]
          rfl
        exact hy_nbdy hmem_bdy
  let siteMap : S_s.sites.sites → r₆.surface.sites.sites := fun p => ⟨z0.compose p.1, hBij.mapsTo p.2⟩
  have hsiteMap_inj : Function.Injective siteMap := fun p₁ p₂ hEq =>
    Subtype.ext (hBij.injOn p₁.2 p₂.2 (congrArg Subtype.val hEq))
  let D_s_fam : S_s.sites.sites → ambientSelfMap :=
    fun p q => D_orig (siteMap p) (q.1, q.2 + Complex.I * (s : ℂ))
  let U_mod : S_s.sites.sites → Set complexTwoSpace := fun p => W_D (siteMap p) \ S_s.image
  let δ_col : ℝ := min (s / 2) (min (δ_buf / (2 * r₀)) (1 / 4))
  have hδcol_pos : 0 < δ_col := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hcol_in_Uin : g_s.chart '' ({z : ℂ | 1 - δ_col ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ball (0 : ℂ) δ_col) ⊆ U_in := by
    rintro _ ⟨⟨z, w⟩, ⟨⟨hlo, hlt⟩, hw⟩, rfl⟩
    have hw_lt : ‖w‖ < δ_col := mem_ball_zero_iff.mp hw
    have hδ_s2 : δ_col ≤ s / 2 := min_le_left _ _
    have hδ_buf : δ_col ≤ δ_buf / (2 * r₀) := (min_le_right _ _).trans (min_le_left _ _)
    have hrz_lt : ‖r₀ • z‖ < r₀ := by
      rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le]; nlinarith
    have hrz_ge : r₀ - δ_buf ≤ ‖r₀ • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le]
      have h1 : r₀ * δ_col ≤ δ_buf / 2 := by
        have := mul_le_mul_of_nonneg_left hδ_buf hr₀_pos.le
        rwa [show r₀ * (δ_buf / (2 * r₀)) = δ_buf / 2 by field_simp [hr₀_pos.ne']] at this
      nlinarith
    have hrz_pd := hmem_pd (r₀ • z) hrz_ge (hrz_lt.le.trans hr₀_lt1.le)
    have hws_norm : ‖w + Complex.I * (s : ℂ)‖ ≤ 4 * s := by
      calc ‖w + Complex.I * (s : ℂ)‖ ≤ ‖w‖ + ‖Complex.I * (s : ℂ)‖ := norm_add_le _ _
        _ = ‖w‖ + s := by rw [hnorm_is]
        _ ≤ 4 * s := by linarith
    have hbuf_mem := hρbuf_sub ⟨(r₆.surface.sites.planeInclusion (r₀ • z), w + Complex.I * (s : ℂ)),
      ⟨⟨r₀ • z, ⟨hrz_ge, hrz_lt.le.trans hr₀_lt1.le⟩, rfl⟩,
       mem_closedBall_zero_iff.mpr (hws_norm.trans hs_buf)⟩, rfl⟩
    have hub_mem : g_s.chart (z, w) ∈ U_box :=
      hρubox_sub ⟨(r₆.surface.sites.planeInclusion (r₀ • z), w + Complex.I * (s : ℂ)),
        ⟨Or.inl ⟨r₀ • z, ⟨closedDisk_mem.mpr (hrz_lt.le.trans (by dsimp [r₂]; linarith)), hrz_pd.2⟩, rfl⟩,
         mem_closedBall_zero_iff.mpr (hws_norm.trans hs_ubox)⟩, rfl⟩
    have hsrc_rz : (r₆.surface.sites.planeInclusion (r₀ • z), w + Complex.I * (s : ℂ)) ∈ e_r.source :=
      (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hrz_pd), mem_ball_zero_iff.mpr (by linarith)⟩).1
    refine ⟨⟨hub_mem, hbuf_mem.1.2⟩, ?_⟩
    rintro (hr6 | ⟨z', hlo', hhi', hEq⟩)
    · rcases hr6 with ⟨a, ha, haEq⟩ | ⟨_, q, hq, hq_int⟩
      · have hsrc_a : (a, (0 : ℂ)) ∈ e_r.source :=
          (htube_sub ⟨hU_sub ha, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hρt_pos)⟩).1
        have heq_p := e_r.injOn hsrc_a hsrc_rz (by rw [congrFun he_eq, congrFun he_eq]; exact haEq)
        have him := congrArg (fun x : r₆.surface.sites.ambientSurface × ℂ => x.2.im) heq_p
        simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul] at him
        have hw_im : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
        linarith [(abs_le.mp hw_im).1]
      · exact hbuf_mem.2 (mem_iUnion.mpr ⟨⟨q, hq⟩, hq_int.1⟩)
    · have hz'_pd := hmem_pd z' (by linarith) hhi'
      have hsrc_z' : (r₆.surface.sites.planeInclusion z', uniDual_diagShift s (χ_rad ‖z'‖)) ∈ e_r.source :=
        (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface hz'_pd),
          mem_ball_zero_iff.mpr (lt_of_le_of_lt (uniDual_diagShift_norm_le hs_pos.le _) (by linarith))⟩).1
      have heq_p := e_r.injOn hsrc_rz hsrc_z' (by rw [congrFun he_eq, congrFun he_eq]; exact hEq)
      have hz_eq := r₆.surface.sites.diffeoOn_planeInclusion.injOn
        (r₆.surface.sites.puncturedDisk_subset_chart hrz_pd)
        (r₆.surface.sites.puncturedDisk_subset_chart hz'_pd) (congrArg Prod.fst heq_p)
      rw [hz_eq] at hrz_lt; linarith
  obtain ⟨d_in, hdin_dif, hdin_germ, hdin_open⟩ :=
    p1bStep3_uniDual_framedSurface_embedded_modelDisk S_s fac
      (fun p => by change S_s.twists p.1 fac = 1; rw [hTw_eq p.1 p.2]; exact hUntwisted (siteMap p))
      g_s hSs_bdy D_s_fam U_mod
      (fun p => (hsD_prop (siteMap p) s hs_pos (hs_site (siteMap p))).1)
      (fun p => (hsD_prop (siteMap p) s hs_pos (hs_site (siteMap p))).2.1.trans
        (hSs_out p (siteMap p) fac rfl (hUntwisted (siteMap p))).symm)
      (fun p => (hWD_open (siteMap p)).sdiff S_s.isCompact_image.isClosed)
      (fun p x hx => ⟨(hsD_prop (siteMap p) s hs_pos (hs_site (siteMap p))).2.2.1
          (image_mono (zeroSlice_mono ball_subset_closedBall) hx),
        fun hS => Set.disjoint_left.mp (hsD_prop (siteMap p) s hs_pos (hs_site (siteMap p))).2.2.2.2.2.2 hx (by
          rw [hSs_img] at hS
          rcases hS with ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩
          exact ⟨(a, w), ⟨(r₆.surface.sites.zeroSectionOver_sub hr₀_lt1.le
            (show (a, (0 : ℂ)) ∈ r₆.surface.sites.zeroSectionOver (closedDisk r₀) from ⟨ha, rfl⟩)).1, hw⟩, rfl⟩)⟩)
      (fun _ => Set.disjoint_left.mpr fun _ h hS => h.2 hS)
      (fun p₁ p₂ hne => (hVD_pw (fun h => hne (hsiteMap_inj h))).mono
        (sdiff_subset.trans (subset_closure.trans (hWD_cl_sub _)))
        (sdiff_subset.trans (subset_closure.trans (hWD_cl_sub _))))
      hUin_o hSs_int_Uin
      (fun p x hx =>
        have hP := hsD_prop (siteMap p) s hs_pos (hs_site (siteMap p))
        ⟨⟨hP.2.2.2.1 hx, fun hK => Set.disjoint_left.mp hP.2.2.2.2.2.1 ⟨x, hx, rfl⟩ hK⟩,
         fun hbad => hbad.elim (Set.disjoint_left.mp hP.2.2.2.2.1 hx)
           (Set.disjoint_left.mp (hAcol_disj_WD (siteMap p))
             (hP.2.2.1 (image_mono (zeroSlice_mono ball_subset_closedBall) hx)))⟩)
      hδcol_pos hcol_in_Uin
  exact p1bStep3_uniDual_stage6_of_shiftedDisk r₆ h₆ hWo hΦ_cd hΦ_bij hΦ_inj hr₆_W hW_K
    hUbox_o hUbox_W hUbox_sub hUbox_disj_bdy hK_cl he_dif he_eq hU_sub htube_sub
    hη₀_sites hr₀_78 hr₀_lt1 hδbuf_pos hbuf_78 hbuf_η hs_pos hs_tube
    (fun z w hlo hhi hw => by
      have hmem := hρbuf_sub ⟨(r₆.surface.sites.planeInclusion z, w),
        ⟨⟨z, ⟨hlo, hhi⟩, rfl⟩, mem_closedBall_zero_iff.mpr (hw.trans hs_buf)⟩, rfl⟩
      exact ⟨fun ⟨_, q, hq, hq_int⟩ => hmem.2 (mem_iUnion.mpr ⟨⟨q, hq⟩, hq_int.1⟩), hmem.1.2⟩)
    (fun z w hlo hhi hw =>
      hρubox_sub ⟨(r₆.surface.sites.planeInclusion z, w),
        ⟨Or.inl ⟨z, ⟨closedDisk_mem.mpr hhi, (hmem_pd z (by linarith) (hhi.trans hr₂_lt1.le)).2⟩, rfl⟩,
         mem_closedBall_zero_iff.mpr (hw.trans hs_ubox)⟩, rfl⟩)
    d_in hUin_o hUin_sub hUin_disj_r6 hUin_disj_K hUin_disj_col hdin_dif hdin_germ hdin_open

/-- **Headline Stage-6 Mode-I Embedded Core-Avoiding Lift (`p1bStep3_uniDual_stage6_modeI_embedded_coreAvoid`)**:
Under the sharp untwisted `.first`-cap hypothesis
`hFirstUntwisted : ∀ p : r₆.surface.sites.sites, r₆.surface.outletRotation (p, .first) = 1`
(proven necessary by `p1bStep3_uniDual_twisted_stage6_matrix_obstruction`), shifts BOTH `r₆.surface`
and the embedded `.first` caps `r₆.cap p` into `w.im > 0`, contracts via
`p1bStep3_asymContract_embedded_4d` inside `U_box \ (r₆.support ∪ Φ⁻¹(K_caps))`, and produces a
globally framing-injective Stage-6 Mode-I lift `UniDualStage6AvoidSpec` (directly feeding
`fplus_lift_oaiTower_step_coreAvoid` via `.toFPlus`) 100% disjoint from `Φ '' r₆.support ∪ K_caps`! -/
theorem p1bStep3_uniDual_stage6_modeI_embedded_coreAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (hFirstUntwisted : ∀ p : r₆.surface.sites.sites, r₆.surface.outletRotation (p, .first) = 1)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M} {K_caps : Set M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    (hK_cl : IsClosed K_caps)
    (hK_rest : Disjoint (Φ '' (r₆.support \ ⋃ o : r₆.Outlet, (r₆.outletCircle o).support)) K_caps)
    (hK_real : ∀ (o : r₆.Outlet) (ρ : ℝ), 0 < ρ → ∃ V_o : Set complexTwoSpace, IsOpen V_o ∧
      (r₆.outletCircle o).support ⊆ V_o ∧
      ∀ y ∈ V_o, Φ y ∈ K_caps → ∃ a ∈ r₆.surface.sites.surface, ∃ t : ℝ,
        |t| < ρ ∧ y = r₆.surface.chart (a, (t : ℂ))) :
    UniDualStage6AvoidSpec (K := K) r₆ h₆ W U_box Φ K_caps := by
  have hpd_eq : ∀ p : r₆.surface.sites.sites, (r₆.cap p.1).sites.puncturedDisk = closedUnitDisk := fun p => by
    ext z; constructor
    · exact fun h => h.1
    · intro hz
      refine ⟨hz, ?_⟩
      rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]
      intro q hq; rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim
  have hcap_dif : ∀ p : r₆.surface.sites.sites,
      DiffeoOn (r₆.cap p.1).attachingBoundary.chart (zeroSlice closedUnitDisk) := fun p => by
    rw [(r₆.cap p.1).attachingBoundary_eq, ← hpd_eq p]
    exact (r₆.cap p.1).sites.thickenedBase_diffeoOn.join (r₆.cap p.1).diffeoOn (r₆.cap p.1).sites.thickenedBase_maps
  have hcap_img_eq : ∀ p : r₆.surface.sites.sites,
      (r₆.cap p.1).attachingBoundary.chart '' zeroSlice closedUnitDisk = (r₆.cap p.1).image := fun p => by
    ext y; constructor
    · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact ⟨(r₆.cap p.1).sites.planeInclusion z,
        (r₆.cap p.1).sites.plane_mem_surface (hpd_eq p ▸ hz), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases (r₆.cap p.1).sites.mem_surface_iff.mp ha with ⟨z, hz, rfl⟩ | ⟨q, hq, _, _, _⟩
      · exact ⟨(z, 0), ⟨hz.1, rfl⟩, rfl⟩
      · rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim
  have hcap_open_eq : ∀ p : r₆.surface.sites.sites,
      (r₆.cap p.1).attachingBoundary.chart '' zeroSlice (ball (0 : ℂ) 1) ⊆ (r₆.cap p.1).interiorImage := fun p => by
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    refine ⟨⟨(r₆.cap p.1).sites.planeInclusion z,
      (r₆.cap p.1).sites.plane_mem_surface (hpd_eq p ▸ mem_closedUnitDisk_iff.mpr hz_lt1.le), rfl⟩, ?_⟩
    rintro ⟨u, hu, hEq⟩
    obtain ⟨hu1, hu2⟩ := attachingCircle_iff.mp hu
    have hu_eq : u = (u.1, 0) := Prod.ext rfl hu2
    have h1 := (hcap_dif p).injOn (x₁ := (u.1, 0)) (x₂ := (z, 0))
      ⟨mem_closedUnitDisk_iff.mpr hu1.le, rfl⟩ ⟨mem_closedUnitDisk_iff.mpr hz_lt1.le, rfl⟩
      (by rw [← hu_eq]; exact hEq)
    rw [congrArg Prod.fst h1] at hu1; linarith
  refine p1bStep3_uniDual_stage6_embedded_coreAvoid_of_outletDisks r₆ h₆ .first hFirstUntwisted
    hWo hΦ_cd hΦ_bij hΦ_inj hr₆_W hW_K hUbox_o hUbox_W hUbox_sub hUbox_disj_bdy hK_cl hK_rest hK_real
    (fun p => (r₆.cap p.1).attachingBoundary.chart) hcap_dif (fun p => r₆.boundaryMatches rfl p)
    (fun p x hx => hUbox_sub (Or.inr ⟨rfl, p.1, p.2, hcap_open_eq p hx⟩))
    (fun p => (r₆.disjointFromSurface rfl p.1 p.2).symm.mono_left (hcap_open_eq p))
    (fun p => by
      rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
      have hint := hcap_open_eq p hx
      have hnot_B : x ∉ ⋃ o : r₆.Outlet, (r₆.outletCircle o).support := fun hB => by
        rcases mem_iUnion.mp hB with ⟨o, ho⟩
        exact Set.disjoint_left.mp (r₆.disjointFromSurface rfl p.1 p.2)
          ((r₆.surface.outgoingBoundary_subset_interior o.1 ho).1) hint
      exact Set.disjoint_left.mp hK_rest ⟨x, ⟨Or.inr ⟨rfl, p.1, p.2, hint⟩, hnot_B⟩, rfl⟩ hK)
    (fun p₁ p₂ hne => by
      dsimp only
      rw [hcap_img_eq p₁, hcap_img_eq p₂,
        (r₆.cap p₁.1).image_eq_interior_union_boundary, (r₆.cap p₂.1).image_eq_interior_union_boundary]
      have hsite_ne : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
      have hb1 : (r₆.cap p₁.1).attachingBoundary.support ⊆ r₆.surface.image := by
        rw [(r₆.boundaryMatches rfl p₁).framedCircle_image_eq]
        exact (r₆.surface.outgoingBoundary_subset_interior (p₁, .first)).trans sdiff_subset
      have hb2 : (r₆.cap p₂.1).attachingBoundary.support ⊆ r₆.surface.image := by
        rw [(r₆.boundaryMatches rfl p₂).framedCircle_image_eq]
        exact (r₆.surface.outgoingBoundary_subset_interior (p₂, .first)).trans sdiff_subset
      have hb_pw : Disjoint (r₆.cap p₁.1).attachingBoundary.support (r₆.cap p₂.1).attachingBoundary.support := by
        rw [(r₆.boundaryMatches rfl p₁).framedCircle_image_eq, (r₆.boundaryMatches rfl p₂).framedCircle_image_eq,
          Set.disjoint_left]
        intro y hy1 hy2
        rw [FramedCircle.image_eq_range_circle] at hy1 hy2
        rcases hy1 with ⟨θ₁, rfl⟩; rcases hy2 with ⟨θ₂, hEq⟩
        rw [FramedSurface.circle_outgoingBoundary, FramedSurface.circle_outgoingBoundary] at hEq
        have hpl := r₆.surface.embeddingOn_parametrization.injOn
          (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles p₂.2 .first θ₂)).1
          (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles p₁.2 .first θ₁)).1 hEq
        have hpeq := (r₆.surface.sites.torusInclusion_eq p₂.2 p₁.2
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first θ₂)))
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first θ₁))) hpl).1
        exact hsite_ne hpeq.symm
      exact Disjoint.union_left
        (Disjoint.union_right (r₆.disjointCaps rfl p₁.2 p₂.2 hsite_ne)
          ((r₆.disjointFromSurface rfl p₁.1 p₁.2).symm.mono_right hb2))
        (Disjoint.union_right ((r₆.disjointFromSurface rfl p₂.1 p₂.2).mono_left hb1) hb_pw))
    (fun p q hcond => by
      have hne : p.1 ≠ q.1 := fun h => by
        rcases hcond with h2 | hne'
        · exact TorusFactor.noConfusion h2
        · exact hne' (Subtype.ext h)
      exact (r₆.disjointCaps rfl p.2 q.2 hne).mono_left (hcap_open_eq p))
    (fun p _ => by rw [hcap_img_eq p]; exact sdiff_subset)

/-- **Headline Stage-6 Mode-II Unconditional Core-Avoiding Lift (`p1bStep3_uniDual_stage6_modeII_embedded_coreAvoid`)**:
100% UNCONDITIONAL for ANY `r₆ : TowerStage .partiallyCapped` (arbitrary twisted `.first` caps,
ANY `k ∈ ℤ`!): given pairwise-disjoint embedded `.second`-outlet auxiliary disks `D_aux o` whose
open interiors lie inside `U_box \ (r₆.support ∪ Φ⁻¹(K_caps))`, shifts `r₆.surface` + `D_aux` into
`w.im > 0`, contracts via `p1bStep3_asymContractB_embedded_4d`, and produces a globally framing-injective
Stage-6 Mode-II lift `UniDualStage6AvoidSpec` (directly feeding `fplus_lift_oaiTower_step_coreAvoid`
via `.toFPlus`) 100% disjoint from `Φ '' r₆.support ∪ K_caps`! -/
theorem p1bStep3_uniDual_stage6_modeII_embedded_coreAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M} {K_caps : Set M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    (hK_cl : IsClosed K_caps)
    (hK_rest : Disjoint (Φ '' (r₆.support \ ⋃ o : r₆.Outlet, (r₆.outletCircle o).support)) K_caps)
    (hK_real : ∀ (o : r₆.Outlet) (ρ : ℝ), 0 < ρ → ∃ V_o : Set complexTwoSpace, IsOpen V_o ∧
      (r₆.outletCircle o).support ⊆ V_o ∧
      ∀ y ∈ V_o, Φ y ∈ K_caps → ∃ a ∈ r₆.surface.sites.surface, ∃ t : ℝ,
        |t| < ρ ∧ y = r₆.surface.chart (a, (t : ℂ)))
    (D_aux : r₆.Outlet → ambientSelfMap)
    (hD_dif : ∀ o, DiffeoOn (D_aux o) (zeroSlice closedUnitDisk))
    (hD_germ : ∀ o, SameBoundaryGerm (D_aux o) (r₆.outletCircle o).chart)
    (hD_in_Ubox : ∀ o, D_aux o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_box)
    (hD_disj_r6 : ∀ o, Disjoint (D_aux o '' zeroSlice (ball (0 : ℂ) 1)) r₆.support)
    (hD_disj_K : ∀ o, Disjoint (Φ '' (D_aux o '' zeroSlice (ball (0 : ℂ) 1))) K_caps)
    (hD_pw : Pairwise fun o₁ o₂ : r₆.Outlet =>
      Disjoint (D_aux o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_aux o₂ '' zeroSlice (ball (0 : ℂ) 1))) :
    UniDualStage6AvoidSpec (K := K) r₆ h₆ W U_box Φ K_caps := by
  let outOf : r₆.surface.sites.sites → r₆.Outlet := fun p => ⟨(p, .second), Or.inr rfl⟩
  refine p1bStep3_uniDual_stage6_embedded_coreAvoid_of_outletDisks r₆ h₆ .second
    (fun p => r₆.freeFactorUntwisted (p, .second) (Or.inr rfl))
    hWo hΦ_cd hΦ_bij hΦ_inj hr₆_W hW_K hUbox_o hUbox_W hUbox_sub hUbox_disj_bdy hK_cl hK_rest hK_real
    (fun p => D_aux (outOf p))
    (fun p => hD_dif (outOf p))
    (fun p => hD_germ (outOf p))
    (fun p => hD_in_Ubox (outOf p))
    (fun p => (hD_disj_r6 (outOf p)).mono_right subset_union_left)
    (fun p => hD_disj_K (outOf p))
    (fun p₁ p₂ hne => by
      have hout_ne : outOf p₁ ≠ outOf p₂ := fun h => hne (congrArg (fun o : r₆.Outlet => o.1.1) h)
      have hsplit : ∀ p : r₆.surface.sites.sites,
          D_aux (outOf p) '' zeroSlice closedUnitDisk ⊆
            D_aux (outOf p) '' zeroSlice (ball (0 : ℂ) 1) ∪ (r₆.outletCircle (outOf p)).support := by
        rintro p _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hz) with hlt | heq
        · exact Or.inl ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩
        · have hac : (z, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨heq, rfl⟩
          exact Or.inr ⟨(z, 0), hac,
            (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (hD_germ (outOf p)) (z, 0) hac)).symm⟩
      have hb_pw : Disjoint (r₆.outletCircle (outOf p₁)).support (r₆.outletCircle (outOf p₂)).support := by
        rw [Set.disjoint_left]; intro y hy1 hy2
        rw [TowerStage.outletCircle, FramedCircle.image_eq_range_circle] at hy1 hy2
        rcases hy1 with ⟨θ₁, rfl⟩; rcases hy2 with ⟨θ₂, hEq⟩
        rw [FramedSurface.circle_outgoingBoundary, FramedSurface.circle_outgoingBoundary] at hEq
        have hpl := r₆.surface.embeddingOn_parametrization.injOn
          (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles p₂.2 .second θ₂)).1
          (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles p₁.2 .second θ₁)).1 hEq
        have hpeq := (r₆.surface.sites.torusInclusion_eq p₂.2 p₁.2
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second θ₂)))
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second θ₁))) hpl).1
        exact hne (Subtype.ext hpeq.symm)
      have hb_sub : ∀ p, (r₆.outletCircle (outOf p)).support ⊆ r₆.support := fun p =>
        ((r₆.surface.outgoingBoundary_subset_interior (p, .second)).trans sdiff_subset).trans subset_union_left
      exact (Disjoint.union_left
        (Disjoint.union_right (hD_pw hout_ne) ((hD_disj_r6 (outOf p₁)).mono_right (hb_sub p₂)))
        (Disjoint.union_right ((hD_disj_r6 (outOf p₂)).mono_right (hb_sub p₁)).symm hb_pw)).mono
        (hsplit p₁) (hsplit p₂))
    (fun p q _ => (hD_disj_r6 (outOf p)).mono_right fun x hx => Or.inr ⟨rfl, q.1, q.2, hx⟩)
    (fun _ h1 => TorusFactor.noConfusion h1)

end ConcreteStage6Lifts

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.UniDualStage6AvoidSpec.toFPlus
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_embeddedDisk_to_smoothCap_M
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_stage6_of_shiftedDisk
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_stage6_modeI_embedded_coreAvoid
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_stage6_modeII_embedded_coreAvoid
