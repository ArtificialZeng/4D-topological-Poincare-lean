import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_TowerDecomp4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_EmbeddedAsymContract4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_OAICapBridge4D
import Submission.P4D.OAI.DifferentialTopology.Handles.FrameDisk

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 6A-1: Minimal Collar & Embedded Stage-6 Model Disks

Pure model-space preparation for `T6 : P1BDirectRerootedSixLevel D H5.U k`:
1. **`p1bStep3_t6_shrink_collar_L`**: shrinks `T6.L` to a minimal compact collar `L_min ⊆ T6.L`
   completely disjoint from all of Stages `2..6` (`⋃ i₁, (dec.h₁ i₁).support`).
2. **`p1bStep3_embeddedDisk_to_smoothCap`**: lifts any `DiffeoOn` framed disk `d` in `ℂ²` into a
   globally framing-injective `SmoothCap4D b` in `Euc4` (`K = ∅`).
3. **`p1bStep3_polarCollar_rightInv_glue`** (in `OAI_SwarmP1BDirect_Step3_PolarInvGlue4D.lean`):
   explicit closed-form right inverse `Q(z, w)` gluing any globally framing-injective `SmoothCap4D b`
   with `g.chart` into an embedded model disk `D_parent : ambientSelfMap`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Minimal Collar `L_min` Avoiding Stages `2..6` -/

section MinimalCollarL

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Minimal Collar Shrinking (`p1bStep3_t6_shrink_collar_L`)**:
Given `T6 : P1BDirectRerootedSixLevel D H5.U k` and `dec := p1bStep3_unpack_sixLevel`, shrinks
`T6.L` to a compact `L_min ⊆ T6.L` with `max T6.t₀ (1 / 4) < t₀' < 1 / 2` that still satisfies
`product_eq` and is completely disjoint from Stages `2..6` (`⋃ i₁, (dec.h₁ i₁).support`). -/
theorem p1bStep3_t6_shrink_collar_L
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) :
    ∃ (t₀' : ℝ) (L_min : Set complexTwoSpace),
      T6.t₀ ≤ t₀' ∧ t₀' < 1 / 2 ∧
      IsCompact L_min ∧ L_min ⊆ T6.L ∧
      Disjoint L_min (⋃ i₁ : dec.r₁.Outlet, (dec.h₁ i₁).support) ∧
      (∀ p : outerCollarAnnulus, t₀' ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
        let z := T6.tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, T6.R • oaiEuc2Iso p.1.2.1)
        z ∈ L_min ∧ T6.Φ z = T6.collar.collarMap p) := by
  classical
  have : Finite dec.r₁.Outlet := inferInstance
  let K_hi : Set complexTwoSpace := ⋃ i₁ : dec.r₁.Outlet, (dec.h₁ i₁).support
  have hKhi_cpt : IsCompact K_hi := isCompact_iUnion fun i₁ => (dec.h₁ i₁).compact_support
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hKhi_sub_int : K_hi ⊆ T6.tower.interiorSupport := by
    rintro x hx
    rcases mem_iUnion.mp hx with ⟨i₁, hi₁⟩
    have hsupp : x ∈ T6.tower.support := (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁) hi₁
    have hnot_att : x ∉ T6.tower.attachingBoundary.support := by
      rw [congrArg Tower.attachingBoundary dec.eq₁]
      change x ∉ dec.r₁.surface.attachingBoundary.support
      intro hmem
      by_cases hint : x ∈ (dec.h₁ i₁).interiorSupport
      · exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) hint
          (dec.r₁.body (dec.r₁.surface.attachingBoundary_subset_image hmem))
      · have hatt : x ∈ (dec.h₁ i₁).attachingBoundary.support := by
          rw [Tower.support_eq_union] at hi₁; exact hi₁.resolve_left hint
        rw [(ha₁.entry i₁).framedCircle_image_eq] at hatt
        have htip : x ∈ dec.r₁.interiorSupport := dec.r₁.tips i₁ hatt
        rw [dec.r₁.interiorSupport_eq] at htip
        exact htip.2 hmem
    exact ⟨hsupp, hnot_att⟩
  let z_col : outerCollarAnnulus → complexTwoSpace := fun p =>
    T6.tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, T6.R • oaiEuc2Iso p.1.2.1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  let t_lo : ℝ := max T6.t₀ (1 / 4)
  have htlo_lt : t_lo < 1 / 2 := max_lt T6.t₀_lt (by norm_num)
  let B_col : Set outerCollarAnnulus := {p | t_lo ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ ≤ 1 / 2}
  have hBcol_cl : IsClosed B_col :=
    (isClosed_le continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm).inter
      (isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm continuous_const)
  have hzcol_L : ∀ p ∈ B_col, z_col p ∈ T6.L ∧ T6.Φ (z_col p) = T6.collar.collarMap p := fun p hp =>
    T6.product_eq p ((le_max_left _ _).trans hp.1) hp.2
  have hzcol_cont : ContinuousOn z_col B_col := by
    have hmemV : ∀ p ∈ B_col, T6.collar.collarMap p ∈ T6.Φ '' T6.W := fun p hp =>
      ⟨z_col p, T6.base_sub (Or.inr (hzcol_L p hp).1), (hzcol_L p hp).2⟩
    let g : B_col → complexTwoSpace := fun p =>
      (T6.chart ⟨T6.collar.collarMap p.1, hmemV p.1 p.2⟩).1
    have hg_cont : Continuous g :=
      continuous_subtype_val.comp (T6.chart.continuous.comp
        ((T6.collar.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk fun p => hmemV p.1 p.2))
    have hg_eq : ∀ p : B_col, g p = z_col p.1 := fun p => by
      have h1 : T6.Φ (g p) = T6.collar.collarMap p.1 := by
        dsimp only [g]; rw [T6.chart_eq]; exact congrArg Subtype.val (T6.chart.symm_apply_apply _)
      exact T6.injective (T6.chart ⟨T6.collar.collarMap p.1, hmemV p.1 p.2⟩).2
        (T6.base_sub (Or.inr (hzcol_L p.1 p.2).1)) (h1.trans (hzcol_L p.1 p.2).2.symm)
    rw [continuousOn_iff_continuous_domRestrict]
    convert hg_cont using 1
    funext p; exact (hg_eq p).symm
  -- On `‖p.1.1‖ = 1/2`, `z_col p ∉ K_hi` by `T6.base_clear` and `T6.injective`.
  let Bad : Set outerCollarAnnulus := B_col ∩ z_col ⁻¹' K_hi
  have hBad_cl : IsClosed Bad := by
    have hcont_r : Continuous (B_col.domRestrict z_col) := continuousOn_iff_continuous_domRestrict.mp hzcol_cont
    have hcl_sub : IsClosed ((B_col.domRestrict z_col) ⁻¹' K_hi) := hKhi_cpt.isClosed.preimage hcont_r
    have : CompactSpace B_col := isCompact_iff_compactSpace.mp hBcol_cl.isCompact
    have hcpt_sub : IsCompact ((B_col.domRestrict z_col) ⁻¹' K_hi) := hcl_sub.isCompact
    have hEq : Bad = Subtype.val '' ((B_col.domRestrict z_col) ⁻¹' K_hi) := by
      ext p; constructor
      · rintro ⟨hpB, hpK⟩; exact ⟨⟨p, hpB⟩, hpK, rfl⟩
      · rintro ⟨⟨p, hpB⟩, hpK, rfl⟩; exact ⟨hpB, hpK⟩
    rw [hEq]; exact (hcpt_sub.image continuous_subtype_val).isClosed
  have hBad_lt : ∀ p ∈ Bad, ‖(p.1.1 : Euc2)‖ < 1 / 2 := by
    intro p ⟨hpB, hpK⟩
    refine lt_of_le_of_ne hpB.2 fun hEq => ?_
    have hhalf : p ∈ outerCollarClosedHalf := le_of_eq hEq.symm
    have hΦmem : T6.Φ (z_col p) ∈ T6.Φ '' T6.tower.interiorSupport :=
      ⟨z_col p, hKhi_sub_int hpK, rfl⟩
    rw [(hzcol_L p hpB).2] at hΦmem
    exact Set.disjoint_left.mp T6.base_clear hΦmem ⟨p, hhalf, rfl⟩
  have hδ_ex : ∃ t₀' : ℝ, t_lo ≤ t₀' ∧ t₀' < 1 / 2 ∧
      ∀ p ∈ Bad, ‖(p.1.1 : Euc2)‖ < t₀' := by
    by_cases hne : Bad.Nonempty
    · obtain ⟨p₀, hp₀, hmax⟩ := hBad_cl.isCompact.exists_isMaxOn hne
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm.continuousOn
      have hlt : ‖(p₀.1.1 : Euc2)‖ < 1 / 2 := hBad_lt p₀ hp₀
      refine ⟨max t_lo ((‖(p₀.1.1 : Euc2)‖ + 1 / 2) / 2), le_max_left _ _,
        max_lt htlo_lt (by linarith), fun p hp => ?_⟩
      have hle : ‖(p.1.1 : Euc2)‖ ≤ ‖(p₀.1.1 : Euc2)‖ := hmax hp
      exact lt_of_le_of_lt hle (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    · refine ⟨t_lo, le_rfl, htlo_lt, fun p hp => (hne ⟨p, hp⟩).elim⟩
  obtain ⟨t₀', htlo_le, ht₀'_lt, hBad_bound⟩ := hδ_ex
  let B_min : Set outerCollarAnnulus := {p | t₀' ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ ≤ 1 / 2}
  have hBmin_sub : B_min ⊆ B_col := fun p hp => ⟨htlo_le.trans hp.1, hp.2⟩
  have hBmin_cpt : IsCompact B_min :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm).inter
      (isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm continuous_const)).isCompact
  let L_min : Set complexTwoSpace := z_col '' B_min
  refine ⟨t₀', L_min, (le_max_left _ _).trans htlo_le, ht₀'_lt,
    hBmin_cpt.image_of_continuousOn (hzcol_cont.mono hBmin_sub),
    ?_, ?_, fun p h1 h2 => ⟨⟨p, ⟨h1, h2⟩, rfl⟩, (hzcol_L p (hBmin_sub ⟨h1, h2⟩)).2⟩⟩
  · rintro _ ⟨p, hp, rfl⟩; exact (hzcol_L p (hBmin_sub hp)).1
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    linarith [hp.1, hBad_bound p ⟨hBmin_sub hp, hmem⟩]

end MinimalCollarL

/-! ## Section 2 — Globally Injective Lift of Embedded Model Disks & Closed-Form Polar Inverse Glue -/

section EmbeddedModelDiskGlue

/-- Lift any embedded framed disk `d : ambientSelfMap` (`DiffeoOn d (zeroSlice closedUnitDisk)`,
`SameBoundaryGerm d g.chart`) into a globally framing-injective `SmoothCap4D b` in `Euc4` (`K = ∅`). -/
theorem p1bStep3_embeddedDisk_to_smoothCap
    (g : FramedCircle) (d : ambientSelfMap)
    (hd_dif : DiffeoOn d (zeroSlice closedUnitDisk))
    (hd_germ : SameBoundaryGerm d g.chart)
    {U_d : Set complexTwoSpace} (hUd_open : IsOpen U_d)
    (hd_open : d '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_d)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ ρ_max : ℝ, 0 < ρ_max ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary Euc4 (∅ : Set Euc4)} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = complexTwoToEuc4CLE_A8 (g.chart
              (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
          ∃ C : SmoothCap4D b,
            Function.Injective C.disc.framing ∧
            (∀ p : StandardHandle,
              C.disc.framing p = complexTwoToEuc4CLE_A8 (d
                (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
            (∀ p : StandardHandle, (p.1 : Euc2) ∈ OpenD2 →
              d (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))) ∈ U_d ∨
              (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                d (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))) =
                  g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) := by
  classical
  have hKd_cpt : IsCompact (zeroSlice closedUnitDisk) :=
    isCompact_closedUnitDisk.prod isCompact_singleton
  obtain ⟨O_d0, hOd0_open, hKd_Od0, hOd0_emb⟩ := hd_dif.embeddingOn.extends_to_open hKd_cpt
  let O_d : Set complexTwoSpace := {x ∈ O_d0 | LocalDiffeoAt d x}
  have hOd_open : IsOpen O_d := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    filter_upwards [hOd0_open.mem_nhds hx.1, hx.2.near] with y hy hld
    exact ⟨hy, hld⟩
  have hKd_Od : zeroSlice closedUnitDisk ⊆ O_d := fun x hx => ⟨hKd_Od0 hx, hd_dif.localDiffeoAt x hx⟩
  have hOd_inj : InjOn d O_d := hOd0_emb.injOn.mono fun _ h => h.1
  obtain ⟨ρ_d, hρd_pos, hρd_thick⟩ := hKd_cpt.exists_thickening_subset_open hOd_open hKd_Od
  obtain ⟨V_g, hVg_open, hatt_Vg, hVg_eq⟩ := _root_.mem_nhdsSet_iff_exists.mp hd_germ
  obtain ⟨ε_g0, hεg0_pos, hεg0_thick⟩ :=
    (isCompact_unitCircleSet.prod isCompact_singleton).exists_thickening_subset_open hVg_open
      (zeroSlice_unitCircleSet ▸ hatt_Vg)
  let ε_g : ℝ := min (η / 8) (min (ε_g0 / 8) (ρ_d / 8))
  have hεg_pos : 0 < ε_g := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεg_lt_η : ε_g ≤ η / 8 := min_le_left _ _
  have hεg_lt_ε0 : ε_g ≤ ε_g0 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  let K_in : Set complexTwoSpace := closedBall (0 : ℂ) (1 - ε_g / 2) ×ˢ ({(0 : ℂ)} : Set ℂ)
  have hKin_cpt : IsCompact K_in := (isCompact_closedBall _ _).prod isCompact_singleton
  have hKin_sub_Od : K_in ⊆ O_d := fun ⟨z, w⟩ ⟨hz, hw⟩ => by
    have hw0 : w = 0 := hw; subst hw0
    exact hKd_Od ⟨mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith)), rfl⟩
  have hKin_sub_Ud : K_in ⊆ O_d ∩ d ⁻¹' U_d := fun ⟨z, w⟩ ⟨hz, hw⟩ => by
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hKin_sub_Od ⟨hz, rfl⟩, hd_open ⟨(z, 0), ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt
      (mem_closedBall_zero_iff.mp hz) (by linarith)), rfl⟩, rfl⟩⟩
  have hOdUd_open : IsOpen (O_d ∩ d ⁻¹' U_d) := by
    have hcont : ContinuousOn d O_d := fun x hx => hx.2.smoothAt.continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage hOd_open hUd_open
  obtain ⟨ρ_in, hρin_pos, hρin_thick⟩ := hKin_cpt.exists_thickening_subset_open hOdUd_open hKin_sub_Ud
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  let ρ_max : ℝ := min (η / 8) (min (1 / (4 * C_η)) (min ((1 - η / 2) / 2)
    (min (ρ_d / 8) (min (ε_g / 4) (ρ_in / 8)))))
  have hρmax_pos : 0 < ρ_max :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  refine ⟨ρ_max, hρmax_pos, fun ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq => ?_⟩
  have hρ_η : ρ_base < η / 8 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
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
  let U_dom : Set Euc4 := U_pol ∩ baseCoord ⁻¹' O_d
  have hUdom_open : IsOpen U_dom := hbc_cd.continuousOn.isOpen_inter_preimage hU_pol_open hOd_open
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
  let F : Euc4 → Euc4 := fun z => complexTwoToEuc4CLE_A8 (d (baseCoord z))
  have hF_cd : ContDiffOn ℝ ∞ F U_dom := fun z hz => by
    have hd_cd : ContDiffAt ℝ ∞ d (baseCoord z) := hz.2.2.flat.smoothNear.contDiffAt
    exact (complexTwoToEuc4CLE_A8.contDiff.contDiffAt.comp _
      (hd_cd.comp z (hbc_cd.contDiffAt (hU_pol_open.mem_nhds hz.1)))).contDiffWithinAt
  have hF_bij : ∀ z ∈ U_dom, Function.Bijective (fderiv ℝ F z) := fun z hz => by
    have hreg_d := hz.2.2.flat
    have hd_cd : ContDiffAt ℝ ∞ d (baseCoord z) := hreg_d.smoothNear.contDiffAt
    have h1 := (hbc_cd.contDiffAt (hU_pol_open.mem_nhds hz.1)).differentiableAt (by simp)
    have h2 := hd_cd.differentiableAt (by simp)
    have h3 := complexTwoToEuc4CLE_A8.differentiableAt (x := d (baseCoord z))
    change Function.Bijective (fderiv ℝ ((⇑complexTwoToEuc4CLE_A8 ∘ d) ∘ baseCoord) z)
    rw [fderiv_comp z (h3.comp (baseCoord z) h2) h1, fderiv_comp (baseCoord z) h3 h2]
    have hld_bij : Function.Bijective (fderiv ℝ d (baseCoord z)) := by
      obtain ⟨e_d, he_d⟩ := hreg_d.2
      rw [he_d.fderiv]; exact e_d.bijective
    have hcle_fd : fderiv ℝ (⇑complexTwoToEuc4CLE_A8) (d (baseCoord z)) =
        complexTwoToEuc4CLE_A8.toContinuousLinearMap :=
      complexTwoToEuc4CLE_A8.toContinuousLinearMap.fderiv
    rw [hcle_fd]
    exact complexTwoToEuc4CLE_A8.bijective.comp (hld_bij.comp (hbc_bij z hz.1))
  have hF_inj_handle : Set.InjOn F (handleToEuc4 '' (univ : Set StandardHandle)) := by
    rintro _ ⟨p₁, -, rfl⟩ _ ⟨p₂, -, rfl⟩ hEq
    have h1 := hOd_inj (hHandle_sub ⟨p₁, mem_univ _, rfl⟩).2 (hHandle_sub ⟨p₂, mem_univ _, rfl⟩).2
      (complexTwoToEuc4CLE_A8.injective hEq)
    have hv1 : |(euc4ToEuc2Prod (TW (handleToEuc4 p₁))).2 1| ≤ 3 / 2 := by
      rw [hTW_snd]; exact le_of_lt (hHandle_sub ⟨p₁, mem_univ _, rfl⟩).1
    have hv2 : |(euc4ToEuc2Prod (TW (handleToEuc4 p₂))).2 1| ≤ 3 / 2 := by
      rw [hTW_snd]; exact le_of_lt (hHandle_sub ⟨p₂, mem_univ _, rfl⟩).1
    exact hTW_inj (hpol_inj hv1 hv2 h1)
  -- Outer zone `1 - ε_g / 2 ≤ ‖p.1‖` maps into `V_g`, inner zone `< 1 - ε_g / 2` maps into `U_d`.
  have hZone : ∀ p : StandardHandle,
      (‖(p.1 : Euc2)‖ < 1 - ε_g / 2 → d (baseCoord (handleToEuc4 p)) ∈ U_d) ∧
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
      have h2 : ‖(baseCoord (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := by rw [hbc_eq]; exact hbd.2.1
      have hmem : baseCoord (handleToEuc4 p) ∈ O_d ∩ d ⁻¹' U_d :=
        hρin_thick (Metric.mem_thickening_iff.mpr ⟨((baseCoord (handleToEuc4 p)).1, 0),
          ⟨mem_closedBall_zero_iff.mpr h1, rfl⟩, by
            rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
            linarith [h2, hρ_in8]⟩)
      exact hmem.2
    · intro hge
      have hgt_half : 1 - η / 2 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ := by
        rw [hTW_norm]; simpa [handleToEuc4] using (by linarith : 1 - η / 2 < ‖(p.1 : Euc2)‖)
      have hge_rad : 1 - ε_g / 2 - ρ_base ≤ ‖(baseCoord (handleToEuc4 p)).1‖ := by
        dsimp only [baseCoord]; rw [p1bStep3_polarCollarMap_eq_outer hgt_half]
        have hch := p1bStep3_collarChi_mem_Icc η ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖
        have hcos := Real.cos_le_one ((euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1 / 8)
        have hprod : p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ *
            Real.cos ((euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1 / 8) ≤ 1 := by nlinarith [hch.1, hch.2, hcos]
        have hpos_r : 0 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ -
            ρ_base * p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ *
              Real.cos ((euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1 / 8) := by nlinarith
        dsimp only [p1bStep3_radNorm2D]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le (by linarith)),
          LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
        have hnorm_ge : 1 - ε_g / 2 ≤ ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ := by
          rw [hTW_norm]; simpa [handleToEuc4] using hge
        nlinarith
      have h1_le : ‖(baseCoord (handleToEuc4 p)).1‖ ≤ 1 := by rw [hbc_eq]; exact hbd.1.trans hu_le
      have hrad1 : ‖(radialDirection (baseCoord (handleToEuc4 p)).1).val‖ = 1 := unitSphere.unit _
      have hdist1 : dist (baseCoord (handleToEuc4 p)).1 (radialDirection (baseCoord (handleToEuc4 p)).1).val =
          |‖(baseCoord (handleToEuc4 p)).1‖ - 1| := by
        rw [dist_eq_norm]
        have hsc := scale_radialDirection (baseCoord (handleToEuc4 p)).1
        have hsub : (baseCoord (handleToEuc4 p)).1 - (radialDirection (baseCoord (handleToEuc4 p)).1).val =
            (‖(baseCoord (handleToEuc4 p)).1‖ - 1) • (radialDirection (baseCoord (handleToEuc4 p)).1).val := by
          rw [sub_smul, one_smul, hsc]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
      have h2_le : ‖(baseCoord (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := by rw [hbc_eq]; exact hbd.2.1
      have hmemVg : baseCoord (handleToEuc4 p) ∈ V_g :=
        hεg0_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection (baseCoord (handleToEuc4 p)).1).val, 0),
          ⟨mem_unitCircleSet.mpr hrad1, rfl⟩, by
            rw [Prod.dist_eq, hdist1, dist_zero_right, abs_of_nonpos (by linarith [h1_le])]
            exact max_lt (by linarith [hge_rad, hρ_εg4, hεg_lt_ε0]) (by linarith [h2_le, hρ_εg4, hεg_lt_ε0])⟩)
      exact ⟨hmemVg, hVg_eq hmemVg⟩
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUdom_open hHandle_sub hF_cd.contMDiffOn
  have hE_inj : Function.Injective (fun p : StandardHandle => E_glob (handleToEuc4 p)) := by
    intro p₁ p₂ hEq
    dsimp only at hEq
    rw [hE_eq p₁, hE_eq p₂] at hEq
    exact isEmbedding_handleToEuc4.injective (hF_inj_handle ⟨p₁, mem_univ _, rfl⟩ ⟨p₂, mem_univ _, rfl⟩ hEq)
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := by
    intro p
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)] F := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simpa [Function.comp_def] using hw
    rw [hev.fderiv_eq]; exact hF_bij _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)
  let D_disc : CInfFramedDisc b :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change E_glob (handleToEuc4 p.1) = b.map p
        rw [hE_eq p.1, hb_eq p]; dsimp only [F]
        have hge : 1 - ε_g / 2 ≤ ‖(p.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith
        rw [((hZone p.1).2 hge).2]
      disjoint_K := disjoint_empty _
      locally_injective := fun p => ⟨univ, univ_mem, fun q₁ _ q₂ _ hEq => hE_inj hEq⟩
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  have hopen_disj : Disjoint (D_disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
    have hEq' : D_disc.framing p = D_disc.framing q.1 := hEq.symm.trans (D_disc.agrees_boundary q).symm
    have hpeq : p = q.1 := hE_inj hEq'
    have hlt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    have heq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [hpeq, heq1] at hlt1; exact lt_irrefl 1 hlt1
  refine ⟨⟨D_disc, hE_bij, hopen_disj⟩, hE_inj, fun p => hE_eq p, fun p _ => ?_⟩
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - ε_g / 2
  · exact Or.inl ((hZone p).1 hlt)
  · push Not at hlt; exact Or.inr ⟨by linarith, ((hZone p).2 hlt).2⟩

end EmbeddedModelDiskGlue

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_t6_shrink_collar_L
#print axioms Poincare4DModern.Core.p1bStep3_embeddedDisk_to_smoothCap
