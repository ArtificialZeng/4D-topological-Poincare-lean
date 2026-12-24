import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Cap7GenPos4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_LiftTowerToGrope4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Pi1NullFill4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Unconditional Stage-0 Preparation (`OAI_SwarmP1BDirect_Step3_Stage0Prep4D`)

Bundles the unconditional Stage-0 preprocessing for any `C1 : P1BDirectOneStoreyCappedTowerV2 D H5`,
actively wiring already-gated Step 3 component lemmas:
- **`p1bStep3_exists_minimal_collar_L`**: shrinks `T6.L` to a compact collar `L_min ⊆ T6.L`
  (`T6.t₀ ≤ t₀' < 1/2`) strictly disjoint from `⋃ i₁, (dec.h₁ i₁).support`.
- **`p1bStep3_lift_stage2_child_modeI`**: executes gated **`p1bStep3_lift_oaiTower_step`** (×3:
  Stages 5 → 4 → 3) over `p1bStep3_lift_oaiStage6_inner` to produce internal height-3 polar lifts
  inside `U_box ⊆ T6.W ⊆ H5.U k` (`E_caps = E_open = ∅`).
- **`p1bStep3_tower_inessential_with_caps`**: executes gated
  **`p1bStep3_tower_hasInessentialNeighborhood`** inside a 3-hop `OG.obstacleWExt`-avoiding open
  room `W_pi1 k ⊇ T6.Φ '' T6.W ∪ ⋃ t, range cap7_gp.core`.
- **`p1bStep3_build_stage0`**: combines `p1bStep3_cap7_global_transverse`, gated
  **`p1bStep3_stage6_embedded_modelDisk`**, `p1bStep3_lift_stage2_child_modeI`, and
  `p1bStep3_tower_inessential_with_caps` with ZERO open hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Stage0Wiring

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Symmetric `m`-hop `< p1bEps1 ε` chain from `x` to `y` in `(M, r)`. -/
def P1BStep3SymEps1Chain (r : M → HalfLine) (ε : ControlRadius) (m : ℕ) (x y : M) : Prop :=
  ∃ p : Fin (m + 1) → M,
    p 0 = x ∧
    p ⟨m, Nat.lt_succ_self m⟩ = y ∧
    (∀ i : Fin m, dist (r (p i.castSucc)) (r (p i.succ)) < p1bEps1 ε (r (p i.castSucc))) ∧
    (∀ i : Fin m, dist (r (p i.succ)) (r (p i.castSucc)) < p1bEps1 ε (r (p i.succ)))

/-- **Unconditional Minimal Collar Lemma (`p1bStep3_exists_minimal_collar_L`)**. -/
theorem p1bStep3_exists_minimal_collar_L
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) :
    ∃ (t₀' : ℝ) (L_min : Set complexTwoSpace),
      T6.t₀ ≤ t₀' ∧ t₀' < 1 / 2 ∧
      IsCompact L_min ∧ L_min ⊆ T6.L ∧
      Disjoint L_min (⋃ i₁ : dec.r₁.Outlet, (dec.h₁ i₁).support) ∧
      (∀ p : outerCollarAnnulus, t₀' ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
        let z := T6.tower.attachingBoundary.chart
          ((2 : ℝ) • oaiEuc2Iso p.1.1.1, T6.R • oaiEuc2Iso p.1.2.1)
        z ∈ L_min ∧ T6.Φ z = T6.collar.collarMap p) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have : Finite dec.r₁.Outlet := inferInstance
  let t_lo : ℝ := max T6.t₀ (1 / 4)
  have htlo_ge : T6.t₀ ≤ t_lo := le_max_left _ _
  have htlo_lt : t_lo < 1 / 2 := max_lt T6.t₀_lt (by norm_num)
  let Slab : Set outerCollarAnnulus := {p | t_lo ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ ≤ 1 / 2}
  have hnorm_c : Continuous (fun p : outerCollarAnnulus => ‖(p.1.1 : Euc2)‖) :=
    continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have hSlab_cl : IsClosed Slab :=
    (isClosed_le continuous_const hnorm_c).inter (isClosed_le hnorm_c continuous_const)
  let zOf : outerCollarAnnulus → complexTwoSpace := fun p =>
    T6.tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, T6.R • oaiEuc2Iso p.1.2.1)
  have hz_mem : ∀ p ∈ Slab, zOf p ∈ T6.L ∧ T6.Φ (zOf p) = T6.collar.collarMap p :=
    fun p hp => T6.product_eq p (htlo_ge.trans hp.1) hp.2
  have hz_cont : ContinuousOn zOf Slab := by
    rw [continuousOn_iff_continuous_domRestrict]
    let gV : Slab → (T6.Φ '' T6.W) := fun p =>
      ⟨T6.collar.collarMap p.1,
        ⟨zOf p.1, T6.base_sub (Or.inr (hz_mem p.1 p.2).1), (hz_mem p.1 p.2).2⟩⟩
    have hgV_c : Continuous gV :=
      (T6.collar.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
    have hEq : Slab.domRestrict zOf = fun p : Slab => (T6.chart (gV p)).1 := by
      funext p
      have hW : zOf p.1 ∈ T6.W := T6.base_sub (Or.inr (hz_mem p.1 p.2).1)
      have hsub : gV p = T6.chart.symm ⟨zOf p.1, hW⟩ :=
        Subtype.ext ((hz_mem p.1 p.2).2.symm.trans (T6.chart_eq ⟨zOf p.1, hW⟩))
      change zOf p.1 = (T6.chart (gV p)).1
      rw [hsub, Homeomorph.apply_symm_apply]
    rw [hEq]
    exact continuous_subtype_val.comp (T6.chart.continuous.comp hgV_c)
  let H_ch : Set complexTwoSpace := ⋃ i₁ : dec.r₁.Outlet, (dec.h₁ i₁).support
  have hH_cl : IsClosed H_ch := (isCompact_iUnion fun i₁ => (dec.h₁ i₁).compact_support).isClosed
  have hH_int : H_ch ⊆ T6.tower.interiorSupport := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨i₁, hxi⟩
    have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
    have hsup : x ∈ T6.tower.support := by
      rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ hxi
    refine ⟨hsup, fun hb => ?_⟩
    rw [dec.eq₁] at hb
    have hr1 : x ∈ dec.r₁.support := subset_union_left (dec.r₁.surface.attachingBoundary_subset_image hb)
    have hcont : x ∈ (dec.h₁ i₁).attachingBoundary.support := (ha₁.contact i₁) ▸ ⟨hr1, hxi⟩
    rw [(ha₁.entry i₁).framedCircle_image_eq] at hcont
    exact (dec.r₁.surface.outgoingBoundary_subset_interior i₁.1 hcont).2 hb
  have hHalf_clear : ∀ p ∈ Slab, ‖(p.1.1 : Euc2)‖ = 1 / 2 → zOf p ∉ H_ch := by
    intro p hp hhalf hzH
    have hΦ : T6.Φ (zOf p) = T6.collar.collarMap p := (hz_mem p hp).2
    have hcol : T6.collar.collarMap p ∈ T6.collar.collarMap '' outerCollarClosedHalf :=
      ⟨p, by change (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; linarith, rfl⟩
    exact Set.disjoint_left.mp T6.base_clear ⟨zOf p, hH_int hzH, hΦ⟩ hcol
  let Bad : Set outerCollarAnnulus := Slab ∩ zOf ⁻¹' H_ch
  have hBad_cl : IsClosed Bad := hz_cont.preimage_isClosed_of_isClosed hSlab_cl hH_cl
  have hpick : ∃ t₀' : ℝ, t_lo ≤ t₀' ∧ t₀' < 1 / 2 ∧
      ∀ p : outerCollarAnnulus, t₀' ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 → zOf p ∉ H_ch := by
    by_cases hne : Bad.Nonempty
    · obtain ⟨p_max, hp_bad, hp_ge⟩ := hBad_cl.isCompact.exists_isMaxOn hne hnorm_c.continuousOn
      have hlt : ‖(p_max.1.1 : Euc2)‖ < 1 / 2 :=
        lt_of_le_of_ne hp_bad.1.2 (fun heq => hHalf_clear p_max hp_bad.1 heq hp_bad.2)
      refine ⟨(‖(p_max.1.1 : Euc2)‖ + 1 / 2) / 2, by linarith [hp_bad.1.1], by linarith,
        fun p hlo hhi hzH => ?_⟩
      have hle : ‖(p.1.1 : Euc2)‖ ≤ ‖(p_max.1.1 : Euc2)‖ :=
        hp_ge ⟨⟨by linarith [hp_bad.1.1], hhi⟩, hzH⟩
      linarith
    · exact ⟨t_lo, le_rfl, htlo_lt, fun p hlo hhi hzH => hne ⟨p, ⟨hlo, hhi⟩, hzH⟩⟩
  obtain ⟨t₀', ht0_lo, ht0_lt, ht0_clear⟩ := hpick
  let Slab' : Set outerCollarAnnulus := {p | t₀' ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ ≤ 1 / 2}
  have hSlab'_sub : Slab' ⊆ Slab := fun _ hp => ⟨ht0_lo.trans hp.1, hp.2⟩
  have hSlab'_cpt : IsCompact Slab' :=
    ((isClosed_le continuous_const hnorm_c).inter (isClosed_le hnorm_c continuous_const)).isCompact
  refine ⟨t₀', zOf '' Slab', htlo_ge.trans ht0_lo, ht0_lt,
    hSlab'_cpt.image_of_continuousOn (hz_cont.mono hSlab'_sub),
    by rintro _ ⟨p, hp, rfl⟩; exact (hz_mem p (hSlab'_sub hp)).1,
    Set.disjoint_left.mpr (by rintro _ ⟨p, hp, rfl⟩; exact ht0_clear p hp.1 hp.2),
    fun p hlo hhi => ⟨⟨p, ⟨hlo, hhi⟩, rfl⟩, (hz_mem p (hSlab'_sub ⟨hlo, hhi⟩)).2⟩⟩

/-- **Unconditional Mode-I Height-3 Polar Lift of Every Stage-2 Child (`p1bStep3_lift_stage2_child_modeI`)**:
Actively wires gated **`p1bStep3_lift_oaiTower_step`** (3×: Stages 5 → 4 → 3) over
`p1bStep3_lift_oaiStage6_inner` inside `U_box ⊆ T6.W ⊆ H5.U k` (`E_caps = E_open = ∅`). -/
theorem p1bStep3_lift_stage2_child_modeI
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_box : Set complexTwoSpace}
    (hU_o : IsOpen U_box) (hU_W : U_box ⊆ T6.W)
    (hU_int : (dec.h₂ i₁ i₂).interiorSupport ⊆ U_box)
    (hU_disj : Disjoint U_box (dec.h₂ i₁ i₂).attachingBoundary.support) :
    P1BStep3PolarLiftSpec (K := OG.obstacleWExt) 3
      (dec.h₂ i₁ i₂).attachingBoundary T6.W U_box T6.Φ ∅ ∅ := by
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ (i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ (i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₃).sub i₄
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hs₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).support ⊆ T6.W :=
    dec.eq₃ i₁ i₂ ▸ (Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂
  have hStep3 := p1bStep3_lift_oaiTower_step (K := OG.obstacleWExt) (d := 2)
    (dec.r₃ i₁ i₂) (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂; exact ⟨x.1, x.2⟩)
    (dec.h₃ i₁ i₂) ha₃ T6.openW T6.smooth T6.regular T6.injective hs₃ hW_obs
    hU_o hU_W (dec.eq₃ i₁ i₂ ▸ hU_int) (by simpa [dec.eq₃ i₁ i₂] using hU_disj)
    (fun _ => ∅) (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => Subset.rfl)
    (fun _ => empty_disjoint _) (fun _ _ _ => empty_disjoint _)
    (fun i₃ U₃ hU₃_o hU₃_sub hU₃_int hU₃_disj => by
      have hs₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).support ⊆ T6.W :=
        dec.eq₄ i₁ i₂ i₃ ▸ (Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hs₃
      have hStep4 := p1bStep3_lift_oaiTower_step (K := OG.obstacleWExt) (d := 1)
        (dec.r₄ i₁ i₂ i₃) (by obtain ⟨x⟩ := dec.ne₄ i₁ i₂ i₃; exact ⟨x.1, x.2⟩)
        (dec.h₄ i₁ i₂ i₃) (ha₄ i₃) T6.openW T6.smooth T6.regular T6.injective hs₄ hW_obs
        hU₃_o (hU₃_sub.trans hU_W) (dec.eq₄ i₁ i₂ i₃ ▸ hU₃_int)
        (by simpa [dec.eq₄ i₁ i₂ i₃] using hU₃_disj)
        (fun _ => ∅) (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => Subset.rfl)
        (fun _ => empty_disjoint _) (fun _ _ _ => empty_disjoint _)
        (fun i₄ U₄ hU₄_o hU₄_sub hU₄_int hU₄_disj => by
          have hs₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).support ⊆ T6.W :=
            dec.eq₅ i₁ i₂ i₃ i₄ ▸ (Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄).trans hs₄
          have hStep5 := p1bStep3_lift_oaiTower_step (K := OG.obstacleWExt) (d := 0)
            (dec.r₅ i₁ i₂ i₃ i₄) (by obtain ⟨x⟩ := dec.ne₅ i₁ i₂ i₃ i₄; exact ⟨x.1, x.2⟩)
            (dec.h₅ i₁ i₂ i₃ i₄) (ha₅ i₃ i₄) T6.openW T6.smooth T6.regular T6.injective hs₅ hW_obs
            hU₄_o (hU₄_sub.trans (hU₃_sub.trans hU_W))
            (dec.eq₅ i₁ i₂ i₃ i₄ ▸ hU₄_int) (by simpa [dec.eq₅ i₁ i₂ i₃ i₄] using hU₄_disj)
            (fun _ => ∅) (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => Subset.rfl)
            (fun _ => empty_disjoint _) (fun _ _ _ => empty_disjoint _)
            (fun i₅ U₅ hU₅_o hU₅_sub hU₅_int hU₅_disj => by
              have hEq6 := dec.eq₆ i₁ i₂ i₃ i₄ i₅
              have hr₆_W : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ T6.W :=
                (Tower.stage (dec.h₆ i₁ i₂ i₃ i₄ i₅)).trans
                  ((hEq6 ▸ Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅).trans hs₅)
              have hr₆_int : (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ U₅ := by
                intro x hx
                have hx' := (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport_eq ▸ hx
                apply hU₅_int
                rw [hEq6]
                exact ⟨Tower.stage _ hx'.1, hx'.2⟩
              have hres := p1bStep3_lift_oaiStage6_inner (K := OG.obstacleWExt)
                (dec.r₆ i₁ i₂ i₃ i₄ i₅) T6.openW T6.smooth T6.regular T6.injective hr₆_W hW_obs
                hU₅_o (hU₅_sub.trans (hU₄_sub.trans (hU₃_sub.trans hU_W))) hr₆_int
                (by simpa [hEq6] using hU₅_disj)
              simpa [hEq6] using hres)
          simpa [dec.eq₅ i₁ i₂ i₃ i₄] using hStep5)
      simpa [dec.eq₄ i₁ i₂ i₃] using hStep4)
  simpa [dec.eq₃ i₁ i₂] using hStep3

/-- **Unconditional Intrinsic `π₁`-Nullity with Level-7 Caps (`p1bStep3_tower_inessential_with_caps`)**:
Actively wires gated **`p1bStep3_tower_hasInessentialNeighborhood`** inside a 3-hop
`OG.obstacleWExt`-avoiding open room `W_pi1`. -/
theorem p1bStep3_tower_inessential_with_caps
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (cap7 : ∀ t : T6.tower.Terminal,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t))
    (hCap_obs : ∀ t, Disjoint (range (cap7 t).disc.disc.framing) OG.obstacleWExt)
    (hCap_small : ∀ t, HasControlDiameter r (p1bEps1 ε) (range (cap7 t).disc.disc.framing)) :
    ∃ W_pi1 U_in : Set M,
      IsOpen W_pi1 ∧ IsOpen U_in ∧
      W_pi1 ⊆ OG.obstacleWExtᶜ ∧
      T6.Φ '' T6.W ⊆ W_pi1 ∧
      (∀ t, range (cap7 t).disc.disc.core ⊆ W_pi1) ∧
      T6.Φ '' T6.tower.support ⊆ U_in ∧
      U_in ⊆ W_pi1 ∧
      InessentialIn W_pi1 U_in ∧
      (∀ x ∈ W_pi1, P1BStep3SymEps1Chain r ε 3 x (T6.collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  let x₀ := T6.collar.collarMap p1bStep3_t6_anchorCollarPt
  obtain ⟨_, _, hx₀U, _⟩ := p1bStep3_t6_anchor_mem T6
  have hU_eps1 : HasControlDiameter r (p1bEps1 ε) (H5.U k) :=
    hasControlDiameter_mono_radius (p1bStep3_deltaOut_le_eps1 ε) (H5.U_small k)
  let O_t (t : T6.tower.Terminal) : Set M :=
    OG.obstacleWExtᶜ ∩ ⋃ y ∈ range (cap7 t).disc.disc.core,
      {x : M | dist (r x) (r y) < p1bEps1 ε (r x) ∧ dist (r y) (r x) < p1bEps1 ε (r y)}
  have hOt_open (t : T6.tower.Terminal) : IsOpen (O_t t) := by
    refine OG.isClosed_obstacleWExt.isOpen_compl.inter (isOpen_biUnion fun y _ => ?_)
    have hr : Continuous r := P.continuous_r
    have he : Continuous (fun x : M => p1bEps1 ε (r x)) := (p1bEps1 ε).continuous_toFun.comp hr
    exact (isOpen_lt (hr.dist continuous_const) he).inter
      (isOpen_lt (continuous_const.dist hr) continuous_const)
  have hOt_core (t : T6.tower.Terminal) : range (cap7 t).disc.disc.core ⊆ O_t t := fun y hy =>
    ⟨(hCap_obs t).subset_compl_right ((cap7 t).disc.disc.range_core_subset hy),
      mem_iUnion₂.mpr ⟨y, hy, by simp [(p1bEps1 ε).pos]⟩⟩
  let W_pi1 : Set M := T6.Φ '' T6.W ∪ ⋃ t : T6.tower.Terminal, O_t t
  have hW_open : IsOpen W_pi1 := T6.openV.union (isOpen_iUnion hOt_open)
  have hW_ext : W_pi1 ⊆ OG.obstacleWExtᶜ :=
    union_subset (T6.image_sub.trans (H5.U_sub_ext k)) (iUnion_subset fun _ => inter_subset_left)
  have hTerm : ∀ t : T6.tower.Terminal, ∃ F : C(ClosedD2, M),
      range F ⊆ W_pi1 ∧ ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
        T6.Φ ((T6.tower.terminalBoundary t).chart (complexToEuc2CLE_A8.symm z.1, 0)) := by
    intro t
    refine ⟨(cap7 t).disc.disc.core, (hOt_core t).trans ((subset_iUnion O_t t).trans subset_union_right),
      fun z => ?_⟩
    let p : complexTwoSpace := (complexToEuc2CLE_A8.symm z.1, 0)
    have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
      ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, mem_sphere_zero_iff_norm.mp z.2], rfl⟩
    have hcol := (cap7 t).collar.self_of_nhdsSet hp_att
    change T6.Φ ((T6.tower.terminalBoundary t).chart p) =
      (cap7 t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    have hp_euc : complexTwoToEuc4CLE_A8 p =
        handleToEuc4 (boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [p, boundaryS1ToD2, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    rw [hp_euc, (cap7 t).disc.disc.extMap_eq] at hcol
    exact hcol.symm
  obtain ⟨⟨U_in, hUin_o, hSupp_Uin, hUin_W, hIness⟩, _⟩ :=
    p1bStep3_tower_hasInessentialNeighborhood T6.openW T6.openV subset_union_left
      T6.smooth.continuousOn T6.chart T6.chart_eq T6.admissible
      (subset_union_left.trans T6.base_sub) hTerm
  refine ⟨W_pi1, U_in, hW_open, hUin_o, hW_ext, subset_union_left,
    fun t => (hOt_core t).trans ((subset_iUnion O_t t).trans subset_union_right),
    hSupp_Uin, hUin_W, hIness, fun x hx => ?_⟩
  rcases hx with hxV | hxO
  · have hxU : x ∈ H5.U k := T6.image_sub hxV
    refine ⟨![x, x₀, x₀, x₀], rfl, rfl, fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    · exact hU_eps1 x hxU x₀ hx₀U
    · simp [(p1bEps1 ε).pos]
    · simp [(p1bEps1 ε).pos]
    · exact hU_eps1 x₀ hx₀U x hxU
    · simp [(p1bEps1 ε).pos]
    · simp [(p1bEps1 ε).pos]
  · rcases mem_iUnion.mp hxO with ⟨t, -, hxy⟩
    rcases mem_iUnion₂.mp hxy with ⟨y, hy_core, hxy1, hxy2⟩
    let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
    let y_bdy : M := (cap7 t).disc.disc.core (boundaryS1ToD2 z1)
    have hyb_fr : y_bdy ∈ range (cap7 t).disc.disc.framing :=
      (cap7 t).disc.disc.range_core_subset (mem_range_self _)
    have hy_fr : y ∈ range (cap7 t).disc.disc.framing :=
      (cap7 t).disc.disc.range_core_subset hy_core
    have hyb_U : y_bdy ∈ H5.U k := by
      let p : complexTwoSpace := (complexToEuc2CLE_A8.symm z1.1, 0)
      have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
        ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, mem_sphere_zero_iff_norm.mp z1.2], rfl⟩
      have hcol := (cap7 t).collar.self_of_nhdsSet hp_att
      change T6.Φ ((T6.tower.terminalBoundary t).chart p) =
        (cap7 t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
      have hp_euc : complexTwoToEuc4CLE_A8 p =
          handleToEuc4 (boundaryS1ToD2 z1, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        simp [p, boundaryS1ToD2, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
      rw [hp_euc, (cap7 t).disc.disc.extMap_eq] at hcol
      have : y_bdy = T6.Φ ((T6.tower.terminalBoundary t).chart p) := hcol.symm
      rw [this]
      exact T6.image_sub ⟨_, T6.base_sub (Or.inl (T6.tower.outlet_subset t ⟨p, hp_att, rfl⟩)), rfl⟩
    refine ⟨![x, y, y_bdy, x₀], rfl, rfl, fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    · exact hxy1
    · exact hCap_small t y hy_fr y_bdy hyb_fr
    · exact hU_eps1 y_bdy hyb_U x₀ hx₀U
    · exact hxy2
    · exact hCap_small t y_bdy hyb_fr y hy_fr
    · exact hU_eps1 x₀ hx₀U y_bdy hyb_U

/-- Bundled unconditional Stage-0 data constructed from ANY `C1 : P1BDirectOneStoreyCappedTowerV2 D H5`. -/
structure P1BStep3Stage0Data (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) where
  dec : ∀ k, SixLevelTowerDecomp (C1.T6 k).tower
  cap7_gp : ∀ k (t : (C1.T6 k).tower.Terminal),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t)
  cap7_sub : ∀ k t, range (cap7_gp k t).disc.disc.framing ⊆ range (C1.cap7 k t).disc.disc.framing
  cap7_open_base : ∀ k t l, Disjoint
    ((cap7_gp k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (C1.T6 l).baseCarrier
  cap7_foreign_base : ∀ k t l, k ≠ l →
    Disjoint (range (cap7_gp k t).disc.disc.framing) (C1.T6 l).baseCarrier
  cap7_obs : ∀ k t, Disjoint (range (cap7_gp k t).disc.disc.framing) OG.obstacleWExt
  cap7_small : ∀ k t, HasControlDiameter r (p1bEps1 ε) (range (cap7_gp k t).disc.disc.framing)
  cap7_transv : ∀ (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal) (x y : ClosedD2),
    (a, x) ≠ (b, y) → (cap7_gp a.1 a.2).disc.disc.core x = (cap7_gp b.1 b.2).disc.disc.core y →
    ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (cap7_gp a.1 a.2).disc.disc)
      (discCoreMap4D (cap7_gp b.1 b.2).disc.disc) x.1 y.1 ≠ 0 ∧
    IsManifoldTransverseAt 4
      (discCoreMap4D (cap7_gp a.1 a.2).disc.disc)
      (discCoreMap4D (cap7_gp b.1 b.2).disc.disc) x.1 y.1
  cap7_fin : ∀ (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal),
    {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (b, p.2) ∧
      (cap7_gp a.1 a.2).disc.disc.core p.1 = (cap7_gp b.1 b.2).disc.disc.core p.2}.Finite
  cap7_nt : ∀ (a b c : Σ k : OG.κ, (C1.T6 k).tower.Terminal) (x y z : ClosedD2),
    (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
    (cap7_gp a.1 a.2).disc.disc.core x = (cap7_gp b.1 b.2).disc.disc.core y →
    (cap7_gp a.1 a.2).disc.disc.core x ≠ (cap7_gp c.1 c.2).disc.disc.core z
  t₀' : OG.κ → ℝ
  L_min : OG.κ → Set complexTwoSpace
  t₀'_ge : ∀ k, (C1.T6 k).t₀ ≤ t₀' k
  t₀'_lt : ∀ k, t₀' k < 1 / 2
  L_min_cpt : ∀ k, IsCompact (L_min k)
  L_min_sub : ∀ k, L_min k ⊆ (C1.T6 k).L
  prod_min : ∀ k (p : outerCollarAnnulus), t₀' k ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
    let z := (C1.T6 k).tower.attachingBoundary.chart
      ((2 : ℝ) • oaiEuc2Iso p.1.1.1, (C1.T6 k).R • oaiEuc2Iso p.1.2.1)
    z ∈ L_min k ∧ (C1.T6 k).Φ z = (C1.T6 k).collar.collarMap p
  U_priv : ∀ k, {j : (dec k).Stage5Idx // (dec k).isPlus5 j = false} → Set complexTwoSpace
  U_mod' : ∀ k, {t : (C1.T6 k).tower.Terminal // (dec k).isPlusTerminal t = true} → Set complexTwoSpace
  D_parent : ∀ k, {j : (dec k).Stage5Idx // (dec k).isPlus5 j = false} → ambientSelfMap
  U_priv_open : ∀ k j, IsOpen (U_priv k j)
  U_priv_disj_keep : ∀ k j, Disjoint (U_priv k j)
    ((dec k).body5Support ∪ L_min k ∪
      ⋃ jP : {j : (dec k).Stage5Idx // (dec k).isPlus5 j = true}, ((dec k).stage6 jP.1).support)
  U_priv_pw : ∀ k, Pairwise fun j₁ j₂ => Disjoint (U_priv k j₁) (U_priv k j₂)
  U_mod'_open : ∀ k t, IsOpen (U_mod' k t)
  U_mod'_sub : ∀ k t, U_mod' k t ⊆ (C1.T6 k).U_mod t.1
  U_mod'_disk : ∀ k t, (C1.T6 k).D_o t.1 '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod' k t
  U_priv_disj_Umod' : ∀ k j t, Disjoint (U_priv k j) (U_mod' k t)
  D_parent_dif : ∀ k j, DiffeoOn (D_parent k j) (zeroSlice closedUnitDisk)
  D_parent_germ : ∀ k j, SameBoundaryGerm (D_parent k j) ((dec k).stage5OutletCircle j.1).chart
  D_parent_in_U : ∀ k j, D_parent k j '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv k j
  lift_modeI : ∀ k (i₁ : (dec k).r₁.Outlet) (i₂ : ((dec k).r₂ i₁).Outlet)
    {U_box : Set complexTwoSpace},
    IsOpen U_box → U_box ⊆ (C1.T6 k).W →
    ((dec k).h₂ i₁ i₂).interiorSupport ⊆ U_box →
    Disjoint U_box ((dec k).h₂ i₁ i₂).attachingBoundary.support →
    P1BStep3PolarLiftSpec (K := OG.obstacleWExt) 3
      ((dec k).h₂ i₁ i₂).attachingBoundary (C1.T6 k).W U_box (C1.T6 k).Φ ∅ ∅
  W_pi1 : OG.κ → Set M
  U_in : OG.κ → Set M
  W_pi1_open : ∀ k, IsOpen (W_pi1 k)
  U_in_open : ∀ k, IsOpen (U_in k)
  W_pi1_ext : ∀ k, W_pi1 k ⊆ OG.obstacleWExtᶜ
  W_sub_pi1 : ∀ k, (C1.T6 k).Φ '' (C1.T6 k).W ⊆ W_pi1 k
  cap_sub_pi1 : ∀ k t, range (cap7_gp k t).disc.disc.core ⊆ W_pi1 k
  supp_sub_Uin : ∀ k, (C1.T6 k).Φ '' (C1.T6 k).tower.support ⊆ U_in k
  Uin_sub_W : ∀ k, U_in k ⊆ W_pi1 k
  iness : ∀ k, InessentialIn (W_pi1 k) (U_in k)
  W_pi1_hop3 : ∀ k, ∀ x ∈ W_pi1 k,
    P1BStep3SymEps1Chain r ε 3 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)

/-- Keep-set `K_keep k := Stages 1..5 ∪ L_min k ∪ (+)-side Stage 6`. -/
def P1BStep3Stage0Data.K_keep {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) : Set complexTwoSpace :=
  (S0.dec k).body5Support ∪ S0.L_min k ∪
    ⋃ jP : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = true}, ((S0.dec k).stage6 jP.1).support

/-- **Unconditional Stage-0 Constructor (`p1bStep3_build_stage0`)**. -/
theorem p1bStep3_build_stage0 (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    Nonempty (P1BStep3Stage0Data C1) := by
  classical
  let dec (k : OG.κ) := p1bStep3_unpack_sixLevel (C1.T6 k).levels (C1.T6 k).uncapped_nonempty
  obtain ⟨cap7_gp, hsub, hopen, hfor, hobs, hsm, htr, hfin, hnt⟩ := p1bStep3_cap7_global_transverse C1
  have hL := fun k => p1bStep3_exists_minimal_collar_L (C1.T6 k) (dec k)
  choose t₀' L_min ht0_ge ht0_lt hL_cpt hL_sub hL_disj hprod using hL
  have hMD := fun k => p1bStep3_stage6_embedded_modelDisk (C1.T6 k) (dec k) (hL_cpt k) (hL_sub k) (hL_disj k)
  choose U_priv U_mod' D_parent hUp_o hUp_keep hUp_pw hUm_o hUm_sub hUm_d hUp_Um hDp_d hDp_g hDp_U using hMD
  have hPi := fun k => p1bStep3_tower_inessential_with_caps (C1.T6 k) (cap7_gp k) (hobs k) (hsm k)
  choose W_pi1 U_in hW_o hU_o hW_ext hW_sub hc_sub hs_U hU_W hIness hHop using hPi
  exact ⟨{
    dec := dec, cap7_gp := cap7_gp, cap7_sub := hsub, cap7_open_base := hopen,
    cap7_foreign_base := hfor, cap7_obs := hobs, cap7_small := hsm,
    cap7_transv := htr, cap7_fin := hfin, cap7_nt := hnt,
    t₀' := t₀', L_min := L_min, t₀'_ge := ht0_ge, t₀'_lt := ht0_lt,
    L_min_cpt := hL_cpt, L_min_sub := hL_sub, prod_min := hprod,
    U_priv := U_priv, U_mod' := U_mod', D_parent := D_parent,
    U_priv_open := hUp_o, U_priv_disj_keep := hUp_keep, U_priv_pw := hUp_pw,
    U_mod'_open := hUm_o, U_mod'_sub := hUm_sub, U_mod'_disk := hUm_d,
    U_priv_disj_Umod' := hUp_Um, D_parent_dif := hDp_d, D_parent_germ := hDp_g,
    D_parent_in_U := hDp_U,
    lift_modeI := fun k i₁ i₂ _ hUo hUW hUi hUd =>
      p1bStep3_lift_stage2_child_modeI (C1.T6 k) (dec k) i₁ i₂ hUo hUW hUi hUd,
    W_pi1 := W_pi1, U_in := U_in, W_pi1_open := hW_o, U_in_open := hU_o,
    W_pi1_ext := hW_ext, W_sub_pi1 := hW_sub, cap_sub_pi1 := hc_sub,
    supp_sub_Uin := hs_U, Uin_sub_W := hU_W, iness := hIness, W_pi1_hop3 := hHop }⟩

end Stage0Wiring

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_exists_minimal_collar_L
#print axioms Poincare4DModern.Core.p1bStep3_lift_stage2_child_modeI
#print axioms Poincare4DModern.Core.p1bStep3_tower_inessential_with_caps
#print axioms Poincare4DModern.Core.p1bStep3_build_stage0
