import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_SixLevelRim4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_RoomsAndBudgets4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 — Audit Seam Checks & Immediate Sublemma Closures
(`OAI_SwarmP1BDirectV2_Audit_01_SeamCheck4D`)

Machine-checked outputs of `@p1b-auditor` (see `coord_lead/W2/P1B/SWARM_P1B_DIRECT_V2_AUDIT_REPORT.md`):
1. **`audit_p1bStep2Sub1_sixLevelBody_uncond`** (`UNCONDITIONAL`): closes named Step-2 sublemma
   `P1BDirectV2Step2Sub1_SixLevelBody (fun ... => True)` directly from arbitrary `H5` via
   `p1bStep2_exists_rerootedSixLevelExtra`, confirming `∀ H5` in `P1BDirectV2Step2` is NOT too strong.
2. **`audit_p1bStep3Sub2_roomAndOutletPackaging_uncond`** (`UNCONDITIONAL`): closes named Step-3
   sublemma `P1BDirectV2Step3Sub2_RoomAndOutletPackaging` (upgrading `P1BDirectStep3SeparatedCores`
   to `P1BDirectSeparatedSevenLevelPreData`).
3. **`audit_p1bStep3Extra_of_sub1` / `audit_p1bStep3_of_sub1`** (`REDUCTION`): simplifies Step 3
   directly to `P1BDirectV2Step3Sub1_PrecontractAndSeparate` alone.
4. **`P1BDirectV2RouteAExtra2`** + **`audit_p1bStep2_extra_dual_slice`** (`UNCONDITIONAL SUBLEMMA`):
   exact minimal positive Stage-1 `D.Q.dual` slice `Extra2` predicate needed for Route A, verified
   unconditionally on Step 2's compiled `P1BDirectRerootedSixLevelExtra`.
5. **`audit_p1bStep2_b6_dual_clear_admits_2disk_tangency`** (`CONDITIONAL OBSTRUCTION`): formalizes
   Finding W1 — bare `P1BDirectSixLevelBodyFamily` in `WitnessAndSublemmas4D` carries only negative
   `T6_dual_*_clear` fields and admits a full 2-disk collision with `(D.Q.dual k₀).core`.
6. **`audit_p1bStep2_of_rim_caps_exporting_routeA`** (`REDUCTION`): witness-enriched Step-2 reduction
   preserving `P1BDirectRerootedSixLevelRim` internally and exporting `P1BDirectV2RouteAExtra2` into
   `swarm_p1bDirectV2_hP1B_v3_of_witnessChain`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Unconditional Closure of Step 2 Sublemma 2A (`∀ H5` Is Not Too Strong) -/

/-- **UNCONDITIONAL**: Named Step-2 Sublemma 2A (`P1BDirectV2Step2Sub1_SixLevelBody` with trivial
`Extra1 := True`) holds for EVERY `H5 : P1BDirectHeight5GropeFamily D`, witnessing that `∀ H5`
in `P1BDirectV2Step2` is not too strong. -/
theorem audit_p1bStep2Sub1_sixLevelBody_uncond :
    P1BDirectV2Step2Sub1_SixLevelBody (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 _
  let E : ∀ k, P1BDirectRerootedSixLevelExtra D H5 k :=
    fun k => Classical.choice (p1bStep2_exists_rerootedSixLevelExtra D H5 k)
  exact ⟨{
    T6 := fun k => (E k).T6
    T6_dual_foreign_clear := fun k l hne => (E l).dual_foreign_clear k hne
    T6_dual_collar_clear := fun k => (E k).dual_collar_clear
    T6_dual_outside_patch_clear := fun k => (E k).dual_outside_patch_clear
    T6_dual_higher_clear := fun k r₁ h₁ heq i => (E k).dual_higher_clear r₁ h₁ heq i }⟩

/-! ## Section 2 — Unconditional Closure of Step 3 Sublemma 3B (`RoomAndOutletPackaging`) -/

private lemma audit_exists_open_hasControlDiameter_of_compact
    {M : Type*} [MetricSpace M] {r : M → HalfLine} (hr : Continuous r)
    {η : ControlRadius} {A : Set M} (hA_cpt : IsCompact A) (hA_ctrl : HasControlDiameter r η A) :
    ∃ W : Set M, IsOpen W ∧ A ⊆ W ∧ HasControlDiameter r η W := by
  by_cases hne : A.Nonempty
  · let f : M × M → ℝ := fun p => η (r p.1) - dist (r p.1) (r p.2)
    have hf_cont : Continuous f :=
      (η.continuous_toFun.comp (hr.comp continuous_fst)).sub
        ((hr.comp continuous_fst).dist (hr.comp continuous_snd))
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
      (hA_cpt.prod hA_cpt).exists_isMinOn (hne.prod hne) hf_cont.continuousOn
    let m : ℝ := f p₀
    have hm_pos : 0 < m := sub_pos.mpr (hA_ctrl p₀.1 hp₀_mem.1 p₀.2 hp₀_mem.2)
    have hpt : ∀ x ∈ A, ∃ ρ > 0, ∀ x' ∈ Metric.ball x ρ,
        dist (r x') (r x) < m / 4 ∧ |η (r x') - η (r x)| < m / 4 := by
      intro x _
      obtain ⟨ρ₁, hρ₁, h1⟩ :=
        Metric.continuousAt_iff.mp (hr.continuousAt (x := x)) (m / 4) (by positivity)
      obtain ⟨ρ₂, hρ₂, h2⟩ :=
        Metric.continuousAt_iff.mp ((η.continuous_toFun.comp hr).continuousAt (x := x))
          (m / 4) (by positivity)
      refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun x' hx' => ?_⟩
      have hd : dist x' x < min ρ₁ ρ₂ := mem_ball.mp hx'
      exact ⟨h1 (lt_of_lt_of_le hd (min_le_left _ _)),
        by simpa [Real.dist_eq] using h2 (lt_of_lt_of_le hd (min_le_right _ _))⟩
    choose ρ hρ_pos hρ_bound using fun x : A => hpt x.1 x.2
    let W : Set M := ⋃ x : A, Metric.ball x.1 (ρ x)
    refine ⟨W, isOpen_iUnion fun _ => Metric.isOpen_ball,
      fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ_pos ⟨x, hx⟩)⟩, ?_⟩
    intro x' hx' y' hy'
    obtain ⟨x, hxB⟩ := mem_iUnion.mp hx'
    obtain ⟨y, hyB⟩ := mem_iUnion.mp hy'
    have hx := hρ_bound x x' hxB
    have hy := hρ_bound y y' hyB
    have hxy : m ≤ η (r x.1) - dist (r x.1) (r y.1) :=
      hp₀_min (show (x.1, y.1) ∈ A ×ˢ A from ⟨x.2, y.2⟩)
    have hη_le : η (r x.1) - η (r x') < m / 4 := by
      have := (abs_lt.mp hx.2).1; linarith
    linarith [dist_triangle (r x') (r x.1) (r y.1), dist_triangle (r x') (r y.1) (r y'),
      dist_comm (r y.1) (r y'), hx.1, hy.1, hxy, hη_le]
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨∅, isOpen_empty, hne.subset, fun _ hx => hx.elim⟩

private lemma audit_outletDisk_bdy_mem_support
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {U : OG.κ → Set M} {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D U k) (t : T6.tower.Terminal)
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t))
    {u : ClosedD2} (hu1 : ‖(u : Euc2)‖ = 1) :
    F.disc.disc.core u ∈ T6.Φ '' T6.tower.support := by
  let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
  have hp_att : p ∈ attachingCircle :=
    attachingCircle_iff.mpr ⟨by simp only [p, complexToEuc2CLE_A8_symm_norm]; exact hu1, rfl⟩
  have hp_euc : complexTwoToEuc4CLE_A8 p = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
    simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
  have hcol := F.collar.self_of_nhdsSet hp_att
  change T6.Φ ((T6.tower.terminalBoundary t).chart p) =
    F.disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
  rw [hp_euc, F.disc.disc.extMap_eq] at hcol
  exact ⟨_, T6.tower.outlet_subset t ⟨p, hp_att, rfl⟩, hcol⟩

/-- **UNCONDITIONAL**: Named Step-3 Sublemma 3B (`P1BDirectV2Step3Sub2_RoomAndOutletPackaging`)
holds unconditionally: any `P1BDirectStep3SeparatedCores D H5` thickens to open rooms `Ω k` and
pairwise-disjoint outlet neighborhoods `V_t k t` forming `P1BDirectSeparatedSevenLevelPreData D H5`. -/
theorem audit_p1bStep3Sub2_roomAndOutletPackaging_uncond :
    P1BDirectV2Step3Sub2_RoomAndOutletPackaging := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 SC
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hK_cpt : ∀ k, IsCompact
      ((SC.T6' k).baseCarrier ∪ ⋃ t : (SC.T6' k).tower.Terminal, range (SC.F7 k t).disc.disc.core) := by
    intro k
    have : Finite (SC.T6' k).tower.Terminal := inferInstance
    exact (SC.T6' k).isCompact_baseCarrier.union
      (isCompact_iUnion fun t => isCompact_range (SC.F7 k t).disc.disc.core.continuous)
  choose W_open hW_isOpen hW_sub hW_small using fun k =>
    audit_exists_open_hasControlDiameter_of_compact P.continuous_r (hK_cpt k) (SC.preCarrier_small k)
  let Ω : OG.κ → Set M := fun k => W_open k ∩ OG.obstacleWExtᶜ
  have hΩ_open : ∀ k, IsOpen (Ω k) := fun k =>
    (hW_isOpen k).inter OG.isClosed_obstacleWExt.isOpen_compl
  have hChart_sub_U : ∀ k, (SC.T6' k).Φ '' ((SC.T6' k).tower.support ∪ (SC.T6' k).L) ⊆ H5.U k :=
    fun k => (image_mono (SC.T6' k).base_sub).trans (SC.T6' k).image_sub
  have hChart_sub_Ω : ∀ k, (SC.T6' k).Φ '' ((SC.T6' k).tower.support ∪ (SC.T6' k).L) ⊆ Ω k :=
    fun k x hx => ⟨hW_sub k (Or.inl (Or.inl hx)), H5.U_sub_ext k (hChart_sub_U k hx)⟩
  have hCore_sub_Ω : ∀ k (t : (SC.T6' k).tower.Terminal), range (SC.F7 k t).disc.disc.core ⊆ Ω k := by
    rintro k t _ ⟨u, rfl⟩
    refine ⟨hW_sub k (Or.inr (mem_iUnion.mpr ⟨t, ⟨u, rfl⟩⟩)), ?_⟩
    by_cases hlt : ‖(u : Euc2)‖ < 1
    · have heq := (SC.F7 k t).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      change (SC.F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) =
        (SC.F7 k t).disc.disc.core u at heq
      rw [← heq]
      exact SC.F7_int_avoid_obs k t u.1 hlt
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hlt)
      have hmem := audit_outletDisk_bdy_mem_support (SC.T6' k) t (SC.F7 k t) hu1
      exact H5.U_sub_ext k (hChart_sub_U k (image_mono subset_union_left hmem))
  have hCol_sub_N₀ : ∀ k, range (SC.T6' k).collar.collarMap ⊆ D.N₀ k := fun k =>
    (SC.T6' k).collar_sub_stage1.trans
      ((subset_union_left.trans subset_union_left).trans (D.hGW_sub k))
  have hΩ_allowed : ∀ k, Ω k ∪ range (SC.T6' k).collar.collarMap ⊆ D.N₀ k ∪ OG.obstacleWExtᶜ :=
    fun k => union_subset (inter_subset_right.trans subset_union_right)
      ((hCol_sub_N₀ k).trans subset_union_left)
  have hΩ_small : ∀ k, HasControlDiameter r (p1bEpsInt ε) (Ω k ∪ range (SC.T6' k).collar.collarMap) :=
    fun k => (hW_small k).mono
      (union_subset inter_subset_left fun _ hx => hW_sub k (Or.inl (Or.inr hx)))
  have hΩ_lf : LocallyFinite (fun k => Ω k ∪ range (SC.T6' k).collar.collarMap) := by
    refine p1bStep3_locallyFinite_of_epsInt_rooms (D := D) (H5 := H5) _ hΩ_small fun k => ?_
    let p₀ : complexTwoSpace := circleInPlane 1
    have hp₀ : p₀ ∈ attachingCircle := circleInPlane_attachingCircle 1
    have hmem : (SC.T6' k).Φ ((SC.T6' k).tower.attachingBoundary.chart p₀) ∈
        (SC.T6' k).Φ '' ((SC.T6' k).tower.support ∪ (SC.T6' k).L) :=
      ⟨_, Or.inl ((SC.T6' k).tower.inlet_subset ⟨p₀, hp₀, rfl⟩), rfl⟩
    exact ⟨_, Or.inl (hChart_sub_Ω k hmem), Or.inl (hChart_sub_U k hmem)⟩
  have hVt : ∀ k, ∃ V_t : (SC.T6' k).tower.Terminal → Set M,
      (∀ t, IsOpen (V_t t)) ∧
      (∀ t, Disjoint (V_t t) ((SC.T6' k).Φ '' ((SC.T6' k).tower.support ∪ (SC.T6' k).L))) ∧
      Pairwise (fun t s => Disjoint (V_t t) (V_t s)) ∧
      (∀ t, Disjoint (V_t t) ((SC.T6' k).collar.collarMap '' outerCollarClosedHalf)) ∧
      (∀ t, Disjoint (V_t t) OG.obstacleWExt) ∧
      (∀ t (u : Euc2), ‖u‖ < 1 →
        (SC.F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_t t) := by
    intro k
    let B : Set M :=
      ((SC.T6' k).Φ '' ((SC.T6' k).tower.support ∪ (SC.T6' k).L) ∪
        (SC.T6' k).collar.collarMap '' outerCollarClosedHalf) ∪ OG.obstacleWExt
    have hBase_cpt : IsCompact ((SC.T6' k).Φ '' ((SC.T6' k).tower.support ∪ (SC.T6' k).L)) :=
      ((SC.T6' k).tower.compact_support.union (SC.T6' k).compactL).image_of_continuousOn
        ((SC.T6' k).smooth.continuousOn.mono (SC.T6' k).base_sub)
    have hCol_cpt : IsCompact ((SC.T6' k).collar.collarMap '' outerCollarClosedHalf) :=
      isCompact_outerCollarClosedHalf.image (SC.T6' k).collar.isEmbedding.continuous
    have hB_closed : IsClosed B :=
      (hBase_cpt.isClosed.union hCol_cpt.isClosed).union OG.isClosed_obstacleWExt
    let A : (SC.T6' k).tower.Terminal → Set M := fun t =>
      (fun u : Euc2 => (SC.F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0))) '' OpenD2
    have hA_sub_core : ∀ t, A t ⊆ range (SC.F7 k t).disc.disc.core := by
      rintro t _ ⟨u, hu, rfl⟩
      let u' : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hu).le⟩
      exact ⟨u', ((SC.F7 k t).disc.disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
    have hcl_sub_core : ∀ t, closure (A t) ⊆ range (SC.F7 k t).disc.disc.core := fun t =>
      closure_minimal (hA_sub_core t) (isCompact_range (SC.F7 k t).disc.disc.core.continuous).isClosed
    have hAB : ∀ t, Disjoint (A t) B := fun t => by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ((h1 | h2) | h3)
      · exact SC.F7_int_avoid_base k t u (mem_ball_zero_iff.mp hu) h1
      · exact SC.F7_int_avoid_collar k t u (mem_ball_zero_iff.mp hu) h2
      · exact SC.F7_int_avoid_obs k t u (mem_ball_zero_iff.mp hu) h3
    have hAA : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (closure (A t₁)) (A t₂) := by
      intro t₁ t₂ hne
      rw [Set.disjoint_left]
      rintro x hx1 ⟨u₂, hu₂, rfl⟩
      obtain ⟨u₁, hu₁_eq⟩ := hcl_sub_core t₁ hx1
      by_cases hlt : ‖(u₁ : Euc2)‖ < 1
      · have heq := (SC.F7 k t₁).disc.disc.extMap_eq (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
        change (SC.F7 k t₁).disc.disc.extMap (euc2ProdToEuc4 (u₁.1, 0)) =
          (SC.F7 k t₁).disc.disc.core u₁ at heq
        exact disjoint_left.mp (SC.F7_int_pw k hne)
          ⟨u₁.1, mem_ball_zero_iff.mpr hlt, heq.trans hu₁_eq⟩
          ⟨u₂, hu₂, rfl⟩
      · have hu1 : ‖(u₁ : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u₁.2) (not_lt.mp hlt)
        have hmem := audit_outletDisk_bdy_mem_support (SC.T6' k) t₁ (SC.F7 k t₁) hu1
        rw [hu₁_eq] at hmem
        exact SC.F7_int_avoid_base k t₂ u₂ (mem_ball_zero_iff.mp hu₂)
          (image_mono subset_union_left hmem)
    obtain ⟨V_t, hVo, hAV, hVB, hVp⟩ :=
      exists_separated_open_nbhds_of_closure_disjoint_A8 hB_closed A hAB hAA
    exact ⟨V_t, hVo,
      fun t => (hVB t).mono_right (subset_union_left.trans subset_union_left),
      hVp,
      fun t => (hVB t).mono_right (subset_union_right.trans subset_union_left),
      fun t => (hVB t).mono_right subset_union_right,
      fun t u hu => hAV t ⟨u, mem_ball_zero_iff.mpr hu, rfl⟩⟩
  choose V_t hV_open hV_base hV_pair hV_col hV_obs hV_int using hVt
  exact ⟨{
    T6' := SC.T6'
    F7 := SC.F7
    Ω := Ω
    openΩ := hΩ_open
    chart_sub_Ω := hChart_sub_Ω
    core_sub_Ω := hCore_sub_Ω
    Ω_allowed := hΩ_allowed
    Ω_small := hΩ_small
    Ω_lf := hΩ_lf
    V_t := V_t
    V_open := hV_open
    V_avoid_base := hV_base
    V_pair := hV_pair
    V_collar := hV_col
    V_obs := hV_obs
    disk_interior := hV_int
    preCarrier_pw := SC.preCarrier_pw }⟩

/-- **REDUCTION**: Witness-chain Step 3 reduces solely to Sublemma 3A
(`P1BDirectV2Step3Sub1_PrecontractAndSeparate`), since Sublemma 3B is proved unconditionally. -/
theorem audit_p1bStep3Extra_of_sub1
    {Extra1 : P1BDirectV2Extra1Pred} {Extra2 : P1BDirectV2Extra2Pred}
    (h3a : P1BDirectV2Step3Sub1_PrecontractAndSeparate Extra1 Extra2) :
    P1BDirectV2Step3ExtraHyp Extra1 Extra2 :=
  swarm_p1bDirectV2_step3Extra_of_sublemmas ⟨h3a, audit_p1bStep3Sub2_roomAndOutletPackaging_uncond⟩

/-- **REDUCTION**: Literal `P1BDirectV2Step3` reduces solely to Sublemma 3A (with trivial extras). -/
theorem audit_p1bStep3_of_sub1
    (h3a : P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)) :
    P1BDirectV2Step3 :=
  swarm_p1bDirectV2_step3_of_sublemmas ⟨h3a, audit_p1bStep3Sub2_roomAndOutletPackaging_uncond⟩

/-! ## Section 3 — Exact Route-A `Extra2`, Step-2 Witness Verification, & Finding W1 Obstruction -/

/-- Exact minimal positive Stage-1 `D.Q.dual` slice `Extra2` predicate unlocking Route A
(`D.Q.dual` direct `G_2`-splitting) inside `swarm_p1bDirectV2_hP1B_v3_of_witnessChain`,
matching Step 2's already-compiled `P1BDirectRerootedSixLevelExtra`. -/
def P1BDirectV2RouteAExtra2 : P1BDirectV2Extra2Pred :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ D _ C1 =>
    (∀ k, Disjoint (range (D.Q.dual k).framing) ((C1.T6 k).Φ '' (C1.T6 k).L)) ∧
    (∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      (C1.T6 k).tower = Tower.attach r₁ h₁ →
      ∀ (w v : Euc2), ‖w - D.Q.hitBase k‖ ≤ D.Q.patchRadius k → ‖v‖ ≤ 1 →
        ((D.G_W k).stage1.baseMap (euc2ProdToEuc4 (w, v)) ∈ (C1.T6 k).Φ '' r₁.surface.image ↔
          v = 0))

/-- **UNCONDITIONAL SUBLEMMA**: Step 2's already-compiled `P1BDirectRerootedSixLevelExtra`
automatically satisfies `T6_dual_L_clear` (in addition to `stage1_patch_core_iff`), proving
`P1BDirectV2RouteAExtra2` holds for free on Step 2's actual body construction! -/
theorem audit_p1bStep2_extra_dual_L_clear
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 k) :
    Disjoint (range (D.Q.dual k).framing) (E.T6.Φ '' E.T6.L) := by
  rw [Set.disjoint_left]
  rintro x ⟨⟨s, v⟩, rfl⟩ hxL
  by_cases hs : s ∈ range (D.Q.patch k)
  · obtain ⟨u, rfl⟩ := hs
    have hpp := D.Q.product_patch k u v
    have hbox := E.collar_L_sub_pushBox (Or.inr hxL)
    rw [hpp] at hbox
    obtain ⟨_, ⟨⟨w', v'⟩, ⟨hlo', hhi', hv'⟩, rfl⟩, hEqL⟩ := hbox
    let S1 := (D.G_W k).stage1
    have hstr := D.Q.patchBase_strict k v
    have hw'1 : ‖w'‖ ≤ 1 := by
      have hm : w' ∈ D.Q.diskReparam k '' ClosedD2 :=
        ⟨(D.Q.diskReparam k).symm w', mem_closedBall_zero_iff.mpr hhi',
          (D.Q.diskReparam k).apply_symm_apply w'⟩
      rw [D.Q.diskReparam_closed k] at hm
      exact mem_closedBall_zero_iff.mp hm
    have hw'_pd : ∀ j, punctureRadius S1.toThickened.genus ≤
        ‖w' - punctureCenter S1.toThickened.genus j‖ := fun j => by
      by_contra! hlt
      have h2 := E.hδ_push_punc j ((D.Q.diskReparam k).symm w')
        (by rw [(D.Q.diskReparam k).apply_symm_apply]; exact hlt.le)
      linarith [E.hδ_push_pos]
    let p₁ : StandardHandle :=
      (⟨w', mem_closedBall_zero_iff.mpr hw'1⟩, ⟨v', mem_closedBall_zero_iff.mpr hv'⟩)
    let p₂ : StandardHandle :=
      (⟨D.Q.hitBase k + D.Q.patchRadius k • v.1, mem_closedBall_zero_iff.mpr hstr.1.le⟩, u)
    have hEq4 := S1.injOn_base ⟨p₁, hw'_pd, rfl⟩ ⟨p₂, fun j => (hstr.2 j).le, rfl⟩ hEqL
    have hww' : w' = D.Q.hitBase k + D.Q.patchRadius k • v.1 := by
      simpa [handleToEuc4, p₁, p₂] using congrArg (fun z => (euc4ToEuc2Prod z).1) hEq4
    linarith [hww' ▸ hlo', E.hδ_push_patch v, E.hδ_push_pos]
  · exact disjoint_left.mp E.dual_outside_patch_clear
      ⟨(s, v), hs, rfl⟩ (image_mono subset_union_right hxL)

/-- **CONDITIONAL OBSTRUCTION (Finding W1 on `WitnessAndSublemmas4D`)**:
Bare `P1BDirectSixLevelBodyFamily D H5` (quantified over universally by
`P1BDirectV2Step2Sub2_Level7BalancedCaps`) carries ONLY the 4 purely negative `T6_dual_*_clear`
fields; starting from any clean `(B6, cap7)` over `v2DualPatchBox D k₀`, the smooth 2-shear
`v2_attack2_dual_clear_admits_2disk_tangency` yields a valid `B6' : P1BDirectSixLevelBodyFamily D H5`
whose Stage 1 collides with `(D.Q.dual k₀).core` along a full 2-dimensional disk. -/
theorem audit_p1bStep2_b6_dual_clear_admits_2disk_tangency
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (k₀ : OG.κ)
    (hK_in_V : v2DualPatchBox D k₀ ⊆ (C1.T6 k₀).Φ '' (C1.T6 k₀).W)
    (hK_core : ∀ v : Euc2, ‖v‖ ≤ 1 / 4 →
      v2DualPatchMap D k₀ (euc2ProdToEuc4 (v, 0)) ∈ (C1.T6 k₀).Φ '' (C1.T6 k₀).tower.support)
    (hK_disj_L : Disjoint (v2DualPatchBox D k₀) ((C1.T6 k₀).Φ '' (C1.T6 k₀).L))
    (hK_disj_cap7 : ∀ l t, Disjoint (v2DualPatchBox D k₀) (range (C1.cap7 l t).disc.disc.framing)) :
    ∃ (B6' : P1BDirectSixLevelBodyFamily D H5) (a : ℝ) (_ : 0 < a) (ha1 : a ≤ 1 / 32),
      (∀ u : Euc2, (hu : ‖u‖ ≤ a) →
        (D.Q.dual k₀).core (D.Q.patch k₀ ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩) ∈
          (B6'.T6 k₀).Φ '' (B6'.T6 k₀).tower.support) ∧
      ((B6'.T6 k₀).Φ '' (B6'.T6 k₀).tower.support ∩ range (D.Q.dual k₀).core).Infinite := by
  obtain ⟨C1', a, ha0, ha1, hdisk, hinf⟩ :=
    v2_attack2_dual_clear_admits_2disk_tangency C1 k₀ hK_in_V hK_core hK_disj_L hK_disj_cap7
  exact ⟨{
    T6 := C1'.T6
    T6_dual_foreign_clear := C1'.T6_dual_foreign_clear
    T6_dual_collar_clear := C1'.T6_dual_collar_clear
    T6_dual_outside_patch_clear := C1'.T6_dual_outside_patch_clear
    T6_dual_higher_clear := C1'.T6_dual_higher_clear }, a, ha0, ha1, hdisk, hinf⟩

/-- Enriched Step-2 Sublemma 2B (fixes Finding W1): receives Step 2's actual compiled
`P1BDirectRerootedSixLevelRim` witness (with positive `stage1_patch_core_iff` and rim clearance)
instead of bare `P1BDirectSixLevelBodyFamily`. -/
def P1BDirectV2Step2Sub2_CapsFromRim : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (R6 : ∀ k, P1BDirectRerootedSixLevelRim D H5 k),
    ∃ cap7 : ∀ k (t : (R6 k).extra.T6.tower.Terminal),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((R6 k).extra.T6.tower.terminalBoundary t) (R6 k).extra.T6.Φ
          ((R6 k).extra.T6.D_o t) ((R6 k).extra.T6.U_mod t),
      (∀ k t l, Disjoint ((cap7 k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (R6 l).extra.T6.baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (range (cap7 k t).disc.disc.framing) (R6 l).extra.T6.baseCarrier) ∧
      (∀ k t, Disjoint (range (cap7 k t).disc.disc.framing) OG.obstacleWExt) ∧
      (∀ k t, HasControlDiameter r (p1bEps1 ε) (range (cap7 k t).disc.disc.framing))

/-- **REDUCTION**: Proves witness-chain Step 2 (exporting `P1BDirectV2RouteAExtra2`!) from
`P1BDirectV2Step2Sub2_CapsFromRim` alone, using `p1bStep2_exists_rerootedSixLevelRim` unconditionally. -/
theorem audit_p1bStep2_of_rim_caps_exporting_routeA
    (h2b : P1BDirectV2Step2Sub2_CapsFromRim) :
    P1BDirectV2Step2ExtraHyp (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) P1BDirectV2RouteAExtra2 := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 _
  let R6 : ∀ k, P1BDirectRerootedSixLevelRim D H5 k :=
    fun k => Classical.choice (p1bStep2_exists_rerootedSixLevelRim D H5 k)
  obtain ⟨cap7, hOpen, hFor, hObs, hSm⟩ := h2b ε P OG D H5 R6
  exact ⟨{
    T6 := fun k => (R6 k).extra.T6
    T6_dual_foreign_clear := fun k l hne => (R6 l).extra.dual_foreign_clear k hne
    T6_dual_collar_clear := fun k => (R6 k).extra.dual_collar_clear
    T6_dual_outside_patch_clear := fun k => (R6 k).extra.dual_outside_patch_clear
    T6_dual_higher_clear := fun k r₁ h₁ heq i => (R6 k).extra.dual_higher_clear r₁ h₁ heq i
    cap7 := cap7
    cap7_open_disj_base := hOpen
    cap7_foreign_base := hFor
    cap7_disj_obs := hObs
    cap7_small := hSm },
    ⟨fun k => audit_p1bStep2_extra_dual_L_clear (R6 k).extra,
     fun k r₁ h₁ heq w v hw hv => (R6 k).extra.stage1_patch_core_iff r₁ h₁ heq w v hw hv⟩⟩

/-- **REDUCTION**: Literal `P1BDirectV2Step2` from `P1BDirectV2Step2Sub2_CapsFromRim` alone. -/
theorem audit_p1bStep2_of_rim_caps (h2b : P1BDirectV2Step2Sub2_CapsFromRim) :
    P1BDirectV2Step2 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5
  obtain ⟨C1, -⟩ := audit_p1bStep2_of_rim_caps_exporting_routeA h2b ε P OG D H5 trivial
  exact ⟨C1⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.audit_p1bStep2Sub1_sixLevelBody_uncond
#print axioms Poincare4DModern.Core.audit_p1bStep3Sub2_roomAndOutletPackaging_uncond
#print axioms Poincare4DModern.Core.audit_p1bStep3Extra_of_sub1
#print axioms Poincare4DModern.Core.audit_p1bStep3_of_sub1
#print axioms Poincare4DModern.Core.audit_p1bStep2_extra_dual_L_clear
#print axioms Poincare4DModern.Core.audit_p1bStep2_b6_dual_clear_admits_2disk_tangency
#print axioms Poincare4DModern.Core.audit_p1bStep2_of_rim_caps_exporting_routeA
#print axioms Poincare4DModern.Core.audit_p1bStep2_of_rim_caps
