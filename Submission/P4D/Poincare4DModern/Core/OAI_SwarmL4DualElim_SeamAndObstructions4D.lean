import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4CrossNoPingPong_Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Seam_CrossIndexSep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Dual Elimination — Module 1: Stage-Level Seam-Relative Assembly & Formal Obstructions (`OAI_SwarmL4DualElim_SeamAndObstructions4D`)

Establishes two foundational pillars for closing Frontier #5 (`P1BSeparatedGeometricTowerAssemblyV3_v2`)
without cross-index dual ping-pong:

1. **Section 1 — Stage-Level Seam-Relative Assembly (`SwarmL4StageChartPacket`, `SwarmL4StageChartSeam`)**:
   - `l4DualElim_stageChart_restrictRoom`: shrinks any `SwarmLevel4StageChart` into a smaller open
     ambient room `A'` containing `Φ '' stage.support`.
   - `l4DualElim_exists_inward_fixedCollar_of_stageCharts`: grafts arbitrary pairwise-disjoint
     `.partiallyCapped` Level-4 stage charts (`SwarmLevel4StageChart`) directly onto Codex #3's
     re-rooted 3-level chart `T : SwarmActualRerootedThreeLevel_ST` via
     `exists_swarm_level4_graft_chart` + `swarm_inward_neighborhood_avoiding`, producing literal
     `OAIInwardTowerChart M` and `OAIWhitneyFixedCollar` with **ZERO requirement that Level 4 come
     from pairwise-disjoint immersed disks** (`SwarmLevel4OutletDisk`).
   - `l4DualElim_seamRelative_assembly_of_stageCharts`, `l4DualElim_assembly_v2_of_stageChartSeam`,
     and `l4DualElim_hP1B_v3_of_stageChartSeam`: proves the **exact frozen**
     `P1BSeparatedGeometricTowerAssemblyV3_v2` (and `hP1B_v3`) directly from pairwise-disjoint
     `ε_T`-controlled `.partiallyCapped` Level-4 stage packets (matching the Thimble-Torus Crossing
     Resolution engine in Modules 2–4).

2. **Section 2 — Formal Obstructions to AGY #15's `hBatches` & AGY #28 v2's `SwarmL4SingleIndexBuilderSeam`**:
   - `l4DualElim_hBatches_impossible_of_overlapping_bases`: proves that AGY #15's `hBatches`
     conclusion in `l4Seam_coreSurgerySeam_of_evenOdd_finiteBatches` (universally quantified over
     arbitrary unseparated `T k`) is uninhabitable whenever two distinct indices `k ≠ l` in the
     same even shell `2 * q` have overlapping `swarmL4ActualBaseCarrier`.
   - `l4DualElim_singleIndexSeam_trapped_in_open` and
     `l4DualElim_singleIndexSeam_no_cap_of_S1_retract`: proves that AGY #28 v2's
     `SwarmL4SingleIndexBuilderSeam` (universally quantified over arbitrary closed `Z_prot`
     disjoint from `l4CrossBaseCarrier (T k)`) forces every Level-4 cap core into any open
     neighborhood `U ⊇ l4CrossBaseCarrier (T k)` via `Z_prot := Uᶜ`, which is **contradicted**
     via `DiffTop.no_retraction_stdDisk 1` whenever `U` admits a continuous `S¹`-retraction on a
     terminal `.second` outlet circle `γ_t`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Stage-Level Seam-Relative Assembly (`SwarmL4StageChartPacket`) -/

section StageChartAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- Shrink a `SwarmLevel4StageChart` into any smaller open room `A' ⊆ A` containing `C.Φ '' C.stage.support`. -/
def l4DualElim_stageChart_restrictRoom
    {g : FramedCircle} {ψ : complexTwoSpace → M} {D_o : ambientSelfMap}
    {U_mod : Set complexTwoSpace} {A V : Set M} {δ ε : ℝ}
    (C : SwarmLevel4StageChart g ψ D_o U_mod A V δ ε)
    {A' : Set M} (hA'o : IsOpen A') (hSupp : C.Φ '' C.stage.support ⊆ A') :
    SwarmLevel4StageChart g ψ D_o U_mod A' (V ∩ A') δ ε where
  stage := C.stage
  W := C.W ∩ C.Φ ⁻¹' A'
  Φ := C.Φ
  open_W := C.smooth.continuousOn.isOpen_inter_preimage C.open_W hA'o
  support_subset := fun z hz => ⟨C.support_subset hz, hSupp (mem_image_of_mem C.Φ hz)⟩
  interior_box := C.interior_box
  interior_model := C.interior_model
  W_box := inter_subset_left.trans C.W_box
  smooth := C.smooth.mono inter_subset_left
  injective := C.injective.mono inter_subset_left
  regular := fun y hy => C.regular y hy.1
  open_image := fun U hU hUo => C.open_image U (hU.trans inter_subset_left) hUo
  room := by rintro _ ⟨z, hz, rfl⟩; exact hz.2
  interior_room := fun x hx => ⟨C.interior_room hx,
    hSupp (image_mono C.stage.nostrict hx)⟩
  manifold_germ := C.manifold_germ
  model_germ := C.model_germ
  boundary_support := C.boundary_support

/-- **Stage-Level Seam-Relative Level-4 Packet (`SwarmL4StageChartPacket`)**:
For a single index `k : OG.κ`, packages a re-rooted 3-level chart `T` together with pairwise-disjoint
`.partiallyCapped` Level-4 stage charts `C t : SwarmLevel4StageChart ...` (whether obtained by
resolving disks OR by Thimble-Torus Crossing Resolution!), living in an open room `Ω_int` avoiding
`OG.obstacleWExt` and `T.collar '' outerCollarClosedHalf`, with NO `SwarmLevel4OutletDisk`, NO
`balanced = 0`, and NO pairwise-disjoint Level-4 disk assumption! -/
structure SwarmL4StageChartPacket
    (N₀ N_sep : OG.κ → Set M) (k : OG.κ) where
  T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k
  Ω_int : Set M
  openΩ : IsOpen Ω_int
  Ω_sub_obsCompl : Ω_int ⊆ OG.obstacleWExtᶜ
  chart_carrier_sub : T.Φ '' (T.tower.support ∪ T.L) ⊆ Ω_int
  D_o : T.tower.Terminal → ambientSelfMap
  U_mod : T.tower.Terminal → Set complexTwoSpace
  V_t : T.tower.Terminal → Set M
  model_open : ∀ t, IsOpen (U_mod t)
  model_avoid : ∀ t, Disjoint (U_mod t) (T.tower.support ∪ T.L)
  model_pair : Pairwise fun t s => Disjoint (U_mod t) (U_mod s)
  room_open : ∀ t, IsOpen (V_t t)
  room_avoid : ∀ t, Disjoint (V_t t) (T.Φ '' (T.tower.support ∪ T.L))
  room_pair : Pairwise fun t s => Disjoint (V_t t) (V_t s)
  room_collar : ∀ t, Disjoint (V_t t) (T.collar.collarMap '' outerCollarClosedHalf)
  room_obstacle : ∀ t, Disjoint (V_t t) OG.obstacleWExt
  δ : T.tower.Terminal → ℝ
  ε : T.tower.Terminal → ℝ
  δ_pos : ∀ t, 0 < δ t
  ε_pos : ∀ t, 0 < ε t
  C : ∀ t, SwarmLevel4StageChart (T.tower.terminalBoundary t) T.Φ (D_o t) (U_mod t)
    Ω_int (V_t t) (δ t) (ε t)

/-- Compact 4-level carrier of a `SwarmL4StageChartPacket`:
`l4CrossBaseCarrier S.T ∪ ⋃ t, (S.C t).Φ '' (S.C t).stage.support`. -/
def SwarmL4StageChartPacket.carrier {k : OG.κ}
    (S : SwarmL4StageChartPacket N₀ N_sep k) : Set M :=
  l4CrossBaseCarrier S.T ∪ ⋃ t : S.T.tower.Terminal, (S.C t).Φ '' (S.C t).stage.support

/-- Open-room (chart + Level-4 stage) portion of the carrier (excluding the compact outer collar). -/
def SwarmL4StageChartPacket.chartAndStages {k : OG.κ}
    (S : SwarmL4StageChartPacket N₀ N_sep k) : Set M :=
  S.T.Φ '' (S.T.tower.support ∪ S.T.L) ∪
    ⋃ t : S.T.tower.Terminal, (S.C t).Φ '' (S.C t).stage.support

theorem SwarmL4StageChartPacket.isCompact_carrier {k : OG.κ}
    (S : SwarmL4StageChartPacket N₀ N_sep k) :
    IsCompact S.carrier := by
  refine (isCompact_l4CrossBaseCarrier S.T).union (isCompact_iUnion fun t => ?_)
  exact (S.C t).stage.compact_support.image_of_continuousOn
    ((S.C t).smooth.continuousOn.mono (S.C t).support_subset)

theorem SwarmL4StageChartPacket.chartAndStages_sub_Ω {k : OG.κ}
    (S : SwarmL4StageChartPacket N₀ N_sep k) :
    S.chartAndStages ⊆ S.Ω_int :=
  union_subset S.chart_carrier_sub
    (iUnion_subset fun t => (image_mono (S.C t).support_subset).trans (S.C t).room)

theorem SwarmL4StageChartPacket.chartAndStages_sub_obsCompl {k : OG.κ}
    (S : SwarmL4StageChartPacket N₀ N_sep k) :
    S.chartAndStages ⊆ OG.obstacleWExtᶜ :=
  S.chartAndStages_sub_Ω.trans S.Ω_sub_obsCompl

theorem SwarmL4StageChartPacket.sepGropeAnchor_mem_carrier {k : OG.κ}
    (S : SwarmL4StageChartPacket N₀ N_sep k) :
    sepGropeAnchor OG k ∈ S.carrier :=
  Or.inl (sepGropeAnchor_mem_l4CrossBaseCarrier S.T)

/-- Local near-seam clearance for `SwarmActualRerootedThreeLevel_ST` (analogous to
`SwarmRouteBLocalPreparation.near_clear`, without requiring any `SwarmLevel4OutletDisk`). -/
private lemma l4DualElim_rerooted_near_clear {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (Φ : complexTwoSpace → M) (he : EqOn Φ T.Φ T.L) :
    ∀ z ∈ attachingCircle, ∀ᶠ p in 𝓝 z,
      ‖p.1‖ < 1 → Φ (T.tower.attachingBoundary.chart p) ∉
        T.collar.collarMap '' outerCollarClosedHalf := by
  intro z hz
  have hz' := attachingCircle_iff.mp hz
  have hrad : max (1 / 2 : ℝ) (2 * T.t₀) < ‖z.1‖ := by
    rw [hz'.1]; exact max_lt (by norm_num) (by linarith [T.t₀_lt])
  have hn : ‖z.2‖ < T.R := by rw [hz'.2, norm_zero]; exact T.R_pos
  filter_upwards [(continuous_fst.norm.continuousAt.eventually (Ioi_mem_nhds hrad)),
    (continuous_snd.norm.continuousAt.eventually (Iio_mem_nhds hn))] with p hp hpn
  intro hlt hb
  let u : Euc2 := (1 / 2 : ℝ) • oaiEuc2Iso.symm p.1
  let v : Euc2 := T.R⁻¹ • oaiEuc2Iso.symm p.2
  have hu : ‖u‖ = ‖p.1‖ / 2 := by
    simp [u, norm_smul]; ring
  have hv : ‖v‖ = ‖p.2‖ / T.R := by
    rw [show v = T.R⁻¹ • oaiEuc2Iso.symm p.2 from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr T.R_pos.le),
      LinearIsometryEquiv.norm_map, div_eq_inv_mul]
  let q : outerCollarAnnulus := ⟨(⟨u, mem_closedBall_zero_iff.mpr (by rw [hu]; linarith)⟩,
    ⟨v, mem_closedBall_zero_iff.mpr (by rw [hv]; exact (div_le_one T.R_pos).mpr hpn.le)⟩), by
      change (1 / 4 : ℝ) ≤ ‖u‖
      rw [hu]; linarith [lt_of_le_of_lt (le_max_left (1 / 2 : ℝ) (2 * T.t₀)) hp]⟩
  have hlo : T.t₀ ≤ ‖(q.1.1 : Euc2)‖ := by
    change T.t₀ ≤ ‖u‖; rw [hu]
    linarith [lt_of_le_of_lt (le_max_right (1 / 2 : ℝ) (2 * T.t₀)) hp]
  have hhi : ‖(q.1.1 : Euc2)‖ < 1 / 2 := by change ‖u‖ < 1 / 2; rw [hu]; linarith
  have h1 : (2 : ℝ) • oaiEuc2Iso q.1.1.1 = p.1 := by
    change (2 : ℝ) • oaiEuc2Iso ((1 / 2 : ℝ) • oaiEuc2Iso.symm p.1) = p.1
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]; norm_num
  have h2 : T.R • oaiEuc2Iso q.1.2.1 = p.2 := by
    change T.R • oaiEuc2Iso (T.R⁻¹ • oaiEuc2Iso.symm p.2) = p.2
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ T.R_pos.ne', one_smul]
  have h := T.product_eq q hlo hhi.le
  dsimp only at h
  rw [h1, h2] at h
  rw [he h.1, h.2] at hb
  obtain ⟨r', hr', hrq⟩ := hb
  have hqr : r' = q := T.collar.isEmbedding.injective hrq
  exact hhi.not_ge (hqr ▸ hr')

/-- **Single-Index Stage-Chart Grafting & Fixed-Collar Construction
(`l4DualElim_exists_inward_fixedCollar_of_stageCharts`)**:
Given ANY `S : SwarmL4StageChartPacket N₀ N_sep k` and ANY open room `U` containing
`S.chartAndStages`, grafts `(S.C t)` directly onto `S.T` via `exists_swarm_level4_graft_chart` and
`swarm_inward_neighborhood_avoiding`, producing literal `OAIInwardTowerChart M` (`X.V ⊆ U`) and
`OAIWhitneyFixedCollar` with zero disk-level assumptions! -/
theorem l4DualElim_exists_inward_fixedCollar_of_stageCharts {k : OG.κ}
    (S : SwarmL4StageChartPacket N₀ N_sep k)
    {U : Set M} (hUo : IsOpen U) (hSub : S.chartAndStages ⊆ U) :
    ∃ X : OAIInwardTowerChart M, X.V ⊆ U ∧
      Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (U ∪ range S.T.collar.collarMap)
        ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) X) := by
  classical
  let W₀ := S.T.W ∩ S.T.Φ ⁻¹' U
  have hWo : IsOpen W₀ := S.T.smooth.continuousOn.isOpen_inter_preimage S.T.openW hUo
  have hBase : S.T.tower.support ∪ S.T.L ⊆ W₀ := fun z hz =>
    ⟨S.T.base_sub hz, hSub (Or.inl (mem_image_of_mem S.T.Φ hz))⟩
  have hImage : S.T.Φ '' W₀ ⊆ U := by rintro _ ⟨z, hz, rfl⟩; exact hz.2
  let C' : ∀ t : S.T.tower.Terminal,
      SwarmLevel4StageChart (S.T.tower.terminalBoundary t) S.T.Φ (S.D_o t) (S.U_mod t)
        U (S.V_t t ∩ U) (S.δ t) (S.ε t) := fun t =>
    l4DualElim_stageChart_restrictRoom (S.C t) hUo
      ((subset_iUnion (fun s => (S.C s).Φ '' (S.C s).stage.support) t).trans
        (subset_union_right.trans hSub))
  have hV_open' : ∀ t, IsOpen (S.V_t t ∩ U) := fun t => (S.room_open t).inter hUo
  have hV_avoid' : ∀ t, Disjoint (S.V_t t ∩ U) (S.T.Φ '' (S.T.tower.support ∪ S.T.L)) := fun t =>
    (S.room_avoid t).mono_left inter_subset_left
  have hV_pair' : Pairwise fun t₁ t₂ => Disjoint (S.V_t t₁ ∩ U) (S.V_t t₂ ∩ U) := fun _ _ hne =>
    (S.room_pair hne).mono inter_subset_left inter_subset_left
  obtain ⟨T₄, W, Φ, φ, ha, hl, hatt, _, hInt, hW_o, hV_o, hSubW, hΦU, hφ, hΦcd, hEq, _, hChild⟩ :=
    exists_swarm_level4_graft_chart S.T.tower S.T.admissible S.T.levels hWo S.T.Φ
      (S.T.smooth.mono inter_subset_left) (fun z hz => S.T.regular z hz.1)
      (S.T.injective.mono inter_subset_left)
      S.T.L S.T.compactL hBase U hImage S.D_o S.U_mod (fun t => S.V_t t ∩ U)
      S.model_open S.model_avoid S.model_pair hV_open' hV_avoid' hV_pair' S.δ S.ε C'
  let B := S.T.collar.collarMap '' outerCollarClosedHalf
  have hB : IsClosed B :=
    (isCompact_outerCollarClosedHalf.image S.T.collar.isEmbedding.continuous).isClosed
  have hClear : Disjoint (Φ '' T₄.interiorSupport) B := by
    rw [hInt, image_union, image_iUnion, disjoint_union_left, disjoint_iUnion_left]
    refine ⟨?_, fun t => ?_⟩
    · rw [image_congr (hEq.mono (S.T.tower.nostrict.trans subset_union_left))]
      exact S.T.base_clear
    · rw [image_congr ((hChild t).mono (C' t).stage.nostrict)]
      exact (S.room_collar t).mono_left ((C' t).interior_room.trans inter_subset_left)
  have hNear : ∀ z ∈ attachingCircle, ∀ᶠ p in 𝓝 z,
      ‖p.1‖ < 1 → Φ (T₄.attachingBoundary.chart p) ∉ B := by
    rw [hatt]
    exact l4DualElim_rerooted_near_clear S.T Φ (hEq.mono subset_union_right)
  obtain ⟨U_in, hUin_o, hUW, hUI, hIn, hDisj⟩ := swarm_inward_neighborhood_avoiding T₄ ha hW_o
    (subset_union_left.trans hSubW) Φ hΦcd.continuousOn B hB hClear hNear
  let X : OAIInwardTowerChart M :=
    ⟨Φ '' W, W, U_in, φ, hV_o, hW_o, hUin_o, hUW, T₄, ha, hl, hIn, hUI,
      fun p hp => hSubW (Or.inl (T₄.inlet_subset (mem_image_of_mem _ hp)))⟩
  have hLift (z : X.W) : X.lift z = Φ z.1 := (hφ z).symm
  refine ⟨X, hΦU, ⟨?_⟩⟩
  refine { innerBoundary := S.T.innerBoundary
           collar := S.T.collar
           collar_sub := subset_union_right
           clear := ?_
           R := S.T.R
           R_pos := S.T.R_pos
           t₀ := S.T.t₀
           t₀_lt := S.T.t₀_lt
           product_eq := ?_
           old_inner_far := S.T.old_inner_far }
  · apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨z, hz, he⟩
    have hb : S.T.collar.collarMap p ∈ B :=
      ⟨p, show (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ from le_of_lt hp, rfl⟩
    exact disjoint_left.mp hDisj (mem_image_of_mem Φ hz) (by rw [← hLift z, he]; exact hb)
  · intro p hlo hhi
    obtain ⟨hL, he⟩ := S.T.product_eq p hlo hhi
    change ∃ h : T₄.attachingBoundary.chart _ ∈ W, _
    rw [hatt]
    refine ⟨hSubW (Or.inr hL), ?_⟩
    rw [hLift, hEq (Or.inr hL)]
    exact he.symm

/-- **Global Seam-Relative Assembly from Pairwise-Disjoint `SwarmL4StageChartPacket`s
(`l4DualElim_seamRelative_assembly_of_stageCharts`)**:
From pairwise-disjoint, `ε_T`-controlled (`ε_T = chainControlRadius ε_int 3 _`) compact 4-level
stage packets `S k : SwarmL4StageChartPacket N₀ N_sep k`, unconditionally builds pairwise-disjoint,
`ε_int`-controlled seam-relative neighborhoods `A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ`, 4-level
`OAIInwardTowerChart M`s `C k`, and `OAIWhitneyFixedCollar`s — discharging the **EXACT** conclusion
of frozen `P1BSeparatedGeometricTowerAssemblyV3_v2`! -/
theorem l4DualElim_seamRelative_assembly_of_stageCharts
    {ε_int : ControlRadius}
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (S : ∀ k : OG.κ, SwarmL4StageChartPacket N₀ N_sep k)
    (hSmall : ∀ k, HasControlDiameter r (chainControlRadius ε_int 3 (by omega)) (S k).carrier)
    (hPair : Pairwise fun k l => Disjoint (S k).carrier (S l).carrier) :
    ∃ A : OG.κ → Set M,
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
      (∀ k, HasControlDiameter r ε_int (A k)) ∧
      ∃ C : OG.κ → OAIInwardTowerChart M,
        (∀ k, (C k).V ⊆ A k) ∧
        (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
          ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k))) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hMeet : ∀ k, ((S k).carrier ∩ N₀ k).Nonempty := fun k =>
    ⟨sepGropeAnchor OG k, (S k).sepGropeAnchor_mem_carrier,
      hGW_sub k (sepGropeAnchor_mem_carrier G_W k)⟩
  have hLF : LocallyFinite fun k => (S k).carrier :=
    l4Disk_locallyFinite_of_controlled_meeting P.continuous_r P.proper_r hNlf hSmall hMeet
  obtain ⟨N_cpt, _, hN_int, _, hN_pw, _, hN_small⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r isClosed_empty
      (fun k => (S k).isCompact_carrier) (fun _ => disjoint_empty _) hPair hLF hSmall
  let U : OG.κ → Set M := fun k => interior (N_cpt k) ∩ OG.obstacleWExtᶜ
  have hUo : ∀ k, IsOpen (U k) := fun k => isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl
  have hChartSub : ∀ k, (S k).chartAndStages ⊆ U k := fun k x hx => by
    refine ⟨hN_int k ?_, (S k).chartAndStages_sub_obsCompl hx⟩
    rcases hx with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  choose C hCV hFixed using fun k =>
    l4DualElim_exists_inward_fixedCollar_of_stageCharts (S k) (hUo k) (hChartSub k)
  let A : OG.κ → Set M := fun k => U k ∪ range (S k).T.collar.collarMap
  have hA_sub_N : ∀ k, A k ⊆ N_cpt k := fun k =>
    union_subset (inter_subset_left.trans interior_subset)
      (fun x hx => interior_subset (hN_int k (Or.inl (Or.inr hx))))
  refine ⟨A,
    fun k l hkl => (hN_pw hkl).mono (hA_sub_N k) (hA_sub_N l),
    fun k => union_subset (inter_subset_right.trans subset_union_right)
      ((S k).T.collar_sub.trans subset_union_left),
    fun k => (hN_small k).mono (hA_sub_N k),
    C, fun k => (hCV k).trans subset_union_left, hFixed⟩

/-- **Stage-Level Frontier #5 Contract (`SwarmL4StageChartSeam`)**:
Clean, mathematically non-obstructed seam for Frontier #5 (`P1BSeparatedGeometricTowerAssemblyV3_v2`).
Given the frozen V2 inputs AND AGY #28 v2's unconditionally proved pairwise-disjoint re-rooted
3-level charts `T k` inside pairwise-disjoint open rooms `U_base k`, produce pairwise-disjoint
`ε_T`-controlled `.partiallyCapped` Level-4 stage packets `S k` (e.g. via Thimble-Torus Crossing
Resolution of body-clear intersecting Level-4 disks!). -/
def SwarmL4StageChartSeam : Prop :=
  ∀ (ε : ControlRadius),
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
      (_hBody_pw : Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet)
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (_hNlf : LocallyFinite N₀)
      (N_sep : OG.κ → Set M)
      (E : V3BalancedCoreCaps_v2 Q N_sep)
      (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
      (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
      (U_base : OG.κ → Set M)
      (_hUo : ∀ k, IsOpen (U_base k))
      (_hΦU : ∀ k, (T k).Φ '' (T k).W ⊆ U_base k)
      (_hBaseU : ∀ k, l4CrossBaseCarrier (T k) ⊆ U_base k)
      (_hUpw : Pairwise fun k l => Disjoint (U_base k) (U_base l))
      (_hBasePair : Pairwise fun k l => Disjoint (l4CrossBaseCarrier (T k)) (l4CrossBaseCarrier (T l))),
      ∃ S : ∀ k : OG.κ, SwarmL4StageChartPacket N₀ N_sep k,
        (∀ k, HasControlDiameter r ε_T (S k).carrier) ∧
        Pairwise (fun k l => Disjoint (S k).carrier (S l).carrier)

/-- **Stage-Level Seam → Exact Frozen `P1BSeparatedGeometricTowerAssemblyV3_v2`
(`l4DualElim_assembly_v2_of_stageChartSeam`)**! -/
theorem l4DualElim_assembly_v2_of_stageChartSeam
    (hSeam : SwarmL4StageChartSeam) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ hlf _
    _ _ _ _ _ _ _ _ N_sep E hPair _
  obtain ⟨T, U_base, hUo, hΦU, _, hBaseU, hUpw, hBasePair, _⟩ :=
    l4Cross_exists_pairwiseDisjoint_rerootedThreeLevel E hGW_sub hGW_int hN₀_disj hBody_pw hPair
  obtain ⟨S, hSmall, hSPair⟩ :=
    hSeam ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
      hBody_pw hCapBody_cross hInner_GW Q hlf N_sep E hPair T U_base hUo hΦU hBaseU hUpw hBasePair
  exact l4DualElim_seamRelative_assembly_of_stageCharts hGW_sub hlf S hSmall hSPair

/-- **Stage-Level Seam + Frontier #4 → Exact Frozen `hP1B_v3`
(`l4DualElim_hP1B_v3_of_stageChartSeam`)**! -/
theorem l4DualElim_hP1B_v3_of_stageChartSeam
    (hSep : P1BHeight2CoreCapSeparationV3_v2)
    (hSeam : SwarmL4StageChartSeam) :
    hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2 hSep (l4DualElim_assembly_v2_of_stageChartSeam hSeam)

end StageChartAssembly

/-! ## Section 2 — Formal Obstructions to AGY #15's `hBatches` & AGY #28 v2's `SwarmL4SingleIndexBuilderSeam` -/

section FormalObstructions

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

/-- **Formal Obstruction #1 (`l4DualElim_hBatches_impossible_of_overlapping_bases`)**:
AGY #15's `hBatches` in `l4Seam_coreSurgerySeam_of_evenOdd_finiteBatches` universally quantifies over
arbitrary `T : ∀ k, SwarmActualRerootedThreeLevel_ST N₀ N_sep k` without assuming pairwise-disjoint
`swarmL4ActualBaseCarrier (T k)`. Whenever two distinct indices `k ≠ l` in the same even shell `2 * q`
have overlapping base carriers, NO Level-4 pre-cap family `(A_int, D_o, P_cap)` can satisfy `hBatches`'s
disjointness conclusion! -/
theorem l4DualElim_hBatches_impossible_of_overlapping_bases
    (ε_T : ControlRadius)
    (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    {q : ℕ} {k l : OG.κ} (hkl : k ≠ l)
    (hk : l4SeamShell ε_T OG k = 2 * q)
    (hl : l4SeamShell ε_T OG l = 2 * q)
    (hOverlap : (swarmL4ActualBaseCarrier (T k) ∩ swarmL4ActualBaseCarrier (T l)).Nonempty) :
    ¬ ∃ (A_int : OG.κ → Set M)
        (P_cap : ∀ m (t : (T m).tower.Terminal), SwarmL4ActualPreOutletCap (T m) (A_int m) t),
        ∀ (q' : ℕ) (m n : OG.κ),
          l4SeamShell ε_T OG m = 2 * q' → l4SeamShell ε_T OG n = 2 * q' → m ≠ n →
          Disjoint (swarmL4ActualPreCarrier (T m) (P_cap m))
            (swarmL4ActualPreCarrier (T n) (P_cap n)) := by
  rintro ⟨A_int, P_cap, hEv⟩
  obtain ⟨x, hxk, hxl⟩ := hOverlap
  have hDisj := hEv q k l hk hl hkl
  exact Set.disjoint_left.mp hDisj (Or.inl hxk) (Or.inl hxl)

/-- **Formal Obstruction #2A (`l4DualElim_singleIndexSeam_trapped_in_open`)**:
AGY #28 v2's `SwarmL4SingleIndexBuilderSeam` quantifies over ANY closed `Z_prot` disjoint from
`l4CrossBaseCarrier (T k)`. Instantiating with `Z_prot := Uᶜ` for any open neighborhood
`U ⊇ l4CrossBaseCarrier (T k)` forces EVERY Level-4 cap core `range (S.cap t).D.disc.core` to lie
completely inside `U`! -/
theorem l4DualElim_singleIndexSeam_trapped_in_open
    {ε_T : ControlRadius} {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    {U : Set M} (hUo : IsOpen U) (hBaseU : l4CrossBaseCarrier T ⊆ U)
    (hStep : ∀ Z_prot : Set M, IsClosed Z_prot → Disjoint (l4CrossBaseCarrier T) Z_prot →
      ∃ S : SwarmL4SingleIndexPreCarrierOn T ε_T,
        ∀ t : T.tower.Terminal, Disjoint (range (S.cap t).D.disc.core) Z_prot) :
    ∃ S : SwarmL4SingleIndexPreCarrierOn T ε_T,
      ∀ t : T.tower.Terminal, range (S.cap t).D.disc.core ⊆ U := by
  have hZcl : IsClosed Uᶜ := hUo.isClosed_compl
  have hZdisj : Disjoint (l4CrossBaseCarrier T) Uᶜ :=
    Set.disjoint_compl_right_iff_subset.mpr hBaseU
  obtain ⟨S, hS⟩ := hStep Uᶜ hZcl hZdisj
  exact ⟨S, fun t => Set.disjoint_compl_right_iff_subset.mp (hS t)⟩

/-- **Formal Obstruction #2B (`l4DualElim_no_preCap_of_S1_retract`)**:
By `DiffTop.no_retraction_stdDisk 1` (`D² → S¹`), NO `SwarmL4SinglePreOutletCap T t` can have its
core contained inside an open neighborhood `U` of `l4CrossBaseCarrier T` that admits a continuous
`S¹`-valued map `ρ : U → BoundaryS1` matching the terminal boundary circle `t : T.tower.Terminal`!
In particular, any single-index seam allowing arbitrary closed `Z_prot` disjoint from
`l4CrossBaseCarrier T` (such as `SwarmL4SingleIndexBuilderSeam`) is **uninhabitable** on any
3-level tower `T` carrying an `S¹`-retracting terminal `.second` handle! -/
theorem l4DualElim_no_preCap_of_S1_retract
    {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (t : T.tower.Terminal)
    {U : Set M} (ρ : C(U, BoundaryS1))
    (hρ_bdy : ∀ z : BoundaryS1,
      ∃ hzU : T.Φ ((T.tower.terminalBoundary t).chart (complexToEuc2CLE_A8.symm z.1, 0)) ∈ U,
        ρ ⟨_, hzU⟩ = z) :
    ¬ ∃ C : SwarmL4SinglePreOutletCap T t, range C.D.disc.core ⊆ U := by
  rintro ⟨C, hCoreU⟩
  let f : C(ClosedD2, U) :=
    ⟨fun u => ⟨C.D.disc.core u, hCoreU ⟨u, rfl⟩⟩,
      C.D.disc.core.continuous.subtype_mk fun u => hCoreU ⟨u, rfl⟩⟩
  let retr : C(stdDisk 2, stdSphere 1) := ρ.comp f
  refine no_retraction_stdDisk 1 ⟨retr, ?_⟩
  intro z
  obtain ⟨hzU, hρz⟩ := hρ_bdy z
  have hz1 : ‖(z.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hmatch : C.D.disc.core ⟨z.1, Metric.sphere_subset_closedBall z.2⟩ =
      T.Φ ((T.tower.terminalBoundary t).chart (complexToEuc2CLE_A8.symm z.1, 0)) := by
    rw [← discCoreMap4D_eq_core C.D.disc]
    change C.D.disc.extMap (euc2ProdToEuc4 (z.1, 0)) = _
    rw [C.core_match z.1 (hz1 ▸ C.d_lt1) (hz1 ▸ C.R_col_gt1)]
    simp
  change ρ ⟨C.D.disc.core ⟨z.1, Metric.sphere_subset_closedBall z.2⟩, _⟩ = z
  have hsub : (⟨C.D.disc.core ⟨z.1, Metric.sphere_subset_closedBall z.2⟩,
      hCoreU ⟨⟨z.1, Metric.sphere_subset_closedBall z.2⟩, rfl⟩⟩ : U) =
      ⟨T.Φ ((T.tower.terminalBoundary t).chart (complexToEuc2CLE_A8.symm z.1, 0)), hzU⟩ :=
    Subtype.ext hmatch
  rw [hsub]
  exact hρz

/-- **Direct Refutation Corollary for `SwarmL4SingleIndexBuilderSeam` on any `S¹`-Retracting Handle**:
Combines `l4DualElim_singleIndexSeam_trapped_in_open` and `l4DualElim_no_preCap_of_S1_retract`. -/
theorem l4DualElim_singleIndexStep_impossible_of_S1_retract
    {ε_T : ControlRadius} {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (t : T.tower.Terminal)
    {U : Set M} (hUo : IsOpen U) (hBaseU : l4CrossBaseCarrier T ⊆ U)
    (ρ : C(U, BoundaryS1))
    (hρ_bdy : ∀ z : BoundaryS1,
      ∃ hzU : T.Φ ((T.tower.terminalBoundary t).chart (complexToEuc2CLE_A8.symm z.1, 0)) ∈ U,
        ρ ⟨_, hzU⟩ = z) :
    ¬ ∀ Z_prot : Set M, IsClosed Z_prot → Disjoint (l4CrossBaseCarrier T) Z_prot →
      ∃ S : SwarmL4SingleIndexPreCarrierOn T ε_T,
        ∀ s : T.tower.Terminal, Disjoint (range (S.cap s).D.disc.core) Z_prot := by
  intro hStep
  obtain ⟨S, hSU⟩ := l4DualElim_singleIndexSeam_trapped_in_open T hUo hBaseU hStep
  exact l4DualElim_no_preCap_of_S1_retract T t ρ hρ_bdy ⟨S.cap t, hSU t⟩

end FormalObstructions

#print axioms l4DualElim_stageChart_restrictRoom
#print axioms l4DualElim_exists_inward_fixedCollar_of_stageCharts
#print axioms l4DualElim_seamRelative_assembly_of_stageCharts
#print axioms l4DualElim_assembly_v2_of_stageChartSeam
#print axioms l4DualElim_hP1B_v3_of_stageChartSeam
#print axioms l4DualElim_hBatches_impossible_of_overlapping_bases
#print axioms l4DualElim_singleIndexSeam_trapped_in_open
#print axioms l4DualElim_no_preCap_of_S1_retract
#print axioms l4DualElim_singleIndexStep_impossible_of_S1_retract

end Poincare4DModern.Core
