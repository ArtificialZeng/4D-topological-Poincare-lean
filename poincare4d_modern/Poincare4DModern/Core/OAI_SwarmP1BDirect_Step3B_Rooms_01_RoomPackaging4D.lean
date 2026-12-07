import Poincare4DModern.Core.OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D
import Poincare4DModern.Core.OAI_A8_ThreeLevelTowerChart4D

/-!
# Pillar 1B Direct V2 — Step 3B Unconditional Closure (`OAI_SwarmP1BDirect_Step3B_Rooms_01_RoomPackaging4D`)

Unconditionally proves the named Pillar B sublemma
`Poincare4DModern.Core.P1BDirectV2Step3Sub2_RoomAndOutletPackaging` (0 extra hypotheses,
0 `sorry`, 0 warnings, strictly `[propext, Classical.choice, Quot.sound]`), importing ONLY
frozen/already-gated modules (`OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D`,
`OAI_A8_ThreeLevelTowerChart4D`).

## Contents
1. `swarm_p1b_3B_openThickening_hasControlDiameter`: strict `<` open metric thickening of a
   compact set preserving `HasControlDiameter r η`.
2. `swarm_p1b_3B_outletDisk_boundary_mem_support`: collar boundary matching shows every boundary
   point `‖u‖ = 1` of a `SwarmLevel4OutletDisk` lands in `T6.Φ '' T6.tower.support`.
3. `swarm_p1b_3B_locallyFinite_of_proper_and_control`: properness of `r` + `HasControlDiameter`
   propagates `LocallyFinite` from any anchored locally finite family to its controlled rooms.
4. `swarm_p1b_3B_build_outlet_rooms_Vt`: finite `Metric.infDist` Voronoi separation of the open
   outlet-disk interiors `V_t k t` via `exists_separated_open_nbhds_of_closure_disjoint_A8`.
5. **`swarm_p1b_3B_roomPackaging_uncond`**: **UNCONDITIONAL** proof of
   `P1BDirectV2Step3Sub2_RoomAndOutletPackaging`.
6. **Downstream Discharged Reductions**:
   - `swarm_p1b_3B_step3Extra_of_sub1` / `swarm_p1b_3B_step3_of_sub1` (Step 3 reduces solely to 3A),
   - `swarm_p1b_3B_hP1B_v3_of_witnessChain_and_step3Sub1` &
     `swarm_p1b_3B_hP1B_v3_of_fiveRemainingSublemmas` (frozen `hP1B_v3` with 3B discharged).
7. **Non-Vacuity Witness**: `swarm_p1b_3B_exists_separatedCores_of_emptyTerminal` exhibits
   `P1BDirectStep3SeparatedCores D H5` directly from any empty-terminal `C1`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Point-Set & Metric Thickening Sublemmas -/

section PointSetSublemmas

/-- Because `HasControlDiameter r η A` uses strict `<`, any compact set `A` with
`HasControlDiameter r η A` admits an open neighborhood `W ⊇ A` still satisfying
`HasControlDiameter r η W`. -/
theorem swarm_p1b_3B_openThickening_hasControlDiameter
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
      have := (abs_lt.mp hx.2).1
      linarith
    linarith [dist_triangle (r x') (r x.1) (r y.1), dist_triangle (r x') (r y.1) (r y'),
      dist_comm (r y.1) (r y'), hx.1, hy.1, hxy, hη_le]
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨∅, isOpen_empty, hne.subset, fun _ hx => hx.elim⟩

/-- Properness of `r : M → HalfLine` + uniform `ControlRadius` control propagates `LocallyFinite`
from any anchored locally finite family `S` to controlled rooms `A`. -/
theorem swarm_p1b_3B_locallyFinite_of_proper_and_control
    {M : Type*} [MetricSpace M] {κ : Type*}
    {r : M → HalfLine} (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    {η : ControlRadius} {S A : κ → Set M}
    (hS_lf : LocallyFinite S)
    (hA_small : ∀ k, HasControlDiameter r η (A k))
    (hA_anchor : ∀ k, (A k ∩ S k).Nonempty) :
    LocallyFinite A := by
  intro x
  let R₀ : ℝ := (r x).1 + 1
  let V : Set M := r ⁻¹' {t : HalfLine | t.1 < R₀}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_subtype_val continuous_const).preimage hr_cont
  have hV_mem : x ∈ V := by
    change (r x).1 < (r x).1 + 1
    linarith
  let I₀ : Set HalfLine := {t : HalfLine | t.1 ≤ R₀}
  have hI₀_cpt : IsCompact I₀ := by
    have hsub : I₀ = Subtype.val ⁻¹' Set.Icc (0 : ℝ) R₀ := by
      ext t
      simp [I₀, t.2]
    rw [hsub]
    exact (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc
  have hI₀_ne : I₀.Nonempty := ⟨r x, by change (r x).1 ≤ (r x).1 + 1; linarith⟩
  obtain ⟨t_max, _, ht_max⟩ := hI₀_cpt.exists_isMaxOn hI₀_ne η.continuous_toFun.continuousOn
  let R₁ : ℝ := R₀ + η t_max
  let I₁ : Set HalfLine := {t : HalfLine | t.1 ≤ R₁}
  have hI₁_cpt : IsCompact I₁ := by
    have hsub : I₁ = Subtype.val ⁻¹' Set.Icc (0 : ℝ) R₁ := by
      ext t
      simp [I₁, t.2]
    rw [hsub]
    exact (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc
  have hK₁_cpt : IsCompact (r ⁻¹' I₁) :=
    (isProperMap_iff_tendsto_cocompact.mpr ⟨hr_cont, hr_prop⟩).isCompact_preimage hI₁_cpt
  have hfin_K₁ : {k : κ | (S k ∩ (r ⁻¹' I₁)).Nonempty}.Finite :=
    hS_lf.finite_nonempty_inter_compact hK₁_cpt
  refine ⟨V, hV_open.mem_nhds hV_mem, hfin_K₁.subset fun k hk => ?_⟩
  obtain ⟨y, hyA, hyV⟩ := hk
  obtain ⟨z, hzA, hzS⟩ := hA_anchor k
  have hyI₀ : r y ∈ I₀ := le_of_lt (show (r y).1 < R₀ from hyV)
  have hdist : dist (r y) (r z) < η (r y) := hA_small k y hyA z hzA
  have hrad_le : η (r y) ≤ η t_max := ht_max hyI₀
  have hrz_le : (r z).1 ≤ R₁ := by
    have habs : |(r y).1 - (r z).1| = dist (r y) (r z) := by
      rw [Subtype.dist_eq, Real.dist_eq]
    have hsub_le : (r z).1 - (r y).1 ≤ dist (r y) (r z) := by
      linarith [neg_abs_le ((r y).1 - (r z).1)]
    have hy_le : (r y).1 ≤ R₀ := hyI₀
    linarith
  exact ⟨z, hzS, hrz_le⟩

end PointSetSublemmas

/-! ## Section 2 — Outlet Disk Boundary Matching & Voronoi Outlet Room Separation -/

section OutletPackaging

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG}

/-- Every boundary point `‖u‖ = 1` of a `SwarmLevel4OutletDisk` matches the attaching circle
on `T6.tower` via `F.collar`, hence lies inside `T6.Φ '' T6.tower.support`. -/
theorem swarm_p1b_3B_outletDisk_boundary_mem_support
    {U : OG.κ → Set M} {k : OG.κ}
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

/-- Given `SC : P1BDirectStep3SeparatedCores D H5` and an index `k : OG.κ`, constructs open,
pairwise-disjoint outlet neighborhoods `V_t : (SC.T6' k).tower.Terminal → Set M` containing the
open disk interiors and avoiding base chart, closed outer collar half, and `OG.obstacleWExt`. -/
theorem swarm_p1b_3B_build_outlet_rooms_Vt
    {H5 : P1BDirectHeight5GropeFamily D}
    (SC : P1BDirectStep3SeparatedCores D H5) (k : OG.κ) :
    ∃ V_t : (SC.T6' k).tower.Terminal → Set M,
      (∀ t, IsOpen (V_t t)) ∧
      (∀ t, Disjoint (V_t t) ((SC.T6' k).Φ '' ((SC.T6' k).tower.support ∪ (SC.T6' k).L))) ∧
      Pairwise (fun t s => Disjoint (V_t t) (V_t s)) ∧
      (∀ t, Disjoint (V_t t) ((SC.T6' k).collar.collarMap '' outerCollarClosedHalf)) ∧
      (∀ t, Disjoint (V_t t) OG.obstacleWExt) ∧
      (∀ t (u : Euc2), ‖u‖ < 1 →
        (SC.F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_t t) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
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
      have hmem := swarm_p1b_3B_outletDisk_boundary_mem_support (SC.T6' k) t₁ (SC.F7 k t₁) hu1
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

end OutletPackaging

/-! ## Section 3 — Unconditional Closure of `P1BDirectV2Step3Sub2_RoomAndOutletPackaging` -/

/-- **UNCONDITIONAL CLOSURE OF STEP 3B (`1/6` of Pillar B Named Sublemmas)**:
Given any `SC : P1BDirectStep3SeparatedCores D H5`, constructs open `p1bEpsInt ε`-controlled,
locally finite rooms `Ω k` and pairwise-disjoint outlet neighborhoods `V_t k t` forming
`P1BDirectSeparatedSevenLevelPreData D H5` with zero extra hypotheses. -/
theorem swarm_p1b_3B_roomPackaging_uncond :
    Poincare4DModern.Core.P1BDirectV2Step3Sub2_RoomAndOutletPackaging := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 SC
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let preC : OG.κ → Set M := fun k =>
    (SC.T6' k).baseCarrier ∪ ⋃ t : (SC.T6' k).tower.Terminal, range (SC.F7 k t).disc.disc.core
  have hK_cpt : ∀ k, IsCompact (preC k) := by
    intro k
    have : Finite (SC.T6' k).tower.Terminal := inferInstance
    exact (SC.T6' k).isCompact_baseCarrier.union
      (isCompact_iUnion fun t => isCompact_range (SC.F7 k t).disc.disc.core.continuous)
  choose W_open hW_isOpen hW_sub hW_small using fun k =>
    swarm_p1b_3B_openThickening_hasControlDiameter P.continuous_r (hK_cpt k) (SC.preCarrier_small k)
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
      have hmem := swarm_p1b_3B_outletDisk_boundary_mem_support (SC.T6' k) t (SC.F7 k t) hu1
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
    refine swarm_p1b_3B_locallyFinite_of_proper_and_control P.continuous_r P.proper_r
      SC.preCarrier_lf hΩ_small fun k => ?_
    let p₀ : complexTwoSpace := circleInPlane 1
    have hp₀ : p₀ ∈ attachingCircle := circleInPlane_attachingCircle 1
    have hmem : (SC.T6' k).Φ ((SC.T6' k).tower.attachingBoundary.chart p₀) ∈
        (SC.T6' k).Φ '' ((SC.T6' k).tower.support ∪ (SC.T6' k).L) :=
      ⟨_, Or.inl ((SC.T6' k).tower.inlet_subset ⟨p₀, hp₀, rfl⟩), rfl⟩
    exact ⟨_, Or.inl (hChart_sub_Ω k hmem), Or.inl (Or.inl hmem)⟩
  choose V_t hV_open hV_base hV_pair hV_col hV_obs hV_int using fun k =>
    swarm_p1b_3B_build_outlet_rooms_Vt SC k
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

/-! ## Section 4 — Discharged Step-3 & Frozen `hP1B_v3` Reductions (Only 5/6 Sublemmas Remain) -/

/-- Witness-chain Step 3 reduces solely to Sublemma 3A (`P1BDirectV2Step3Sub1_PrecontractAndSeparate`),
with Sublemma 3B unconditionally discharged by `swarm_p1b_3B_roomPackaging_uncond`. -/
theorem swarm_p1b_3B_step3Extra_of_sub1
    {Extra1 : P1BDirectV2Extra1Pred} {Extra2 : P1BDirectV2Extra2Pred}
    (h3a : P1BDirectV2Step3Sub1_PrecontractAndSeparate Extra1 Extra2) :
    P1BDirectV2Step3ExtraHyp Extra1 Extra2 :=
  swarm_p1bDirectV2_step3Extra_of_sublemmas ⟨h3a, swarm_p1b_3B_roomPackaging_uncond⟩

/-- Literal `P1BDirectV2Step3` reduces solely to Sublemma 3A (with trivial extras). -/
theorem swarm_p1b_3B_step3_of_sub1
    (h3a : P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)) :
    P1BDirectV2Step3 :=
  swarm_p1bDirectV2_step3_of_sublemmas ⟨h3a, swarm_p1b_3B_roomPackaging_uncond⟩

/-- Parametric witness-chain reduction into untouched frozen `Poincare4DModern.Core.hP1B_v3`
with Step 3B unconditionally discharged. -/
theorem swarm_p1b_3B_hP1B_v3_of_witnessChain_and_step3Sub1
    {Extra1 : P1BDirectV2Extra1Pred} {Extra2 : P1BDirectV2Extra2Pred}
    (h1 : P1BDirectV2Step1ExtraHyp Extra1)
    (h2 : P1BDirectV2Step2ExtraHyp Extra1 Extra2)
    (h3a : P1BDirectV2Step3Sub1_PrecontractAndSeparate Extra1 Extra2) :
    Poincare4DModern.Core.hP1B_v3 :=
  swarm_p1bDirectV2_hP1B_v3_of_witnessChain h1 h2 (swarm_p1b_3B_step3Extra_of_sub1 h3a)

/-- End-to-end reduction into untouched frozen `Poincare4DModern.Core.hP1B_v3` from the
5 remaining Pillar B named sublemmas (`1A`, `1B`, `2A`, `2B`, `3A`), with `3B` discharged. -/
theorem swarm_p1b_3B_hP1B_v3_of_fiveRemainingSublemmas
    (h1a : P1BDirectV2Step1Sub1_Raise2To7)
    (h1b : P1BDirectV2Step1Sub2_Contract7To5)
    (h2a : P1BDirectV2Step2Sub1_SixLevelBody (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True))
    (h2b : P1BDirectV2Step2Sub2_Level7BalancedCaps (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True))
    (h3a : P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)) :
    Poincare4DModern.Core.hP1B_v3 :=
  swarm_p1bDirectV2_hP1B_v3_of_steps123
    (swarm_p1bDirectV2_step1_of_sublemmas ⟨h1a, h1b⟩)
    (swarm_p1bDirectV2_step2_of_sublemmas ⟨h2a, h2b⟩)
    (swarm_p1b_3B_step3_of_sub1 h3a)

/-! ## Section 5 — Non-Vacuity Witness for `P1BDirectStep3SeparatedCores` -/

section NonVacuity

private def swarm_p1b_3B_anchorCollarPt : outerCollarAnnulus :=
  ⟨(⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      simp; norm_num⟩,
    ⟨0, mem_closedBall_self zero_le_one⟩), by
      change (1 / 4 : ℝ) ≤ ‖WithLp.toLp 2 ![(1 / 2 : ℝ), 0]‖
      rw [EuclideanSpace.norm_eq]
      simp; norm_num⟩

private lemma swarm_p1b_3B_anchorCollarPt_norm :
    ‖(swarm_p1b_3B_anchorCollarPt.1.1 : Euc2)‖ = 1 / 2 := by
  change ‖WithLp.toLp 2 ![(1 / 2 : ℝ), 0]‖ = 1 / 2
  rw [EuclideanSpace.norm_eq]
  simp

/-- Non-vacuity sanity check: any `C1 : P1BDirectOneStoreyCappedTowerV2 D H5` whose Stage-6
`.partiallyCapped` towers have empty terminal set (modeling embedded Stage-5 caps) directly
inhabits `P1BDirectStep3SeparatedCores D H5`. -/
theorem swarm_p1b_3B_exists_separatedCores_of_emptyTerminal
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hEmpty : ∀ k, IsEmpty (C1.T6 k).tower.Terminal) :
    Nonempty (P1BDirectStep3SeparatedCores D H5) := by
  have hUnionEmpty : ∀ k,
      ((C1.T6 k).baseCarrier ∪
        ⋃ t : (C1.T6 k).tower.Terminal, range (C1.cap7 k t).disc.disc.core) =
      (C1.T6 k).baseCarrier := fun k => by
    have := hEmpty k
    simp
  have hDelta_le_eps1 : ∀ x : HalfLine, p1bDeltaOut ε x ≤ p1bEps1 ε x := fun x =>
    (chainControlRadius_le_self (p1bEta0 ε) (by omega) x).trans
      (((chainControlRadius_le_self _ (by omega) x).trans
        (chainControlRadius_le_self (p1bEtaFill ε) (by omega) x)).trans
        (chainControlRadius_le_self (p1bEps1 ε) (by omega) x))
  have hHr_le_eps1 : ∀ x : HalfLine, gropeHeightRaisingRadius (p1bDeltaOut ε) x ≤ p1bEps1 ε x :=
    fun x => by
      have hcol := (attack4_gropeHeightRaisingRadius_exact_collapse (p1bDeltaOut ε) x).2
      have hpos := (p1bDeltaOut ε).pos x
      have hdiv : p1bDeltaOut ε x / (64 * (20 : ℝ) ^ 8) ≤ p1bDeltaOut ε x :=
        div_le_self hpos.le (by norm_num)
      exact (hcol.trans hdiv).trans (hDelta_le_eps1 x)
  have hChart_U : ∀ k, (C1.T6 k).Φ '' ((C1.T6 k).tower.support ∪ (C1.T6 k).L) ⊆ H5.U k :=
    fun k => (image_mono (C1.T6 k).base_sub).trans (C1.T6 k).image_sub
  have hCol_N₀ : ∀ k, range (C1.T6 k).collar.collarMap ⊆ D.N₀ k := fun k =>
    (C1.T6 k).collar_sub_stage1.trans
      ((subset_union_left.trans subset_union_left).trans (D.hGW_sub k))
  have hBase_small : ∀ k, HasControlDiameter r (p1bEpsInt ε) (C1.T6 k).baseCarrier := by
    intro k
    refine attack3_p1bEps1_chain_budget (k := 2) (by omega) ?_
    let x₀ := (C1.T6 k).collar.collarMap swarm_p1b_3B_anchorCollarPt
    have hnorm := swarm_p1b_3B_anchorCollarPt_norm
    have hprod := (C1.T6 k).product_eq swarm_p1b_3B_anchorCollarPt
      (by rw [hnorm]; exact le_of_lt (C1.T6 k).t₀_lt) (by rw [hnorm])
    have hx₀U : x₀ ∈ H5.U k := hChart_U k ⟨_, Or.inr hprod.1, hprod.2⟩
    have hx₀N : x₀ ∈ D.N₀ k := hCol_N₀ k (mem_range_self _)
    have hU_eps1 : HasControlDiameter r (p1bEps1 ε) (H5.U k) :=
      hasControlDiameter_mono_radius hDelta_le_eps1 (H5.U_small k)
    have hN_eps1 : HasControlDiameter r (p1bEps1 ε) (D.N₀ k) :=
      hasControlDiameter_mono_radius hHr_le_eps1 (D.hN₀_small k)
    have hstep_x0 : ∀ z ∈ (C1.T6 k).baseCarrier,
        dist (r z) (r x₀) < p1bEps1 ε (r z) ∧ dist (r x₀) (r z) < p1bEps1 ε (r x₀) := by
      intro z hz
      rcases hz with hzC | hzCol
      · have hzU := hChart_U k hzC
        exact ⟨hU_eps1 z hzU x₀ hx₀U, hU_eps1 x₀ hx₀U z hzU⟩
      · have hzN := hCol_N₀ k hzCol
        exact ⟨hN_eps1 z hzN x₀ hx₀N, hN_eps1 x₀ hx₀N z hzN⟩
    intro x hx y hy
    refine ⟨![x, x₀, y], rfl, rfl, fun i => ?_⟩
    fin_cases i
    · exact (hstep_x0 x hx).1
    · exact (hstep_x0 y hy).2
  refine ⟨{
    T6' := C1.T6
    F7 := C1.cap7
    preCarrier_allowed := fun k => by
      rw [hUnionEmpty k]
      exact union_subset ((hChart_U k).trans ((H5.U_sub_ext k).trans subset_union_right))
        ((hCol_N₀ k).trans subset_union_left)
    preCarrier_small := fun k => by
      rw [hUnionEmpty k]
      exact hBase_small k
    preCarrier_lf := by
      have hfun : (fun k => (C1.T6 k).baseCarrier ∪
            ⋃ t : (C1.T6 k).tower.Terminal, range (C1.cap7 k t).disc.disc.core) =
          (fun k => (C1.T6 k).baseCarrier) := funext hUnionEmpty
      rw [hfun]
      refine swarm_p1b_3B_locallyFinite_of_proper_and_control P.continuous_r P.proper_r
        H5.U_lf hBase_small fun k => ?_
      let p₀ : complexTwoSpace := circleInPlane 1
      have hp₀ : p₀ ∈ attachingCircle := circleInPlane_attachingCircle 1
      have hmem : (C1.T6 k).Φ ((C1.T6 k).tower.attachingBoundary.chart p₀) ∈
          (C1.T6 k).Φ '' ((C1.T6 k).tower.support ∪ (C1.T6 k).L) :=
        ⟨_, Or.inl ((C1.T6 k).tower.inlet_subset ⟨p₀, hp₀, rfl⟩), rfl⟩
      exact ⟨_, Or.inl hmem, Or.inl (hChart_U k hmem)⟩
    preCarrier_pw := fun k l hne => by
      dsimp only
      rw [hUnionEmpty k, hUnionEmpty l]
      exact v2_attack3_t6_baseCarrier_pairwise_disjoint C1 hne
    F7_int_avoid_base := fun k t => (hEmpty k).elim t
    F7_int_avoid_collar := fun k t => (hEmpty k).elim t
    F7_int_avoid_obs := fun k t => (hEmpty k).elim t
    F7_int_pw := fun k t => (hEmpty k).elim t }⟩

end NonVacuity

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarm_p1b_3B_openThickening_hasControlDiameter
#print axioms Poincare4DModern.Core.swarm_p1b_3B_outletDisk_boundary_mem_support
#print axioms Poincare4DModern.Core.swarm_p1b_3B_locallyFinite_of_proper_and_control
#print axioms Poincare4DModern.Core.swarm_p1b_3B_build_outlet_rooms_Vt
#print axioms Poincare4DModern.Core.swarm_p1b_3B_roomPackaging_uncond
#print axioms Poincare4DModern.Core.swarm_p1b_3B_step3Extra_of_sub1
#print axioms Poincare4DModern.Core.swarm_p1b_3B_step3_of_sub1
#print axioms Poincare4DModern.Core.swarm_p1b_3B_hP1B_v3_of_witnessChain_and_step3Sub1
#print axioms Poincare4DModern.Core.swarm_p1b_3B_hP1B_v3_of_fiveRemainingSublemmas
#print axioms Poincare4DModern.Core.swarm_p1b_3B_exists_separatedCores_of_emptyTerminal
