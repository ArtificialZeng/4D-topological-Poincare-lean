import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_SixLevelRim4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 — Step 2A Unconditional Closure (`OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D`)

Unconditionally closes Pillar B named sublemma 2A (`P1BDirectV2Step2Sub1_SixLevelBody` with
`Extra1 := True`) directly from the compiled 6-level rim realization
`p1bStep2_exists_rerootedSixLevelRim` (`OAI_SwarmP1BDirect_Step2_SixLevelRim4D`), and exports
the full enriched 6-level body bundle (`P1BDirectSixLevelBodyEnriched`) carrying:

1. `body : P1BDirectSixLevelBodyFamily D H5` (all four `D.Q.dual` clearances),
2. `rim : ∀ k, P1BDirectRerootedSixLevelRim D H5 k` (with `(rim k).extra.T6 = body.T6 k`),
3. `T6_dual_L_clear : ∀ k, Disjoint (range (D.Q.dual k).framing) ((body.T6 k).Φ '' (body.T6 k).L)`,
4. `T6_dual_stage1_slice`: exact set-equality characterization of
   `range (D.Q.dual k).framing ∩ ((body.T6 k).Φ '' r₁.surface.image)` as the fiber disk at
   `D.Q.hitSphere k`,
5. `T6_stage1_patch_core_iff`: coordinate form of the positive Stage-1 `D.Q.dual` slice.

Also provides direct Step-2 reductions (`swarm_p1b_2A_step2_of_sub2`,
`swarm_p1b_2A_step2Extra_of_sub2`, `swarm_p1b_2A_step2_of_enrichedCaps`, and
`swarm_p1b_2A_step2Extra_of_enrichedCaps`) ready for downstream `p1b-2B` and `integrator`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Pointwise Dual-L Clearance & Exact Stage-1 Dual Slice on `SixLevelExtra` -/

section ExtraExports

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Any `E : P1BDirectRerootedSixLevelExtra D H5 k` automatically satisfies
`Disjoint (range (D.Q.dual k).framing) (E.T6.Φ '' E.T6.L)`. -/
theorem swarm_p1b_2A_extra_dual_L_clear
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 k) :
    Disjoint (range (D.Q.dual k).framing) (E.T6.Φ '' E.T6.L) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨s, v⟩, rfl⟩ hxL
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

/-- Exact set-equality characterization of the Stage-1 `D.Q.dual k` intersection slice on any
`E : P1BDirectRerootedSixLevelExtra D H5 k`: `range (D.Q.dual k).framing` meets
`E.T6.Φ '' r₁.surface.image` in precisely the normal fiber disk at `D.Q.hitSphere k`. -/
theorem swarm_p1b_2A_extra_dual_stage1_slice
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 k)
    (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower)
    (hEq : E.T6.tower = Tower.attach r₁ h₁) :
    range (D.Q.dual k).framing ∩ (E.T6.Φ '' r₁.surface.image) =
      (fun v : ClosedD2 => (D.Q.dual k).framing (D.Q.hitSphere k, v)) '' univ := by
  ext x
  constructor
  · rintro ⟨⟨⟨s, v⟩, rfl⟩, hxImg⟩
    by_cases hs : s ∈ range (D.Q.patch k)
    · obtain ⟨u, rfl⟩ := hs
      rw [D.Q.product_patch k u v] at hxImg
      have hw : ‖(D.Q.hitBase k + D.Q.patchRadius k • v.1) - D.Q.hitBase k‖ ≤
          D.Q.patchRadius k := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (D.Q.patchRadius_pos k).le]
        exact mul_le_of_le_one_right (D.Q.patchRadius_pos k).le (mem_closedBall_zero_iff.mp v.2)
      have hu : ‖(u : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
      have hu0 : (u : Euc2) = 0 :=
        (E.stage1_patch_core_iff r₁ h₁ hEq _ u.1 hw hu).mp hxImg
      have hu_eq : u = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hu0
      refine ⟨v, mem_univ v, ?_⟩
      rw [hu_eq, D.Q.patch_center k]
    · exfalso
      have hsub : r₁.surface.image ⊆ E.T6.tower.support := by
        intro z hz
        rw [hEq]
        exact Or.inl ((r₁.support_of_single_sheet (by simp)).symm ▸ hz)
      exact disjoint_left.mp E.dual_outside_patch_clear
        ⟨(s, v), hs, rfl⟩ (image_mono (hsub.trans subset_union_left) hxImg)
  · rintro ⟨v, -, rfl⟩
    dsimp only
    refine ⟨⟨(D.Q.hitSphere k, v), rfl⟩, ?_⟩
    rw [← D.Q.patch_center k, D.Q.product_patch k ⟨0, mem_closedBall_self zero_le_one⟩ v]
    have hw : ‖(D.Q.hitBase k + D.Q.patchRadius k • v.1) - D.Q.hitBase k‖ ≤
        D.Q.patchRadius k := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (D.Q.patchRadius_pos k).le]
      exact mul_le_of_le_one_right (D.Q.patchRadius_pos k).le (mem_closedBall_zero_iff.mp v.2)
    exact (E.stage1_patch_core_iff r₁ h₁ hEq _ 0 hw (by simp)).mpr rfl

/-- Enriched 6-level body bundle for `p1b-2B` (and Route-A Step-3 consumers): pairs
`P1BDirectSixLevelBodyFamily D H5` with the underlying `P1BDirectRerootedSixLevelRim` family
(sharing the exact same `T6 k` charts), plus `T6_dual_L_clear`, exact `T6_dual_stage1_slice`,
and coordinate `T6_stage1_patch_core_iff`. -/
structure P1BDirectSixLevelBodyEnriched
    (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D) where
  body : P1BDirectSixLevelBodyFamily D H5
  rim : ∀ k, P1BDirectRerootedSixLevelRim D H5 k
  T6_eq : ∀ k, (rim k).extra.T6 = body.T6 k
  T6_dual_L_clear : ∀ k,
    Disjoint (range (D.Q.dual k).framing) ((body.T6 k).Φ '' (body.T6 k).L)
  T6_dual_stage1_slice : ∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
    (body.T6 k).tower = Tower.attach r₁ h₁ →
    range (D.Q.dual k).framing ∩ ((body.T6 k).Φ '' r₁.surface.image) =
      (fun v : ClosedD2 => (D.Q.dual k).framing (D.Q.hitSphere k, v)) '' univ
  T6_stage1_patch_core_iff : ∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
    (body.T6 k).tower = Tower.attach r₁ h₁ →
    ∀ (w v : Euc2), ‖w - D.Q.hitBase k‖ ≤ D.Q.patchRadius k → ‖v‖ ≤ 1 →
      ((D.G_W k).stage1.baseMap (euc2ProdToEuc4 (w, v)) ∈ (body.T6 k).Φ '' r₁.surface.image ↔
        v = 0)

end ExtraExports

/-! ## Section 2 — Unconditional Closure of `P1BDirectV2Step2Sub1_SixLevelBody` & Enriched Export -/

/-- **UNCONDITIONAL ENRICHED 6-LEVEL BODY EXISTENCE (for `p1b-2B`)**:
For arbitrary `(ε, P, OG, D, H5)`, unconditionally constructs `P1BDirectSixLevelBodyEnriched D H5`
carrying `P1BDirectSixLevelBodyFamily D H5`, `P1BDirectRerootedSixLevelRim D H5 k`,
`T6_dual_L_clear`, `T6_dual_stage1_slice`, and `T6_stage1_patch_core_iff`. -/
theorem swarm_p1b_2A_exists_enriched_sixLevelBody_uncond :
    ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
      (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D),
      Nonempty (P1BDirectSixLevelBodyEnriched D H5) := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5
  let R6 : ∀ k, P1BDirectRerootedSixLevelRim D H5 k :=
    fun k => Classical.choice (p1bStep2_exists_rerootedSixLevelRim D H5 k)
  exact ⟨{
    body := {
      T6 := fun k => (R6 k).extra.T6
      T6_dual_foreign_clear := fun k l hne => (R6 l).extra.dual_foreign_clear k hne
      T6_dual_collar_clear := fun k => (R6 k).extra.dual_collar_clear
      T6_dual_outside_patch_clear := fun k => (R6 k).extra.dual_outside_patch_clear
      T6_dual_higher_clear := fun k r₁ h₁ heq i => (R6 k).extra.dual_higher_clear r₁ h₁ heq i }
    rim := R6
    T6_eq := fun _ => rfl
    T6_dual_L_clear := fun k => swarm_p1b_2A_extra_dual_L_clear (R6 k).extra
    T6_dual_stage1_slice := fun k r₁ h₁ heq =>
      swarm_p1b_2A_extra_dual_stage1_slice (R6 k).extra r₁ h₁ heq
    T6_stage1_patch_core_iff := fun k r₁ h₁ heq w v hw hv =>
      (R6 k).extra.stage1_patch_core_iff r₁ h₁ heq w v hw hv }⟩

/-- **PRIMARY UNCONDITIONAL CLOSURE (`1/6` Pillar B Named Sublemma 2A)**:
Closes `Poincare4DModern.Core.P1BDirectV2Step2Sub1_SixLevelBody (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)`
unconditionally for every `H5 : P1BDirectHeight5GropeFamily D`. -/
theorem swarm_p1b_2A_sixLevelBody_uncond :
    P1BDirectV2Step2Sub1_SixLevelBody (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 _
  obtain ⟨E6⟩ := swarm_p1b_2A_exists_enriched_sixLevelBody_uncond ε P OG D H5
  exact ⟨E6.body⟩

/-- Parametric Step-2A closure for any witness-chain predicate `Extra1`. -/
theorem swarm_p1b_2A_sixLevelBody_of_extra1 (Extra1 : P1BDirectV2Extra1Pred) :
    P1BDirectV2Step2Sub1_SixLevelBody Extra1 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 _
  exact swarm_p1b_2A_sixLevelBody_uncond ε P OG D H5 trivial

/-! ## Section 3 — Step-2 Reductions with Sublemma 2A Discharged (for `p1b-2B` & `integrator`) -/

/-- Enriched Step-2 output predicate exporting `T6_dual_L_clear`, exact `T6_dual_stage1_slice`,
and coordinate `stage1_patch_core_iff` on `C1 : P1BDirectOneStoreyCappedTowerV2 D H5`. -/
def P1BDirectV2Step2A_EnrichedExtra2 : P1BDirectV2Extra2Pred :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ D _ C1 =>
    (∀ k, Disjoint (range (D.Q.dual k).framing) ((C1.T6 k).Φ '' (C1.T6 k).L)) ∧
    (∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      (C1.T6 k).tower = Tower.attach r₁ h₁ →
      range (D.Q.dual k).framing ∩ ((C1.T6 k).Φ '' r₁.surface.image) =
        (fun v : ClosedD2 => (D.Q.dual k).framing (D.Q.hitSphere k, v)) '' univ) ∧
    (∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      (C1.T6 k).tower = Tower.attach r₁ h₁ →
      ∀ (w v : Euc2), ‖w - D.Q.hitBase k‖ ≤ D.Q.patchRadius k → ‖v‖ ≤ 1 →
        ((D.G_W k).stage1.baseMap (euc2ProdToEuc4 (w, v)) ∈ (C1.T6 k).Φ '' r₁.surface.image ↔
          v = 0))

/-- Enriched Step-2B cap-construction hypothesis consuming `P1BDirectSixLevelBodyEnriched D H5`
(giving `p1b-2B` full access to `rim`, `extra`, `T6_dual_L_clear`, and `T6_dual_stage1_slice`). -/
def P1BDirectV2Step2A_CapsFromEnrichedHyp : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (E6 : P1BDirectSixLevelBodyEnriched D H5),
    ∃ cap7 : ∀ k (t : (E6.body.T6 k).tower.Terminal),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((E6.body.T6 k).tower.terminalBoundary t) (E6.body.T6 k).Φ
          ((E6.body.T6 k).D_o t) ((E6.body.T6 k).U_mod t),
      (∀ k t l, Disjoint ((cap7 k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (E6.body.T6 l).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (range (cap7 k t).disc.disc.framing) (E6.body.T6 l).baseCarrier) ∧
      (∀ k t, Disjoint (range (cap7 k t).disc.disc.framing) OG.obstacleWExt) ∧
      (∀ k t, HasControlDiameter r (p1bEps1 ε) (range (cap7 k t).disc.disc.framing))

/-- Direct Step-2 reduction: discharges `P1BDirectV2Step2Sub1_SixLevelBody` unconditionally,
reducing literal `P1BDirectV2Step2` to `P1BDirectV2Step2Sub2_Level7BalancedCaps` alone. -/
theorem swarm_p1b_2A_step2_of_sub2
    (h2b : P1BDirectV2Step2Sub2_Level7BalancedCaps (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)) :
    P1BDirectV2Step2 :=
  swarm_p1bDirectV2_step2_of_sublemmas ⟨swarm_p1b_2A_sixLevelBody_uncond, h2b⟩

/-- Witness-chain Step-2 reduction with `Extra1`: discharges Sublemma 2A unconditionally. -/
theorem swarm_p1b_2A_step2Extra_of_sub2
    {Extra1 : P1BDirectV2Extra1Pred}
    (h2b : P1BDirectV2Step2Sub2_Level7BalancedCaps Extra1) :
    P1BDirectV2Step2ExtraHyp Extra1 (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  swarm_p1bDirectV2_step2Extra_of_sublemmas ⟨swarm_p1b_2A_sixLevelBody_of_extra1 Extra1, h2b⟩

/-- Witness-chain Step-2 reduction from `P1BDirectV2Step2A_CapsFromEnrichedHyp`, exporting
`P1BDirectV2Step2A_EnrichedExtra2` (`T6_dual_L_clear ∧ T6_dual_stage1_slice ∧ stage1_patch_core_iff`). -/
theorem swarm_p1b_2A_step2Extra_of_enrichedCaps
    (h2b : P1BDirectV2Step2A_CapsFromEnrichedHyp) :
    P1BDirectV2Step2ExtraHyp (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      P1BDirectV2Step2A_EnrichedExtra2 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 _
  obtain ⟨E6⟩ := swarm_p1b_2A_exists_enriched_sixLevelBody_uncond ε P OG D H5
  obtain ⟨cap7, hOpen, hFor, hObs, hSm⟩ := h2b ε P OG D H5 E6
  exact ⟨{
    T6 := E6.body.T6
    T6_dual_foreign_clear := E6.body.T6_dual_foreign_clear
    T6_dual_collar_clear := E6.body.T6_dual_collar_clear
    T6_dual_outside_patch_clear := E6.body.T6_dual_outside_patch_clear
    T6_dual_higher_clear := E6.body.T6_dual_higher_clear
    cap7 := cap7
    cap7_open_disj_base := hOpen
    cap7_foreign_base := hFor
    cap7_disj_obs := hObs
    cap7_small := hSm },
    ⟨E6.T6_dual_L_clear, E6.T6_dual_stage1_slice, E6.T6_stage1_patch_core_iff⟩⟩

/-- Literal `P1BDirectV2Step2` from `P1BDirectV2Step2A_CapsFromEnrichedHyp` alone. -/
theorem swarm_p1b_2A_step2_of_enrichedCaps
    (h2b : P1BDirectV2Step2A_CapsFromEnrichedHyp) :
    P1BDirectV2Step2 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5
  obtain ⟨C1, -⟩ := swarm_p1b_2A_step2Extra_of_enrichedCaps h2b ε P OG D H5 trivial
  exact ⟨C1⟩

end Poincare4DModern.Core
