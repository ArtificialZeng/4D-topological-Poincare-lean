import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_03_Stage4Reduction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_01D_WideShellClosersV5
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02D2_UniversalOutwardCapA4D

/-!
# Frontier #3 (`3 → 2`) Direct `Sub2 + Sub3` Joint Witness Closer — Module 01: Reduction Skeleton
(`BKKPR15_16Stage4_SwarmP1AF3_Close_01_Sub23Skeleton4D`)

Joint witness closer plugging directly into compiled & gated `SwarmP1AExtra_03_Stage4Reduction4D`
and `SwarmP1AV6Attack_01_AuditAndObstructions4D`:
1. **Zero Dead Wrappers**: bypasses `SwarmV5TorusResidual` (54× fill bug),
   `03A.v5geom_wideShellRoute_of_guideChart_4d` (Obs 9A), and unpunctured `coarseBodyEnv` in
   `03B.hPar_clear` (Obs 9D).
2. **Unconditional Frontier #2 Extra (`swarmP1AF3Close_f2_extra_uncond`)**: inhabits
   `P1AWhitneyCompletionWithExtraHyp SwarmP1AF3CloseExtraPred` (`V6AttackFrontier2Extra Qv`) via
   `v6attack_f2_exists_v5_with_extra`.
3. **Exact Joint `Sub2`↔`Sub3` Witness Invariant (`SwarmP1AF3CloseRound1Inv`) & Unconditional
   `Sub3` (`swarmP1AF3Close_sub3_round2ExactCore_uncond`)**: links `S2_r1` to clean outward-repaired
   Round-2 B-caps `M_B k` with post-puncture `(bodyCarrier ∪ openCapsCarrier)` clearance from
   `swarmRound2ExactDualCore Qv k (M_B k)`, discharging ALL of `P1AStage4Sub3_Round2ExactCoreUpdate`
   via `SwarmRound2ExactCoreUpdateData.ofExistingTopCaps` (**5/6 Stage-4 sublemmas now closed**).
4. **Native Double-Chain Scale Budget (`swarmP1AF3Close_scale_twoRoundEta_le_chain3_preSlab`)**:
   native `stage4TwoRoundEta_v4 η_fill` sits two full `chainControlRadius _ 3` steps below
   `swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill)`, absorbing the 54× bug + simultaneous
   5-face `Slab(k)` cup retraction.
5. **2nd-Level Reduction to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**: reduces `hP1A_v3`
   to 4 crisp, Obstruction-7/8/9-free 2nd-level sublemmas (`2A` clean outward caps, `2B` native-scale
   fill, `2C` 5-face `Slab(k)` cup retraction, `2D` post-`y_min` wide-shell pushed branches wired
   through `swarmV5Close_branchResolution_of_pushed_branches`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section NativeRadiiAndFrontier2Extra

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Decoupled `P1AStage3ExtraPred` carrying `V6AttackFrontier2Extra Qv` (zero `v7` churn). -/
abbrev SwarmP1AF3CloseExtraPred : P1AStage3ExtraPred :=
  fun _ _ _ _ _ _ _ _ _ _ Qv _ => V6AttackFrontier2Extra Qv

/-- **Unconditional Frontier #2 Export (`swarmP1AF3Close_f2_extra_uncond`)** via
`v6attack_f2_exists_v5_with_extra` (0 hypotheses). -/
theorem swarmP1AF3Close_f2_extra_uncond :
    P1AWhitneyCompletionWithExtraHyp SwarmP1AF3CloseExtraPred := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨Qv, hF, hG, ⟨hLift⟩, hEx⟩ := v6attack_f2_exists_v5_with_extra η_fill P A
  exact ⟨Qv, hF, hG, hLift, hEx⟩

/-- Post-`Slab(k)`-retraction filling radius: `chainControlRadius topCap 3`. -/
def swarmP1AF3CloseSlabClearFillRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius
    (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)) 3 (by omega)

/-- Pre-`Slab(k)`-retraction native filling radius: one full `chainControlRadius _ 3` step below
`swarmP1AF3CloseSlabClearFillRadius η_fill` for simultaneous 5-face cup retraction headroom. -/
def swarmP1AF3ClosePreSlabFillRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (swarmP1AF3CloseSlabClearFillRadius η_fill) 3 (by omega)

/-- **Native Double-Chain Scale Budget (`swarmP1AF3Close_scale_twoRoundEta_le_chain3_preSlab`)**:
Extends `v6attack_scale_twoRoundEta_le_chain3_topCap` with two extra `chain3` steps for native
simultaneous fill transfer AND simultaneous 5-face `Slab(k)` cup retraction. -/
theorem swarmP1AF3Close_scale_twoRoundEta_le_chain3_preSlab (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤
      chainControlRadius (swarmP1AF3ClosePreSlabFillRadius η_fill) 3 (by omega) t := by
  have hsmall (ε : ControlRadius) : stage4PieceRadius_A3 ε t ≤ ε t / 7680 := by
    rw [stage4PieceRadius_eq_div_A3]
    exact div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 ε t).le (by norm_num)
  unfold stage4TwoRoundEta_v4 swarmP1AF3ClosePreSlabFillRadius swarmP1AF3CloseSlabClearFillRadius
    SwarmV5.swarmTwoRoundTopCapRadius SwarmV5.swarmTwoRoundBranchSubRadius
    SwarmV5.swarmGuidePieceRadius SwarmV5.swarmGuideGropeTightRadius
  have hp1 := hsmall (stage4PieceRadius_A3 (stage4PieceRadius_A3 η_fill))
  have hp2 := hsmall (stage4PieceRadius_A3 η_fill)
  have hp3 := stage4PieceRadius_eq_div_A3 η_fill t
  repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _ (chainControlRadius_one_lipschitz _ (by omega))]
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
  norm_num at *; linarith [(stage4GropeTargetRadius_A3 η_fill).pos t]

/-- Direct specialization of `v6attack_scale_twoRoundEta_le_chain3_topCap`. -/
theorem swarmP1AF3Close_scale_twoRoundEta_le_slabClear (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ swarmP1AF3CloseSlabClearFillRadius η_fill t :=
  v6attack_scale_twoRoundEta_le_chain3_topCap η_fill t

/-- Direct unconditional access to `SwarmV5Close.v5c_exists_outward_capA_universal`. -/
theorem swarmP1AF3Close_outwardCapA_uncond
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {Z_fix : Set M} (hZ_cl : IsClosed Z_fix)
    (hZ_disj : Disjoint ((Qv.Q.transverseSurface k).body.thickening ∪
      Set.range (Qv.Q.torusPuncture k).framing) Z_fix) :
    Nonempty (SwarmV5Close.V5COutwardCapAData Qv hLift k Z_fix) :=
  SwarmV5Close.v5c_exists_outward_capA_universal Qv hLift k hZ_cl hZ_disj

end NativeRadiiAndFrontier2Extra

section JointWitnessInvariantAndUncondSub3

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Exact Joint `Sub2`↔`Sub3` Witness Invariant (`SwarmP1AF3CloseRound1Inv`)**:
Pairs `S2_r1` with clean outward-repaired Round-2 B-caps `M_B k` whose exact dual core
`swarmRound2ExactDualCore Qv k (M_B k)` avoids Stage-1 tori AND the **post-puncture**
`(S2_r1.GA/GB l j).bodyCarrier ∪ openCapsCarrier` (avoiding Obs 9D's unpunctured `coarseBodyEnv`). -/
def SwarmP1AF3CloseRound1Inv : P1AStage4Round1InvPred :=
  fun η_fill _ _ _ _ _ r _ _ _ Qv _ S1 S2_r1 =>
    ∃ M_B : ∀ k : Qv.Q.S.κ,
        SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))),
      (∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
        (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) ∧
      (∀ k, HasControlDiameter r
        (chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
        (Set.range (M_B k).disc.framing)) ∧
      (∀ k l : Qv.Q.S.κ,
        Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
      (∀ k l : Qv.Q.S.κ,
        Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.whitney l).core)) ∧
      (∀ k l j,
        Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
          (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k))) ∧
      (∀ k l j,
        Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GA l j).openCapsCarrier)
          (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
        Disjoint ((S2_r1.GB l j).bodyCarrier ∪ (S2_r1.GB l j).openCapsCarrier)
          (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)))

omit [SecondCountableTopology M] in
private lemma f3close_height1_childCore_sub {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G : SmoothModelGrope4D b 1) :
    (∀ i, Set.range (G.childA i).disc.core ⊆ G.bodyCarrier ∪ G.openCapsCarrier) ∧
    (∀ i, Set.range (G.childB i).disc.core ⊆ G.bodyCarrier ∪ G.openCapsCarrier) := by
  have hOne : ∀ {b' : FramedDiskBoundary M K_obs} (C : SmoothCap4D b'),
      Set.range b'.map ⊆ G.bodyCarrier →
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆ G.openCapsCarrier →
      Set.range C.disc.core ⊆ G.bodyCarrier ∪ G.openCapsCarrier := by
    intro b' C hb hopen; rintro _ ⟨u, rfl⟩
    by_cases hu : (u : Euc 2) ∈ OpenD2
    · exact Or.inr (hopen ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩)
    · have hnorm : ‖(u : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
      exact Or.inl (hb ⟨⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hnorm⟩,
        (C.disc.agrees_boundary _).symm⟩)
  exact ⟨fun i => hOne (G.childA i) (fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩)))
      (fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨i, hy⟩)),
    fun i => hOne (G.childB i) (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩))
      (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩))⟩

lemma f3close_exactNeckAndSlab_subset_dualCore
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {k : Qv.Q.S.κ}
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆
      SwarmV5.swarmRound2ExactDualCore Qv k M_B := by
  rintro y (hNeck | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · exact Or.inl (Or.inl hNeck)
  · exact Or.inl (Or.inr ⟨p, hp, hMB_collar p hp.1⟩)

lemma f3close_exactDualCore_eq_neckSlab_union_core
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {k : Qv.Q.S.κ}
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) :
    SwarmV5.swarmRound2ExactDualCore Qv k M_B =
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪ Set.range M_B.disc.core := by
  ext y; constructor
  · rintro ((hNeck | ⟨p, hp, rfl⟩) | hCore)
    · exact Or.inl (Or.inl hNeck)
    · exact Or.inl (Or.inr ⟨swarmModelMeridianB.framing p, ⟨p, hp, rfl⟩, (hMB_collar p hp.1).symm⟩)
    · exact Or.inr hCore
  · rintro (hNS | hCore)
    · exact f3close_exactNeckAndSlab_subset_dualCore M_B hMB_collar hNS
    · exact Or.inr hCore

/-- `SwarmP1AF3CloseRound1Inv` refines `P1AStage4Round1CleanInv`. -/
theorem swarmP1AF3Close_inv_implies_cleanInv
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (hInv : SwarmP1AF3CloseRound1Inv η_fill Qv hLift S1 S2_r1) :
    P1AStage4Round1CleanInv η_fill Qv hLift S1 S2_r1 := by
  obtain ⟨M_B, hMB_col, -, -, -, -, hS2⟩ := hInv
  intro k l j
  have hsub := f3close_exactNeckAndSlab_subset_dualCore (M_B k) (hMB_col k)
  exact ⟨(hS2 k l j).1.mono subset_union_left hsub, (hS2 k l j).2.mono subset_union_left hsub⟩

/-- **UNCONDITIONAL DISCHARGE OF SUBLEMMA 3 (`swarmP1AF3Close_sub3_round2ExactCore_uncond`)**:
Discharges `P1AStage4Sub3_Round2ExactCoreUpdate Extra SwarmP1AF3CloseRound1Inv` unconditionally for
ANY `Extra : P1AStage3ExtraPred` directly via `SwarmRound2ExactCoreUpdateData.ofExistingTopCaps`! -/
theorem swarmP1AF3Close_sub3_round2ExactCore_uncond (Extra : P1AStage3ExtraPred) :
    P1AStage4Sub3_Round2ExactCoreUpdate Extra SwarmP1AF3CloseRound1Inv := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift _ S1 _ _ S2_r1 hInv
  obtain ⟨M_B, hMB_collar, hMB_small, hMB_col, hMB_whit, hTor, hS2⟩ := hInv
  exact ⟨SwarmV5.SwarmRound2ExactCoreUpdateData.ofExistingTopCaps S2_r1 M_B hMB_collar hMB_small
    hMB_col hMB_whit hTor
    (fun k l j => ⟨(hS2 k l j).1.mono_left subset_union_left, (hS2 k l j).2.mono_left subset_union_left⟩)
    (fun k l j =>
      ⟨fun i => (hS2 k l j).1.mono_left ((f3close_height1_childCore_sub (S2_r1.GA l j)).1 i),
       fun i => (hS2 k l j).1.mono_left ((f3close_height1_childCore_sub (S2_r1.GA l j)).2 i),
       fun i => (hS2 k l j).2.mono_left ((f3close_height1_childCore_sub (S2_r1.GB l j)).1 i),
       fun i => (hS2 k l j).2.mono_left ((f3close_height1_childCore_sub (S2_r1.GB l j)).2 i)⟩)⟩

end JointWitnessInvariantAndUncondSub3

section SecondLevelStructuresAndSublemmas

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Clean outward-repaired A/B cap family constructed BEFORE `S1` (so its closed `carrierUnion`
feeds `Z_extra`, fixing Obs 7A/9B/9C) and supplying `capB` directly as `M_B` in `ofExistingTopCaps`. -/
structure SwarmP1AF3CloseOutwardCaps
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (η_capB : ControlRadius) where
  capA : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
    (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))
  capB : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
    (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))
  capB_collar : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
    (capB k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  capB_small : ∀ k, HasControlDiameter r η_capB (Set.range (capB k).disc.framing)
  capA_disj_whitney : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (capA k).disc.framing) (Set.range (Qv.Q.S.whitney l).core)
  capB_disj_whitney : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (capB k).disc.framing) (Set.range (Qv.Q.S.whitney l).core)
  capA_disj_collar : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (capA k).disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  capB_disj_collar : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (capB k).disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  capA_open_disj_own_body : ∀ k : Qv.Q.S.κ,
    Disjoint ((capA k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening
  capB_open_disj_own_body : ∀ k : Qv.Q.S.κ,
    Disjoint ((capB k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening
  capA_open_disj_own_par : ∀ k (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
    Disjoint ((capA k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      ((SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)
  capB_core_disj_par : ∀ k l (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    Disjoint (Set.range (capB k).disc.core)
      ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
          swarmFullThickTorus4D)
  carrierUnion_closed : IsClosed
    (⋃ k : Qv.Q.S.κ, Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing)

def SwarmP1AF3CloseOutwardCaps.carrierUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {η_capB : ControlRadius} (outCaps : SwarmP1AF3CloseOutwardCaps Qv hLift η_capB) : Set M :=
  ⋃ k : Qv.Q.S.κ, Set.range (outCaps.capA k).disc.framing ∪ Set.range (outCaps.capB k).disc.framing

/-- **Unconditional Stage-1 Exact Dual-Core Clearance**:
Every `outCaps.carrierUnion`-clear Stage-1 handoff `S1` automatically clears
`swarmRound2ExactDualCore Qv k (outCaps.capB k)` on all Stage-1 tori and `.localFill` open balls. -/
theorem SwarmP1AF3CloseOutwardCaps.stage1_torus_and_localFill_clear_exactDual
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {η_capB : ControlRadius} (outCaps : SwarmP1AF3CloseOutwardCaps Qv hLift η_capB)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε outCaps.carrierUnion S1) :
    (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (outCaps.capB k))) ∧
    (∀ k l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}))
        (SwarmV5.swarmRound2ExactDualCore Qv k (outCaps.capB k))) := by
  have hCoreSub (k : Qv.Q.S.κ) : Set.range (outCaps.capB k).disc.core ⊆ outCaps.carrierUnion :=
    (outCaps.capB k).disc.range_core_subset.trans
      (subset_union_right.trans (Set.subset_iUnion (fun m =>
        Set.range (outCaps.capA m).disc.framing ∪ Set.range (outCaps.capB m).disc.framing) k))
  refine ⟨fun k l j => ?_, fun k l j hnot => ?_⟩
  · rw [f3close_exactDualCore_eq_neckSlab_union_core (outCaps.capB k) (outCaps.capB_collar k)]
    refine Disjoint.union_right (hClear.2.1 k l j) ?_
    have hEx := hClear.2.2.2.1 l j
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hEx
      exact hEx.2.mono_right ((hCoreSub k).trans (subset_union_left.trans subset_union_left))
    | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hEx; obtain ⟨K_n, _, hsub, hKn_disj⟩ := hEx
      have hpar : S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hpb := hClear.1 ⟨l, j, hpar⟩
      obtain ⟨_, _, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind l j hk hpar
      have hα0 : 0 < α := by rw [← hα_eq]; exact hpb.1
      have hα200 : α ≤ 1 / 200 := by rw [← hα_eq]; exact hpb.2.1
      have hρ8 : ρ ≤ α / 8 := by rw [← hρ_eq, ← hα_eq]; exact hpb.2.2.1
      exact Disjoint.mono_left hsub (Disjoint.union_left
        (hKn_disj.mono_right ((hCoreSub k).trans (subset_union_left.trans subset_union_left)))
        (outCaps.capB_core_disj_par k m sgn hα0 hα200 hρ0 hρ8).symm)
  · rw [f3close_exactDualCore_eq_neckSlab_union_core (outCaps.capB k) (outCaps.capB_collar k)]
    have hEx := hClear.2.2.2.1 l j
    cases hk : S1.kind l j with
    | parallelTorus => exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill =>
      rw [hk] at hEx
      have hsub_ball : (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
        (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}) :=
        Set.image_mono (Set.image_mono fun _ hp => hp.1.le)
      exact Disjoint.union_right
        (hEx.1.mono hsub_ball ((Set.subset_iUnion (fun m =>
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans (subset_union_right.trans subset_union_left)))
        (hEx.1.mono hsub_ball ((hCoreSub k).trans (subset_union_left.trans subset_union_left)))

/-- Post-`y_min` pushed-forward branch bundle feeding directly into
`SwarmV5Close.swarmV5Close_branchResolution_of_pushed_branches` with post-puncture
`swarmRound2ExactDualCore Qv m (M_B m)` clearance (zero Obstruction 9D!). -/
structure SwarmP1AF3ClosePushedBranchBundle
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))) where
  S_lower : Qv.Q.S.κ → Set M
  hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g
  branchA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisA j) (S_lower k)
  branchB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisB j) (S_lower k)
  hPw : Pairwise fun x y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq =>
    Disjoint
      (match x.2.1, x.2.2 with | .inl j, h => (branchA x.1 j h).bodyEnv | .inr j, h => (branchB x.1 j h).bodyEnv)
      (match y.2.1, y.2.2 with | .inl j, h => (branchA y.1 j h).bodyEnv | .inr j, h => (branchB y.1 j h).bodyEnv)
  hOpen_other : ∀ x y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq, x ≠ y →
    Disjoint
      (match x.2.1, x.2.2 with | .inl j, h => (branchA x.1 j h).openCapsEnv | .inr j, h => (branchB x.1 j h).openCapsEnv)
      (match y.2.1, y.2.2 with | .inl j, h => (branchA y.1 j h).bodyEnv | .inr j, h => (branchB y.1 j h).bodyEnv)
  Ψ : SmoothDiffeo4D M
  bA' : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisA j)
        (S1.T k).stage.toThickened.thickening
  bB' : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisB j)
        (S1.T k).stage.toThickened.thickening
  hbodyA : ∀ k j h, (bA' k j h).bodyEnv = Ψ '' (branchA k j h).bodyEnv
  hbodyB : ∀ k j h, (bB' k j h).bodyEnv = Ψ '' (branchB k j h).bodyEnv
  hopenA : ∀ k j h, (bA' k j h).openCapsEnv = Ψ '' (branchA k j h).openCapsEnv
  hopenB : ∀ k j h, (bB' k j h).openCapsEnv = Ψ '' (branchB k j h).openCapsEnv
  hΨ_ZextA : ∀ k j h, Disjoint (Ψ '' ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv))
    (SwarmV5Close.v5cStage1ExtObstacle S1 k)
  hΨ_ZextB : ∀ k j h, Disjoint (Ψ '' ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv))
    (SwarmV5Close.v5cStage1ExtObstacle S1 k)
  hΨ_openS1A : ∀ k l j h, Disjoint (Ψ '' (branchA k j h).openCapsEnv) (S1.T l).stage.toThickened.thickening
  hΨ_openS1B : ∀ k l j h, Disjoint (Ψ '' (branchB k j h).openCapsEnv) (S1.T l).stage.toThickened.thickening
  hΨ_smA : ∀ k j h, HasControlDiameter r η_branch (Ψ '' ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv))
  hΨ_smB : ∀ k j h, HasControlDiameter r η_branch (Ψ '' ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv))
  hΨ_dualClear : ∀ m k j h,
    Disjoint (Ψ '' ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv))
      (SwarmV5.swarmRound2ExactDualCore Qv m (M_B m)) ∧
    Disjoint (Ψ '' ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv))
      (SwarmV5.swarmRound2ExactDualCore Qv m (M_B m))

/-- **2nd-Level Sublemma `2A`**: Clean outward A/B cap family via `v5c_exists_outward_capA_universal`
and `exists_v5geom_capB_outward_pushOut`. -/
def P1AF3CloseSub2A_CleanOutwardCaps : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    V6AttackFrontier2Extra Qv →
    Nonempty (SwarmP1AF3CloseOutwardCaps Qv hLift
      (chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega)))

/-- **2nd-Level Sublemma `2B`**: Native-scale simultaneous `SwarmFilledPairing` + closed `Z_fill`
at `swarmP1AF3ClosePreSlabFillRadius η_fill` (via `swarmP1AF3Close_scale_twoRoundEta_le_chain3_preSlab`). -/
def P1AF3CloseSub2B_NativeScaleFill : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P),
    ∃ ε : SwarmV5.SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      ∀ {hLift : SwarmCliffordModelLiftEq_v5 Qv} (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
          let l := S1.parTorusLabel x.1 x.2.1 x.2.2
          let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
          |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
          |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) →
        ∃ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε), F.Idx = SwarmV5.SwarmCombinedCapIdx S1 ∧
          ∃ (pair : ∀ a b : F.Idx,
              SwarmV5.SwarmFilledPairing r (swarmP1AF3ClosePreSlabFillRadius η_fill) Qv.Q.bodyObstacle_v4
                (F.cap a).disc.core (F.cap b).disc.core
                {p : ClosedD2 × ClosedD2 | (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                (fun p => manifoldTransverseSign4D P.orient
                  (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
            (Z_fill : Set M),
            IsClosed Z_fill ∧ Disjoint Z_fill Qv.Q.bodyObstacle_v4 ∧
            (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
              ∃ D : C(ClosedD2, M),
                (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
                  whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                    p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                    ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
                Set.range D ⊆ Z_fill ∧
                HasControlDiameter r (swarmP1AF3ClosePreSlabFillRadius η_fill) (Set.range D))

/-- **2nd-Level Sublemma `2C`**: Simultaneous 5-face cup retraction pushing continuous filling
discs off `⋃ k, v6attack_capBOuterSlab Qv k` at `swarmP1AF3CloseSlabClearFillRadius η_fill`. -/
def P1AF3CloseSub2C_SlabCupRetraction : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (_hLift : SwarmCliffordModelLiftEq_v5 Qv),
    V6AttackFrontier2Extra Qv →
    ∀ {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
      (pair : ∀ a b : F.Idx,
        SwarmV5.SwarmFilledPairing r (swarmP1AF3ClosePreSlabFillRadius η_fill) Qv.Q.bodyObstacle_v4
          (F.cap a).disc.core (F.cap b).disc.core
          {p : ClosedD2 × ClosedD2 | (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1)),
      ∃ Z_fill' : Set M,
        IsClosed Z_fill' ∧
        Disjoint Z_fill' (Qv.Q.bodyObstacle_v4 ∪ ⋃ k : Qv.Q.S.κ, v6attack_capBOuterSlab Qv k) ∧
        (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
            (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
          ∃ D' : C(ClosedD2, M),
            (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
              whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
            Set.range D' ⊆ Z_fill' ∧
            HasControlDiameter r (swarmP1AF3CloseSlabClearFillRadius η_fill) (Set.range D'))

/-- **2nd-Level Sublemma `2D`**: Post-`y_min` wide-shell pushed-forward branch bundle (using
`V5GeomWideShellRoute` + `v5geom_wideShell_prepare_and_build` + `swarmV5Close_pushedBranch_mapDiffeoRel`
with post-puncture `swarmRound2ExactDualCore` clearance, zero Obstructions 9A–9D). -/
def P1AF3CloseSub2D_WideShellPushedBranches : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    V6AttackFrontier2Extra Qv →
    ∀ (outCaps : SwarmP1AF3CloseOutwardCaps Qv hLift
        (chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega)))
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      P1AStage4Stage1Clear ε outCaps.carrierUnion S1 →
      ∀ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε) (_hIdx : F.Idx = SwarmV5.SwarmCombinedCapIdx S1)
        (pair : ∀ a b : F.Idx,
          SwarmV5.SwarmFilledPairing r (swarmP1AF3ClosePreSlabFillRadius η_fill) Qv.Q.bodyObstacle_v4
            (F.cap a).disc.core (F.cap b).disc.core
            {p : ClosedD2 × ClosedD2 | (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
              (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
            (fun p => manifoldTransverseSign4D P.orient
              (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
        (Z_fill' : Set M),
        IsClosed Z_fill' →
        Disjoint Z_fill' (Qv.Q.bodyObstacle_v4 ∪ ⋃ k : Qv.Q.S.κ, v6attack_capBOuterSlab Qv k) →
        (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
            (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
          ∃ D' : C(ClosedD2, M),
            (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
              whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
            Set.range D' ⊆ Z_fill' ∧
            HasControlDiameter r (swarmP1AF3CloseSlabClearFillRadius η_fill) (Set.range D')) →
        Nonempty (SwarmP1AF3ClosePushedBranchBundle
          (η_branch := SwarmV5.swarmGuidePieceRadius η_fill) S1 outCaps.capB)

end SecondLevelStructuresAndSublemmas

section MasterReductionToFrozenHP1A_v3

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Joint `Sub2` Closer (`swarmP1AF3Close_sub2_of_sublemmas`)**:
Wires `2A` + `2B` + `2C` + `2D` through `SwarmV5Close.swarmV5Close_branchResolution_of_pushed_branches`
and `SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches` into `P1AStage4Sub2_Round1BranchHandoff`. -/
theorem swarmP1AF3Close_sub2_of_sublemmas
    (h2A : P1AF3CloseSub2A_CleanOutwardCaps)
    (h2B : P1AF3CloseSub2B_NativeScaleFill)
    (h2C : P1AF3CloseSub2C_SlabCupRetraction)
    (h2D : P1AF3CloseSub2D_WideShellPushedBranches) :
    P1AStage4Sub2_Round1BranchHandoff SwarmP1AF3CloseExtraPred SwarmP1AF3CloseRound1Inv := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨outCaps⟩ := h2A η_fill Qv hLift hEx
  obtain ⟨ε, hε, hFill⟩ := h2B η_fill Qv
  refine ⟨ε, outCaps.carrierUnion, fun i => (hε i).1, outCaps.carrierUnion_closed, ?_, ?_,
    fun S1 hClear => ?_⟩
  · intro l
    exact disjoint_iUnion_right.mpr fun k =>
      Disjoint.union_right (outCaps.capA_disj_whitney k l).symm (outCaps.capB_disj_whitney k l).symm
  · intro l
    exact disjoint_iUnion_right.mpr fun k =>
      Disjoint.union_right (outCaps.capA_disj_collar k l).symm (outCaps.capB_disj_collar k l).symm
  · obtain ⟨F, hIdx, pair, _, _, _, _⟩ :=
      hFill S1 (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)
    obtain ⟨Z_fill', hZf'_cl, hZf'_disj, hZf'_disc⟩ := h2C η_fill Qv hLift hEx F pair
    obtain ⟨B⟩ := h2D η_fill Qv hLift hEx outCaps hε S1 hClear F hIdx pair Z_fill' hZf'_cl hZf'_disj hZf'_disc
    obtain ⟨R, _, hRA, hRB⟩ := SwarmV5Close.swarmV5Close_branchResolution_of_pushed_branches
      B.hG_eq B.branchA B.branchB B.hPw B.hOpen_other B.Ψ B.bA' B.bB'
      B.hbodyA B.hbodyB B.hopenA B.hopenB B.hΨ_ZextA B.hΨ_ZextB
      B.hΨ_openS1A B.hΨ_openS1B B.hΨ_smA B.hΨ_smB
    obtain ⟨S2_r1, hBA, hBB, hOA, hOB⟩ := SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches S1
      (SwarmV5.swarmGuide_twoRound_loopFill_le_pieceRadius η_fill) R
    obtain ⟨hTor_dual, hLoc_dual⟩ := outCaps.stage1_torus_and_localFill_clear_exactDual hClear
    refine ⟨S2_r1, outCaps.capB, outCaps.capB_collar, outCaps.capB_small,
      fun k l => (outCaps.capB_disj_collar k l).mono_left (outCaps.capB k).disc.range_core_subset,
      fun k l => (outCaps.capB_disj_whitney k l).mono_left (outCaps.capB k).disc.range_core_subset,
      hTor_dual, fun k l j => ?_⟩
    have hEnvClear :
        Disjoint (R.totalBodyEnv l (.inl j) ∪ R.totalOpenCapsEnv l (.inl j))
          (SwarmV5.swarmRound2ExactDualCore Qv k (outCaps.capB k)) ∧
        Disjoint (R.totalBodyEnv l (.inr j) ∪ R.totalOpenCapsEnv l (.inr j))
          (SwarmV5.swarmRound2ExactDualCore Qv k (outCaps.capB k)) := by
      unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv
        SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv
      dsimp only
      by_cases hpar : S1.isParTorus l (j.cast (R.hG_eq l))
      · simp only [hpar, ↓reduceDIte]
        rw [(hRA l j hpar).1, (hRA l j hpar).2, (hRB l j hpar).1, (hRB l j hpar).2,
          ← Set.image_union, ← Set.image_union]
        exact B.hΨ_dualClear k l j hpar
      · simp only [hpar, ↓reduceDIte, union_self]
        have hloc := hLoc_dual k l (j.cast (R.hG_eq l)) hpar
        exact ⟨hloc, hloc⟩
    exact ⟨hEnvClear.1.mono_left (union_subset_union (hBA l j) (hOA l j)),
      hEnvClear.2.mono_left (union_subset_union (hBB l j) (hOB l j))⟩

/-- **Stage-4 Torus Attachments Closer** via `swarmP1AExtra_torus_of_sub2_sub3`. -/
theorem swarmP1AF3Close_torus_of_sublemmas
    (h2A : P1AF3CloseSub2A_CleanOutwardCaps)
    (h2B : P1AF3CloseSub2B_NativeScaleFill)
    (h2C : P1AF3CloseSub2C_SlabCupRetraction)
    (h2D : P1AF3CloseSub2D_WideShellPushedBranches) :
    P1AStage4TorusAttachmentsWithExtraHyp SwarmP1AF3CloseExtraPred :=
  swarmP1AExtra_torus_of_sub2_sub3
    (swarmP1AF3Close_sub2_of_sublemmas h2A h2B h2C h2D)
    (swarmP1AF3Close_sub3_round2ExactCore_uncond SwarmP1AF3CloseExtraPred)

/-- **FLAGSHIP END-TO-END REDUCTION TO UNTOUCHED FROZEN `Poincare4DModern.Core.hP1A_v3`**:
Closes Frontier #2 (`v6attack_f2_exists_v5_with_extra`) + Stage-4 Sub1/Sub3/Sub4/Sub5/Sub6
UNCONDITIONALLY, reducing untouched frozen `Poincare4DModern.Core.hP1A_v3` strictly to
2nd-level sublemmas `2A`, `2B`, `2C`, `2D`! -/
theorem swarmP1AF3Close_hP1A_v3_of_sublemmas
    (h2A : P1AF3CloseSub2A_CleanOutwardCaps)
    (h2B : P1AF3CloseSub2B_NativeScaleFill)
    (h2C : P1AF3CloseSub2C_SlabCupRetraction)
    (h2D : P1AF3CloseSub2D_WideShellPushedBranches) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_extra_and_sub2_sub3
    swarmP1AF3Close_f2_extra_uncond
    (swarmP1AF3Close_sub2_of_sublemmas h2A h2B h2C h2D)
    (swarmP1AF3Close_sub3_round2ExactCore_uncond SwarmP1AF3CloseExtraPred)

end MasterReductionToFrozenHP1A_v3

#print axioms swarmP1AF3Close_f2_extra_uncond
#print axioms swarmP1AF3Close_scale_twoRoundEta_le_chain3_preSlab
#print axioms swarmP1AF3Close_outwardCapA_uncond
#print axioms swarmP1AF3Close_inv_implies_cleanInv
#print axioms swarmP1AF3Close_sub3_round2ExactCore_uncond
#print axioms SwarmP1AF3CloseOutwardCaps.stage1_torus_and_localFill_clear_exactDual
#print axioms swarmP1AF3Close_sub2_of_sublemmas
#print axioms swarmP1AF3Close_torus_of_sublemmas
#print axioms swarmP1AF3Close_hP1A_v3_of_sublemmas
end Poincare4DModern.Core
