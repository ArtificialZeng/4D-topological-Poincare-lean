import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalF2Close_01_UncondP1AWhitneyV54D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Canon4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Decoupled `Extra` Interface & Unconditional Frontier #2 Export
(`BKKPR15_16Stage4_SwarmP1AExtra_01_TargetAndUncondExport4D`)

Implements Claude Lead Msg 09 §2.2 (`coord_lead/W2/CLAUDE_LEAD_MSG_09.md`):
- **No `v7` interface version churn**: extra geometric properties satisfied by our closed
  Frontier #2 witness live in an independent predicate bundle `Extra : P1AStage3ExtraPred`
  (exact analogue of `swarmV5Final_m3Witness_A1_of_extra`), keeping `P1APreparedStage3Output_v5`
  and `SwarmCliffordModelLiftEq_v5` completely untouched.
- **Parametric Reduction to Untouched Frozen `hP1A_v3`**:
  `swarmP1AExtra_hP1A_v3_of_extra : P1AWhitneyCompletionWithExtraHyp Extra →
    P1AStage4TorusAttachmentsWithExtraHyp Extra → Poincare4DModern.Core.hP1A_v3`.
- **Initial Unconditional `Extra` Bundle (`SwarmP1AStage3ExtraCore`)** — every field documents
  the compiled obstruction it addresses and its unconditional proof on closed Frontier #2:
  1. `capA_matches_model_collar`:
     - Addresses compiled Obstruction 7B (`SwarmV5Geom.v5geom_obstruction7B_manifold_breaks_pairing`,
       Claude PASS `49,857`, missing `capA` model-collar match for outward re-bending).
     - Unconditionally proved on closed Frontier #2 directly from `SwarmV5TubedCapsPackage.capA_outer_eq`
       inside `swarmV5FinalM3_exists_of_repairedFill` + `swarmV5FinalF2Close_exists_base_m1_m2_and_repaired`.
  2. `cornerChart_imgBall_pairwise_disjoint`:
     - Addresses compiled conditional Obstruction 8 (`SwarmV5Close.v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs`,
       Claude PASS `53,768`), whose 3-chart `03C1` realization requires overlapping `cornerChart`s
       to form a linking 2-sphere `S²_link ⊆ Slab₁ ∪ Slab₂`.
     - Unconditionally proved on closed Frontier #2 directly from `m2.S3'.pkg.CC.pairwise_disjoint`.

Additional fields (such as `cap_inner_disj_own_body` or any property identified by `#75`'s audit)
can be added purely by strengthening the existence theorem into `swarmP1AExtra_hP1A_v3_of_extra`
without ever modifying `P1APreparedStage3Output_v5` or creating a new interface version.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section DecoupledExtraSpec

/-- Type of an extensible Frontier #3 `Extra` predicate bundle on a `v5` Stage-3 output `(Qv, hLift)`. -/
abbrev P1AStage3ExtraPred : Type 1 :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (Qv : P1APreparedStage3Output_v5 η_fill P),
    SwarmCliffordModelLiftEq_v5 Qv → Prop

/-- Strengthened Frontier #2 existence statement exporting an arbitrary `Extra : P1AStage3ExtraPred`. -/
def P1AWhitneyCompletionWithExtraHyp (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ Qv : P1APreparedStage3Output_v5 η_fill P,
      (∀ i, (Qv.Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Qv.Q.S.G' i).core = (A.G i).core) ∧
      ∃ hLift : SwarmCliffordModelLiftEq_v5 Qv, Extra η_fill P Qv hLift

/-- Frontier #3 Stage-4 torus-attachment target assuming `(Qv, hLift)` satisfies `Extra`. -/
def P1AStage4TorusAttachmentsWithExtraHyp (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
    ∃ (δ : ∀ k : Qv.Q.S.κ, (C k).Sizes)
      (B : P1ASeparatedBaseFamilies_piece_v5 Qv.Q C δ)
      (ρ : ∀ k : Qv.Q.S.κ, (B.base k).Thinning)
      (t : ∀ k : Qv.Q.S.κ, P1ATorusChartPieces_piece_v5 (C k) (δ k) ((B.base k).F (ρ k))),
      let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece_v5.tubing (B.base k) (ρ k) (t k)
      ∃ (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (T k).stage),
        Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A) ∧
        Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
          (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints))

/-- Single-witness Stage-4 handoff assembly into untouched frozen `P1BGeometricHandoffV3`. -/
theorem swarmP1AExtra_stage4_v3_of_single_torus
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hSingle :
      let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
      ∃ (δ : ∀ k : Qv.Q.S.κ, (C k).Sizes)
        (B : P1ASeparatedBaseFamilies_piece_v5 Qv.Q C δ)
        (ρ : ∀ k : Qv.Q.S.κ, (B.base k).Thinning)
        (t : ∀ k : Qv.Q.S.κ, P1ATorusChartPieces_piece_v5 (C k) (δ k) ((B.base k).F (ρ k))),
        let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece_v5.tubing (B.base k) (ρ k) (t k)
        ∃ (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (T k).stage),
          Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A) ∧
          Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
            (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints))) :
    ∃ (N₀ : Qv.Q.toOG_twoRound.κ → Set M)
      (G_W : ∀ k : Qv.Q.toOG_twoRound.κ, SmoothModelHeight2Grope4D (Qv.Q.toOG_twoRound.b_W k)),
      (∀ k, Disjoint (N₀ k) Qv.Q.toOG_twoRound.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (Qv.Q.toOG_twoRound.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k l, Disjoint (N₀ k) ((Qv.Q.toOG_twoRound.outerCollar l).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k l, k ≠ l → Disjoint (N₀ k) (Set.range (Qv.Q.toOG_twoRound.outerCollar l).collarMap)) ∧
      Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, (Qv.Q.toOG_twoRound.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet) ∧
      Nonempty (P1BGeometricHandoffV3 Qv.Q.toOG_twoRound N₀ G_W) := by
  classical
  obtain ⟨δ, B, ρ, t, A, ⟨hPieces⟩, ⟨D⟩⟩ := hSingle
  let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece_v5.tubing (B.base k) (ρ k) (t k)
  let G (k : Qv.Q.S.κ) := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  have hex (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece_v5.exists_final_inwardMatch
    (B.base k) (ρ k) (B.a_room k).2 (t k) (A k)
  choose e hecd heinv heclosed hebdry heMatch heClear using hex
  let H : P1BGeometricHandoffV3 Qv.Q.toOG_twoRound (fun _ => Set.univ) G := {
    dual := D.dual
    dual_regular := D.dual_regular
    hitBase := D.hitBase
    hitSphere := D.hitSphere
    patchRadius := D.patchRadius
    patchRadius_pos := D.patchRadius_pos
    hit_room := D.hit_room
    hit_avoids_punctures := D.hit_avoids_punctures
    patch := D.patch
    patch_embedding := D.patch_embedding
    patch_center := D.patch_center
    product_patch := D.product_patch
    hit_eq := D.hit_eq
    hit_unique := D.hit_unique
    hit_preimage_unique := D.hit_preimage_unique
    hit_transverse := D.hit_transverse
    hit_sign := D.hit_sign
    dual_outside_patch_clear := D.dual_outside_patch_clear
    dual_higherA_clear := D.dual_higherA_clear
    dual_higherB_clear := D.dual_higherB_clear
    dual_foreign_body_clear := D.dual_foreign_body_clear
    dual_caps_clear := D.dual_caps_clear
    dual_protected_collar_clear := D.dual_protected_collar_clear
    dual_sub := fun _ => by simp
    collarDomain := Qv.Q.collarDomain
    collarExt := Qv.Q.collarExt
    collarDomain_open := Qv.Q.collarDomain_open
    collarDomain_contains := Qv.Q.collarDomain_contains
    collarExt_smooth := Qv.Q.collarExt_smooth
    collarExt_regular := Qv.Q.collarExt_regular
    collarExt_eq := Qv.Q.collarExt_eq
    diskReparam := e
    diskReparam_cd := hecd
    diskReparam_inv_cd := heinv
    diskReparam_closed := heclosed
    diskReparam_boundary := hebdry
    collar_inward_match := heMatch
    collar_inward_clear_punctures := heClear }
  exact assemble_twoScale_prop16_2_gropes_v3 Qv.Q.toOG_twoRound T A hPieces H D.carrier_small
    D.foreign_collar_clear

/-- **Parametric `Extra`-Witness Reduction to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**
(no `v7` interface version needed; works for any strengthened `Extra : P1AStage3ExtraPred`). -/
theorem swarmP1AExtra_hP1A_v3_of_extra
    {Extra : P1AStage3ExtraPred}
    (hW : P1AWhitneyCompletionWithExtraHyp Extra)
    (hT : P1AStage4TorusAttachmentsWithExtraHyp Extra) :
    Poincare4DModern.Core.hP1A_v3 := by
  intro η_fill
  refine ⟨p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill), ?_⟩
  intro M _ _ _ _ r K ι P
  obtain ⟨A⟩ := p1a_casson_geometric_fine_of_sequential_pending
    swarm_p1a_casson_sequential_pending (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) P
  obtain ⟨Qv, _, _, hLift, hExtra⟩ := hW (stage4TwoRoundEta_v4 η_fill) P A
  exact ⟨Qv.Q.toOG_twoRound,
    swarmP1AExtra_stage4_v3_of_single_torus Qv (hT η_fill Qv hLift hExtra)⟩

end DecoupledExtraSpec

/-! ## Section 2 — Initial Unconditional `Extra` Bundle Exported from Closed Frontier #2 -/

section UncondExtraCoreExport

/-- Initial decoupled `Extra` bundle on `(Qv, hLift)`:
1. `capA_matches_model_collar` — addresses compiled Obstruction 7B (`49,857`), proved from `Caps.capA_outer_eq`.
2. `cornerChart_imgBall_pairwise_disjoint` — addresses compiled Obstruction 8 (`53,768`, 3-chart
   overlapping `03C1` construction), proved from `m2.S3'.pkg.CC.pairwise_disjoint`. -/
structure SwarmP1AStage3ExtraCore
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (Qv : P1APreparedStage3Output_v5 η_fill P)
    (_hLift : SwarmCliffordModelLiftEq_v5 Qv) : Prop where
  capA_matches_model_collar :
    ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      preparedCapFraming (Qv.Q.transverseSurface k)
        (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)) p =
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing p)
  cornerChart_imgBall_pairwise_disjoint :
    Pairwise (Disjoint on fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.imgBall)

/-- Unconditional extraction of `SwarmP1AStage3ExtraCore` from ANY `(S3, Caps)` fed into
`swarmV5_assemble_v5_canon`. -/
theorem swarmP1AExtra_assemble_has_extraCore
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (S3 : SwarmW09Stage3Package η_fill P)
    (Caps : SwarmV5TubedCapsPackage S3) :
    SwarmP1AStage3ExtraCore η_fill P
      (swarmV5_assemble_v5_canon S3 Caps).1
      (swarmV5_assemble_v5_canon S3 Caps).2.2 := by
  refine ⟨fun k p hp => ?_, S3.pkg.CC.pairwise_disjoint⟩
  change (Caps.capA k).disc.framing p = (S3.pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianA.framing p)
  rw [Caps.capA_outer_eq k p hp, S3.pkg.lift_eq_canonical k]
  rfl

/-- **UNCONDITIONAL EXPORT FROM CLOSED FRONTIER #2 (`0` HYPOTHESES)**:
Inhabits `P1AWhitneyCompletionWithExtraHyp SwarmP1AStage3ExtraCore` directly from
`swarmV5FinalF2Close_exists_base_m1_m2_and_repaired` + `swarmV5FinalM3_exists_of_repairedFill`. -/
theorem swarmP1AExtra_exists_v5_and_extraCore :
    P1AWhitneyCompletionWithExtraHyp (fun η_fill _ _ _ _ _ _ _ _ P Qv hLift =>
      SwarmP1AStage3ExtraCore η_fill P Qv hLift) := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre', m2, ⟨rep⟩⟩ := swarmV5FinalF2Close_exists_base_m1_m2_and_repaired η_fill P A
  obtain ⟨caps⟩ := swarmV5FinalM3_exists_of_repairedFill fb pre' m2 rep
  let res := swarmV5_assemble_v5_canon m2.S3' caps
  refine ⟨res.1, ?_, ?_, res.2.2, swarmP1AExtra_assemble_has_extraCore m2.S3' caps⟩
  · intro i; have hS := res.2.1; cases hS; exact fb.B.hcoreF i
  · intro i; have hS := res.2.1; cases hS
    change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq]

/-- **Reduction to Untouched Frozen `hP1A_v3`** with `SwarmP1AStage3ExtraCore` already unconditionally
discharged from closed Frontier #2! -/
theorem swarmP1AExtra_hP1A_v3_of_torusExtraCore
    (hT : P1AStage4TorusAttachmentsWithExtraHyp (fun η_fill _ _ _ _ _ _ _ _ P Qv hLift =>
      SwarmP1AStage3ExtraCore η_fill P Qv hLift)) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_extra swarmP1AExtra_exists_v5_and_extraCore hT

end UncondExtraCoreExport

#print axioms swarmP1AExtra_hP1A_v3_of_extra
#print axioms swarmP1AExtra_exists_v5_and_extraCore
#print axioms swarmP1AExtra_hP1A_v3_of_torusExtraCore

end Poincare4DModern.Core
