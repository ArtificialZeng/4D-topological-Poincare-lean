import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelLift4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Authorized canonical-lift internal Pillar A interface

The Whitney producer selects a canonical lift. The receiver is only required
on those selected packets. The original v4 interface and frozen hP1A_v3 are
unchanged. The following assembly proof is the original v4 proof specialized
to the canonical receiver.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Whitney completion with the producer-selected canonical model witness. -/
def P1AWhitneyCompletionHyp_v4_canon : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ Qv : P1APreparedStage3Output_v4 η_fill P,
      (∀ i, (Qv.Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Qv.Q.S.G' i).core = (A.G i).core) ∧
      Nonempty (SwarmCliffordModelLiftEq Qv)

/-- Stage 4 receiver restricted to the canonical model witness. -/
def P1AStage4TorusAttachments_v4_canon : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (_hLift : SwarmCliffordModelLiftEq Qv),
    let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
    ∃ (δ : ∀ k : Qv.Q.S.κ, (C k).Sizes)
      (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ)
      (ρ : ∀ k : Qv.Q.S.κ, (B.base k).Thinning)
      (t : ∀ k : Qv.Q.S.κ, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k))),
      let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)
      ∃ (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (T k).stage),
        Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A) ∧
        Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
          (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints))

/-- Reuse the unchanged Stage 4 handoff assembly on the selected packet. -/
theorem stage4_v3_of_v4_torus_canon
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq Qv)
    (htorus : P1AStage4TorusAttachments_v4_canon) :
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
  obtain ⟨δ, B, ρ, t, A, ⟨hPieces⟩, ⟨D⟩⟩ := htorus η_fill Qv hLift
  let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)
  let G (k : Qv.Q.S.κ) := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  have hex (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece.exists_final_inwardMatch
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

/-- Canonical split reduction to the exact frozen Pillar A proposition. -/
theorem p1a_reduction_v3_of_v4_canon
    (hWhitney : P1AWhitneyCompletionHyp_v4_canon)
    (hTorus : P1AStage4TorusAttachments_v4_canon) : hP1A_v3 := by
  intro η_fill
  refine ⟨p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill), ?_⟩
  intro M _ _ _ _ r K ι P
  obtain ⟨A⟩ := p1a_casson_geometric_fine_of_sequential_pending
    swarm_p1a_casson_sequential_pending (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) P
  obtain ⟨Qv, _, _, ⟨hLift⟩⟩ := hWhitney (stage4TwoRoundEta_v4 η_fill) P A
  exact ⟨Qv.Q.toOG_twoRound, stage4_v3_of_v4_torus_canon Qv hLift hTorus⟩

#print axioms P1AWhitneyCompletionHyp_v4_canon
#print axioms P1AStage4TorusAttachments_v4_canon
#print axioms stage4_v3_of_v4_torus_canon
#print axioms p1a_reduction_v3_of_v4_canon

end Poincare4DModern.Core
