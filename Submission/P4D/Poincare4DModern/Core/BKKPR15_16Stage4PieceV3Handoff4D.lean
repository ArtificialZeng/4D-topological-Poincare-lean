import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PieceInward4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3TorusHandoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualLocalCancellation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Adopted V3 from the finer selected Whitney producer

The base is the actual punctured and thinned Whitney framing with the
proved collar-clearance threshold, at the finer piece radii. The frozen
V3 conclusion and the geometric fresh-dual interface are unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Selected
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- Selected actual tori, upper-stage attachments and fresh dual of the
final grope. All root-chart and exact collar-compatibility data and all
ambient neighborhoods are derived, not residual. -/
def P1AStage4TorusAttachments_piece : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral),
    let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
    ∃ (δ : ∀ k : Q.S.κ, (C k).Sizes),
      let B (k : Q.S.κ) := (C k).baseFamily (δ k)
      ∃ (ρ : ∀ k : Q.S.κ, (B k).Thinning)
        (t : ∀ k : Q.S.κ, P1ATorusChartPieces_piece (C k) (δ k) ((B k).F (ρ k))),
      let T (k : Q.S.κ) := P1ATorusChartPieces_piece.tubing (B k) (ρ k) (t k)
      ∃ (A : ∀ k : Q.S.κ, Stage2BasisAttachments (T k).stage),
        Nonempty (Prop16_2GropePieceControl Q.toOG T A) ∧
        Nonempty (P1AStage4FreshDualData Q.toOG
          (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints))

/-- The exact chosen data imply the complete V3 conclusion at the
literal prepared output Q.toOG. -/
theorem stage4_v3_of_piece_torus
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (htorus : P1AStage4TorusAttachments_piece) :
    ∃ (N₀ : Q.toOG.κ → Set M)
      (G_W : ∀ k : Q.toOG.κ, SmoothModelHeight2Grope4D (Q.toOG.b_W k)),
      (∀ k, Disjoint (N₀ k) Q.toOG.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (Q.toOG.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k l, Disjoint (N₀ k) ((Q.toOG.outerCollar l).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k l, k ≠ l → Disjoint (N₀ k) (Set.range (Q.toOG.outerCollar l).collarMap)) ∧
      Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, (Q.toOG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet) ∧
      Nonempty (P1BGeometricHandoffV3 Q.toOG N₀ G_W) := by
  classical
  obtain ⟨δ,ρ,t,A,⟨hPieces⟩,⟨D⟩⟩ := htorus η_fill Q hCross hAway
  let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
  let B (k : Q.S.κ) := (C k).baseFamily (δ k)
  let T (k : Q.S.κ) := P1ATorusChartPieces_piece.tubing (B k) (ρ k) (t k)
  let G (k : Q.S.κ) := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  have hex (k : Q.S.κ) := P1ATorusChartPieces_piece.exists_final_inwardMatch
    (B k) (ρ k) (Q.bandStart_lt_half k) (t k) (A k)
  choose e hecd heinv heclosed hebdry heMatch heClear using hex
  let H : P1BGeometricHandoffV3 Q.toOG (fun _ => Set.univ) G := {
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
    collarDomain := Q.collarDomain
    collarExt := Q.collarExt
    collarDomain_open := Q.collarDomain_open
    collarDomain_contains := Q.collarDomain_contains
    collarExt_smooth := Q.collarExt_smooth
    collarExt_regular := Q.collarExt_regular
    collarExt_eq := Q.collarExt_eq
    diskReparam := e
    diskReparam_cd := hecd
    diskReparam_inv_cd := heinv
    diskReparam_closed := heclosed
    diskReparam_boundary := hebdry
    collar_inward_match := heMatch
    collar_inward_clear_punctures := heClear }
  exact assemble_twoScale_prop16_2_gropes_v3 Q.toOG T A hPieces H D.carrier_small D.foreign_collar_clear

end Selected

#print axioms stage4_v3_of_piece_torus

/-- The Whitney completion is the actual producer of the stronger selected
certificate, using the actual fine Casson families without changing their
cores. All additional collar and piece-scale geometry is producer-owned. -/
def P1AWhitneyCompletionHyp_piece : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ Q : P1APreparedStage3Output_piece η_fill P,
      (∀ i, (Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Q.S.G' i).core = (A.G i).core) ∧
      Q.CrossGeneric ∧ Q.BadCentral

/-- Exact adopted V3 interface. The input's finer existential radius now
pays for the previously missing piece-scale margins and collar clearance. -/
theorem p1a_reduction_v3_piece
    (hCasson : P1ACassonPreparedActualCancellationHyp)
    (hWhitney : P1AWhitneyCompletionHyp_piece)
    (hTorus : P1AStage4TorusAttachments_piece) : hP1A_v3 := by
  intro η_fill
  refine ⟨p1aPieceInputRadius η_fill,?_⟩
  intro M _ _ _ _ r K ι P
  obtain ⟨A⟩ := p1a_casson_geometric_fine_of_prepared_actual hCasson (stage4PieceRadius_A3 η_fill) P
  obtain ⟨Q,_,_,hCross,hAway⟩ := hWhitney η_fill P A
  exact ⟨Q.toOG,stage4_v3_of_piece_torus Q hCross hAway hTorus⟩

#print axioms p1a_reduction_v3_piece
end Poincare4DModern.Core
