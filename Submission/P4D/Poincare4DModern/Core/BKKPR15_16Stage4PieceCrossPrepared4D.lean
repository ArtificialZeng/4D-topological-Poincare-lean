import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PieceCrossBaseFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SequentialPendingCancellation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Stage 4 on actual pairwise-separated retained base charts. The free
thinning threshold is selected only after the protected half bands and
retained cores have been separated. All possible δ choices admit this
geometric preparation by the preceding compact-separation theorem.
Torus construction may choose δ and any compatible separated family;
it is never required to glue to an arbitrary prescribed base chart.
The V3 acceptance type and fine Whitney/Casson types are unchanged. -/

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

/-- The concrete available geometric base-family choices: every admissible
width of each chart lies in its own separated compact neighborhood.
No tube tori, upper stages or spheres are assumed here. -/
structure P1ASeparatedBaseFamilies_piece
    (Q : P1APreparedStage3Output_piece η_fill P)
    (C : ∀ k : Q.S.κ, P1APunctureChoice_piece Q k)
    (δ : ∀ k : Q.S.κ, (C k).Sizes) where
  a : Q.S.κ → ℝ
  a_room : ∀ k, Q.bandStart k<a k ∧ a k<1/2
  base : ∀ k : Q.S.κ, P1ABaseFamily_piece (C k) (δ k) (a k)
  N : Q.S.κ → Set M
  N_compact : ∀ k, IsCompact (N k)
  N_separated : Pairwise (Disjoint on N)
  N_lf : LocallyFinite N
  N_clear : ∀ k, Disjoint (N k) (stage3WhitneyObstacle P Q.S.F')
  N_small : ∀ k, HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (N k)
  base_sub : ∀ k (ρ : (base k).Thinning),
    (base k).F ρ '' (handleToEuc4 '' {p : StandardHandle |
      ∀ j : Fin (C k).g, (δ k).1 j≤‖(p.1:Euc2)-(C k).u j‖}) ⊆ interior (N k)

/-- Availability of the separated base family at every admissible choice
of actual positive puncture radii. Subsequent tubing is free to pick the
radii, threshold and family jointly. -/
theorem P1APreparedStage3Output_piece.nonempty_separatedBaseFamilies
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (δ : ∀ k : Q.S.κ, (Q.choosePunctures hCross hAway k).Sizes) :
    Nonempty (P1ASeparatedBaseFamilies_piece Q (Q.choosePunctures hCross hAway) δ) := by
  obtain ⟨a,B,N,ha,hNcompact,hNsep,hNlf,hNclear,hNsmall,hsub⟩ :=
    Q.exists_disjoint_base_families_v3 hCross hAway δ
  exact ⟨⟨a,ha,B,N,hNcompact,hNsep,hNlf,hNclear,hNsmall,hsub⟩⟩

/-- Selected actual tori, upper-stage attachments and fresh dual of the
final grope. All root-chart and exact collar-compatibility data and all
ambient neighborhoods are derived, not residual. -/
def P1AStage4TorusAttachments_crossPrepared : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral),
    let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
    ∃ (δ : ∀ k : Q.S.κ, (C k).Sizes)
      (B : P1ASeparatedBaseFamilies_piece Q C δ)
      (ρ : ∀ k : Q.S.κ, (B.base k).Thinning)
      (t : ∀ k : Q.S.κ, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k))),
      let T (k : Q.S.κ) := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)
      ∃ (A : ∀ k : Q.S.κ, Stage2BasisAttachments (T k).stage),
        Nonempty (Prop16_2GropePieceControl Q.toOG T A) ∧
        Nonempty (P1AStage4FreshDualData Q.toOG
          (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints))

/-- The exact chosen data imply the complete V3 conclusion at the
literal prepared output Q.toOG. -/
theorem stage4_v3_of_crossPrepared_torus
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (htorus : P1AStage4TorusAttachments_crossPrepared) :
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
  obtain ⟨δ,B,ρ,t,A,⟨hPieces⟩,⟨D⟩⟩ := htorus η_fill Q hCross hAway
  let T (k : Q.S.κ) := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)
  let G (k : Q.S.κ) := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  have hex (k : Q.S.κ) := P1ATorusChartPieces_piece.exists_final_inwardMatch
    (B.base k) (ρ k) (B.a_room k).2 (t k) (A k)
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

#print axioms P1APreparedStage3Output_piece.nonempty_separatedBaseFamilies
#print axioms stage4_v3_of_crossPrepared_torus

/-- Exact adopted V3 interface. The input's finer existential radius now
pays for the previously missing piece-scale margins and collar clearance. -/
theorem p1a_reduction_v3_crossPrepared
    (hCasson : P1ACassonSequentialPendingHyp)
    (hWhitney : P1AWhitneyCompletionHyp_piece)
    (hTorus : P1AStage4TorusAttachments_crossPrepared) : hP1A_v3 := by
  intro η_fill
  refine ⟨p1aPieceInputRadius η_fill,?_⟩
  intro M _ _ _ _ r K ι P
  obtain ⟨A⟩ := p1a_casson_geometric_fine_of_sequential_pending hCasson (stage4PieceRadius_A3 η_fill) P
  obtain ⟨Q,_,_,hCross,hAway⟩ := hWhitney η_fill P A
  exact ⟨Q.toOG,stage4_v3_of_crossPrepared_torus Q hCross hAway hTorus⟩

#print axioms p1a_reduction_v3_crossPrepared
end Poincare4DModern.Core
