import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3Reduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3InwardCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SingleCancellation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! V3's fresh final dual is taken on the actual chosen model grope. The
closed inward collar and the controlled ambient neighborhoods are derived
from the literal puncture / normal-thinning / normalization construction. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

structure P1AStage4FreshDualData
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)) where
  dual : OG.κ → CInfFramedSphere M OG.obstacleWExt
  dual_regular : ∀ k (x : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((dual k).framing (x, v)) ∘ sphereLocalFramedMap4D (dual k) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  hitBase : OG.κ → Euc2
  hitSphere : OG.κ → SphereS2
  patchRadius : OG.κ → ℝ
  patchRadius_pos : ∀ k, 0 < patchRadius k
  hit_room : ∀ k, ‖hitBase k‖ + patchRadius k < 1
  hit_avoids_punctures : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
    punctureRadius (G_W k).stage1.toThickened.genus + patchRadius k <
      ‖hitBase k - punctureCenter (G_W k).stage1.toThickened.genus j‖
  patch : OG.κ → C(ClosedD2, SphereS2)
  patch_embedding : ∀ k, IsEmbedding (patch k)
  patch_center : ∀ k, patch k ⟨0,mem_closedBall_self zero_le_one⟩ = hitSphere k
  product_patch : ∀ k (u v : ClosedD2),
    (dual k).framing (patch k u,v) =
      (G_W k).stage1.baseMap (euc2ProdToEuc4 (hitBase k + patchRadius k • v.1,u.1))
  hit_eq : ∀ k, (G_W k).stage1.baseMap (euc2ProdToEuc4 (hitBase k,0)) = (dual k).core (hitSphere k)
  hit_unique : ∀ k, range (dual k).core ∩ (G_W k).stage1.toThickened.coreSurface =
    {(dual k).core (hitSphere k)}
  hit_preimage_unique : ∀ k u, (dual k).core u ∈ (G_W k).stage1.toThickened.coreSurface →
    u = hitSphere k
  hit_transverse : ∀ k, IsManifoldTransverseAt 4
    (fun z : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (z,0)))
    (sphereLocalCoreMap4D (dual k) (hitSphere k))
    (hitBase k) (sphereLocalCoord4D (hitSphere k))
  hit_sign : ∀ k, |manifoldTransverseSign4D P.orient
    (fun z : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (z,0)))
    (sphereLocalCoreMap4D (dual k) (hitSphere k))
    (hitBase k) (sphereLocalCoord4D (hitSphere k))| = 1
  dual_outside_patch_clear : ∀ k,
    Disjoint ((dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (patch k)})
      (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
  dual_higherA_clear : ∀ k j, Disjoint (range (dual k).framing)
    ((G_W k).stage2A j).toThickened.thickening
  dual_higherB_clear : ∀ k j, Disjoint (range (dual k).framing)
    ((G_W k).stage2B j).toThickened.thickening
  dual_foreign_body_clear : ∀ k l, k ≠ l → Disjoint (range (dual k).framing)
    (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  dual_caps_clear : ∀ k l, Disjoint (range (dual k).framing)
    (G_W l).toEmbeddedCappedGrope4D.capsCarrier
  dual_protected_collar_clear : ∀ k, Disjoint (range (dual k).framing)
    (range (OG.outerCollar k).collarMap)
  carrier_small : ∀ k, HasControlDiameter r
    (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
    ((G_W k).toEmbeddedCappedGrope4D.carrier ∪ Set.range (dual k).framing)
  foreign_collar_clear : ∀ k l, k ≠ l → Disjoint (range (dual k).framing)
    (range (OG.outerCollar l).collarMap)

section Selected
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}

/-- Selected actual tori, upper-stage attachments and fresh dual of the
final grope. All root-chart and exact collar-compatibility data and all
ambient neighborhoods are derived, not residual. -/
def P1AStage4TorusAttachments_v3 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (a : Q.S.κ → ℝ) (ha : ∀ k, Q.BandReady k (a k)),
    let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
    ∃ (δ : ∀ k : Q.S.κ, (C k).Sizes),
      let B (k : Q.S.κ) := (C k).baseFamily (δ k) (a k) (ha k)
      ∃ (ρ : ∀ k : Q.S.κ, (B k).Thinning)
        (t : ∀ k : Q.S.κ, P1ATorusChartPieces (C k) (δ k) ((B k).F (ρ k))),
      let T (k : Q.S.κ) := P1ATorusChartPieces.tubing (B k) (ρ k) (t k)
      ∃ (A : ∀ k : Q.S.κ, Stage2BasisAttachments (T k).stage),
        Nonempty (Prop16_2GropePieceControl Q.toOG T A) ∧
        Nonempty (P1AStage4FreshDualData Q.toOG
          (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints))

/-- The exact chosen data imply the complete V3 conclusion at the
literal prepared output Q.toOG. -/
theorem stage4_v3_of_selected_torus
    (Q : P1APreparedStage3Output η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (a : Q.S.κ → ℝ) (ha : ∀ k, Q.BandReady k (a k))
    (htorus : P1AStage4TorusAttachments_v3) :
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
  obtain ⟨δ,ρ,t,A,⟨hPieces⟩,⟨D⟩⟩ := htorus η_fill Q hCross hAway a ha
  let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
  let B (k : Q.S.κ) := (C k).baseFamily (δ k) (a k) (ha k)
  let T (k : Q.S.κ) := P1ATorusChartPieces.tubing (B k) (ρ k) (t k)
  let G (k : Q.S.κ) := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  have hex (k : Q.S.κ) := P1ATorusChartPieces.exists_final_inwardMatch
    (B k) (ρ k) (ha k).2.1 (t k) (A k)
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

#print axioms stage4_v3_of_selected_torus
end Poincare4DModern.Core
