import Poincare4DModern.Core.BKKPR15_16Stage4V3MeridianGeometry4D
import Poincare4DModern.Core.BKKPR15_16Stage4V3TorusHandoff4D

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Assemble the fresh-final-dual certificate from the actual family of
regular smooth framed meridian closures. The sphere embedder need only
produce the literal closed-up meridian patch, its off-patch body
clearance and the exterior/smallness clauses of the closure geometry.
The patch embedding, pole, unique hit, singleton intersection, transverse
sign, and higher-stage clearances are forced by the proved local geometry.

This is a construction on the grope actually chosen by Stage 4; no
existence of a smooth closing surface in an arbitrary grope is asserted. -/
def P1AStage4FreshDualData.ofExactMeridians
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (G : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (D : OG.κ → CInfFramedSphere M OG.obstacleWExt)
    (hReg : ∀ k (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((D k).framing (x,v)) ∘ sphereLocalFramedMap4D (D k) x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))))
    (c : OG.κ → Euc2) (ρ : OG.κ → ℝ)
    (hρ : ∀ k, 0 < ρ k)
    (hroom : ∀ k, ‖c k‖+ρ k < 1)
    (hclear : ∀ k (j : Fin (G k).stage1.toThickened.genus),
      punctureRadius (G k).stage1.toThickened.genus + ρ k <
        ‖c k-punctureCenter (G k).stage1.toThickened.genus j‖)
    (hMer : ∀ k (u v : ClosedD2),
      (D k).framing (v3MeridianPatch (ρ k) u,v) =
        (G k).stage1.baseMap (euc2ProdToEuc4 (c k+ρ k • v.1,u.1)))
    (hClose : ∀ k,
      Disjoint ((D k).framing '' {p : SphereS2 × ClosedD2 |
        p.1 ∉ range (v3MeridianPatch (ρ k))}) (G k).toEmbeddedCappedGrope4D.bodyCarrier)
    (hForeign : ∀ k l, k ≠ l → Disjoint (range (D k).framing)
      (G l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hCap : ∀ k l, Disjoint (range (D k).framing) (G l).toEmbeddedCappedGrope4D.capsCarrier)
    (hCollar : ∀ k, Disjoint (range (D k).framing) (range (OG.outerCollar k).collarMap))
    (hSmall : ∀ k, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      ((G k).toEmbeddedCappedGrope4D.carrier ∪ range (D k).framing))
    (hForeignCollar : ∀ k l, k ≠ l → Disjoint (range (D k).framing)
      (range (OG.outerCollar l).collarMap)) : P1AStage4FreshDualData OG G := by
  let h k := v3_exact_meridian_unique_and_higher
    (G k) (D k) (c k) (hρ k) (hroom k) (hclear k) (hMer k) (hClose k)
  let htr k := v3_exact_meridian_transverse (G k).stage1 (D k) (c k)
    (hρ k) (hroom k) (hclear k) (hMer k)
  have hPole₂ : v3MeridianPole.1 2 = 1 := by
    simp [v3MeridianPole,sphereS2HemispherePlus,stereoDenom]
  have hCoord : sphereLocalCoord4D v3MeridianPole = 0 := by
    have h0 : v3MeridianPole.1 0 = 0 := by
      simp [v3MeridianPole,sphereS2HemispherePlus,stereoDenom]
    have h1 : v3MeridianPole.1 1 = 0 := by
      simp [v3MeridianPole,sphereS2HemispherePlus,stereoDenom]
    unfold sphereLocalCoord4D
    rw [hPole₂,if_pos (by norm_num : (0:ℝ) ≤ 1),h0,h1]
    ext j
    fin_cases j <;> simp
  have hLocal (k : OG.κ) :
      sphereLocalCoreMap4D (D k) v3MeridianPole (sphereLocalCoord4D v3MeridianPole) =
        (D k).core v3MeridianPole := by
    unfold sphereLocalCoreMap4D
    rw [hCoord]
    unfold sphereLocalParam4D
    rw [hPole₂,if_pos (by norm_num : (0:ℝ) ≤ 1)]
    exact (D k).extMap_eq v3MeridianPole ⟨0,mem_closedBall_self zero_le_one⟩
  exact {
    dual := D
    dual_regular := hReg
    hitBase := c
    hitSphere := fun _ => v3MeridianPole
    patchRadius := ρ
    patchRadius_pos := hρ
    hit_room := hroom
    hit_avoids_punctures := hclear
    patch := fun k => v3MeridianPatch (ρ k)
    patch_embedding := fun k => v3MeridianPatch_embedding (hρ k)
    patch_center := fun k => v3MeridianPatch_center (ρ k)
    product_patch := hMer
    hit_eq := fun k => (h k).1
    hit_unique := fun k => (h k).2.1
    hit_preimage_unique := fun k => (h k).2.2.1
    hit_transverse := htr
    hit_sign := fun k => v3_abs_sign_of_transverse P.orient
      ((h k).1.trans (hLocal k).symm) (htr k)
    dual_outside_patch_clear := hClose
    dual_higherA_clear := fun k => (h k).2.2.2.1
    dual_higherB_clear := fun k => (h k).2.2.2.2
    dual_foreign_body_clear := hForeign
    dual_caps_clear := hCap
    dual_protected_collar_clear := hCollar
    carrier_small := hSmall
    foreign_collar_clear := hForeignCollar }

#print axioms P1AStage4FreshDualData.ofExactMeridians

end Poincare4DModern.Core
