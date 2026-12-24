import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16InterfaceV2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! V3 cross-pillar contract: genuine transverse spheres of the selected
final height-two grope, with their full local product patches, and
parametrized common inward collars. No change to the V2 consumer scale or
other V2 fields. Ambient controlled fillings already belong to OG. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-- The added geometry at the selected V2 witnesses. The sphere is a fresh
geometric dual of the *actual grope*, not a proposed clean dual to an F'
sheet (which lies in the excluded obstacle). The root intersection patch
may be at any interior punctured-base point; no artificial central-radius
restriction is imposed. The parametrized collar allows the smooth
puncture-normalizing change of coordinates on the first disk. -/
structure P1BGeometricHandoffV3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)) where
  dual : OG.κ → CInfFramedSphere M OG.obstacleWExt
  dual_regular : ∀ k (x : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((dual k).framing (x, v)) ∘ sphereLocalFramedMap4D (dual k) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  dual_sub : ∀ k, range (dual k).framing ⊆ interior (N₀ k)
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
  /- Smooth extension of the old collar, including its closed inward end.
     This is Q.collarExt from the prepared Stage 3 construction. -/
  collarDomain : OG.κ → Set Euc4
  collarExt : OG.κ → Euc4 → M
  collarDomain_open : ∀ k, IsOpen (collarDomain k)
  collarDomain_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ collarDomain k
  collarExt_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    (collarExt k) (collarDomain k)
  collarExt_regular : ∀ k z, z ∈ collarDomain k →
    Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt k z) ∘ collarExt k) z)
  collarExt_eq : ∀ k p, collarExt k (handleToEuc4 p.1) = (OG.outerCollar k).collarMap p
  /- The reparametrization is inverse to the puncture normalization, not
     required to preserve all radii below the boundary. -/
  diskReparam : OG.κ → (Euc2 ≃ₜ Euc2)
  diskReparam_cd : ∀ k, ContDiff ℝ ∞ (diskReparam k : Euc2 → Euc2)
  diskReparam_inv_cd : ∀ k, ContDiff ℝ ∞ ((diskReparam k).symm : Euc2 → Euc2)
  diskReparam_closed : ∀ k, (diskReparam k) '' ClosedD2 = ClosedD2
  diskReparam_boundary : ∀ k z, z ∈ BoundaryS1 → diskReparam k z = z
  collar_inward_match : ∀ k (p : outerCollarAnnulus), ‖(p.1.1 : Euc2)‖ ≤ 1/2 →
    (OG.outerCollar k).collarMap p =
      (G_W k).stage1.baseMap
        (euc2ProdToEuc4 (diskReparam k ((2 : ℝ) • p.1.1.1),p.1.2.1))
  collar_inward_clear_punctures : ∀ k (p : outerCollarAnnulus), ‖(p.1.1 : Euc2)‖ ≤ 1/2 →
    ∀ j : Fin (G_W k).stage1.toThickened.genus,
      punctureRadius (G_W k).stage1.toThickened.genus <
        ‖diskReparam k ((2 : ℝ) • p.1.1.1) -
          punctureCenter (G_W k).stage1.toThickened.genus j‖

def hP1A_v3 : Prop :=
      ∀ (η_fill : ControlRadius),
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∃ (δ_geom : ControlRadius),
          ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
            [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
            (r : M → HalfLine) (K : Set M) (ι : Type)
            (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι),
            ∃ (OG : TwoScaleProp16_1Output P δ_out η_fill)
              (N₀ : OG.κ → Set M)
              (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)),
              (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
              (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
              (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
              Pairwise (fun k₁ k₂ =>
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
                (G_W k).stage1.toThickened.intSet) ∧
              Nonempty (P1BGeometricHandoffV3 OG N₀ G_W)

def hP1B_v3 : Prop :=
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
          (_prepared : P1BGeometricHandoffV3 OG N₀ G_W),
          Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)

/-- The V3 pair feeds exactly the original frozen DET statement. -/
theorem twoScaleGenuineSmoothCInfDETStatement_of_v3
    (hA : hP1A_v3) (hB : hP1B_v3) :
    TwoScaleGenuineSmoothCInfDETStatement := by
  intro ε
  let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
  let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
  let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
  let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
  let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
  obtain ⟨δ_geom, h16⟩ := hA η_fill
  refine ⟨δ_geom, fun r K ι P => ?_⟩
  obtain ⟨OG, N₀, G_W, hN₀_disj, hN₀_small, hGW_sub, hGW_int,
    hN₀_outer, hN₀_other, hBody_pw, hCapBody_cross, hInner_GW, ⟨Q⟩⟩ := h16 r K ι P
  exact hB ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int
    hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW Q

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.twoScaleGenuineSmoothCInfDETStatement_of_v3
