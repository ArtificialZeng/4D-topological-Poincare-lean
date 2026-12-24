import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIPreparedTowerRealization4D
import Submission.P4D.Poincare4DModern.Core.OAISpherePatchExterior4D
import Submission.P4D.Poincare4DModern.Core.OAIV3CollarChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The adopted V3 residual is the geometric assembly after the proved
parallel meridian exterior fillers, regular collar chart, controlled
root contractions, and relative exterior inessential neighborhoods.
The final OAI flat-disc theorem and collar controls are already discharged. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- The strict V3 remainder. Its actual input includes the parallel
meridian fillers and inverse coordinates of the prescribed collar,
not merely an abstract geometric transverse witness. -/
def P1BGeometricTowerAssemblyV3 : Prop :=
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
          (Q : P1BGeometricHandoffV3 OG N₀ G_W)
          (H : OG.κ → C(ClosedD2 × ClosedD2,M))
          (_hH_bdy : ∀ k (z : BoundaryS1) (v : ClosedD2),
            H k (boundaryS1ToD2 z,v) =
              (G_W k).stage1.baseMap
                (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1,z.1)))
          (_hH_sub : ∀ k, range (H k) ⊆ interior (N₀ k))
          (_hH_obs : ∀ k, Disjoint (range (H k)) OG.obstacleWExt)
          (_hH_body : ∀ k (v : ClosedD2),
            range (fun u : ClosedD2 => H k (u,v)) ∩ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆
              range (fun z : BoundaryS1 => H k (boundaryS1ToD2 z,v)))
          (_hH_highA : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2A j).toThickened.thickening)
          (_hH_highB : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2B j).toThickened.thickening)
          (_hH_foreign : ∀ k l, k ≠ l → Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hH_caps : ∀ k l, Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
          (_hH_col : ∀ k, Disjoint (range (H k)) (range (OG.outerCollar k).collarMap))
          (W : OG.κ → Set Euc4) (inv : OG.κ → M → Euc4)
          (_hW_open : ∀ k, IsOpen (W k))
          (_hW_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ W k)
          (_hW_sub : ∀ k, W k ⊆ Q.collarDomain k)
          (_hW_inj : ∀ k, InjOn (Q.collarExt k) (W k))
          (_hW_image : ∀ k, IsOpen (Q.collarExt k '' W k))
          (_hInv_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv k) (Q.collarExt k '' W k))
          (_hInv_left : ∀ k z, z ∈ W k → inv k (Q.collarExt k z) = z)
          (_hInv_right : ∀ k y, y ∈ Q.collarExt k '' W k → Q.collarExt k (inv k y) = y)
          (_hInv_collar : ∀ k (p : outerCollarAnnulus), inv k ((OG.outerCollar k).collarMap p) = handleToEuc4 p.1)
          (CA : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
            SmoothCap4D ((G_W k).stage1.toThickened.basisA j))
          (CB : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
            SmoothCap4D ((G_W k).stage1.toThickened.basisB j))
          (_hCA_sub : ∀ k j, range (CA k j).disc.framing ⊆ N₀ k)
          (_hCB_sub : ∀ k j, range (CB k j).disc.framing ⊆ N₀ k)
          (_hCA_disj : ∀ k j, Disjoint
            ((CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening)
          (_hCB_disj : ∀ k j, Disjoint
            ((CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening)
          (_hCA_int : ∀ k j, (CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
            ⊆ interior (N₀ k))
          (_hCB_int : ∀ k j, (CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
            ⊆ interior (N₀ k))
          (_hCA_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CA k j).disc.framing)
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hCB_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CB k j).disc.framing)
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hNlf : LocallyFinite N₀)
          (_hRelative : ∀ k, HasInessentialNeighborhood OG.obstacleWExtᶜ
            ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map)),
          ∃ A : OG.κ → Set M,
            Pairwise (fun i j => Disjoint (A i) (A j)) ∧
            (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
            (∀ k, HasControlDiameter r ε_int (A k)) ∧
            ∃ C : OG.κ → OAIInwardTowerChart M,
              (∀ k, (C k).V ⊆ A k) ∧
              (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
                ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k)))


/-- The prepared V3 producer suffices for the original disk family
conclusion; all auxiliary inputs are constructed, not postulated. -/
theorem hP1B_v3_of_geometricTowerAssembly
    (h : P1BGeometricTowerAssemblyV3) : hP1B_v3 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
  choose H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol using
    fun k => Q.exists_parallelMeridianExteriorFills k
  choose W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol using
    fun k => Q.exists_openCollarChart k
  obtain ⟨CA,CB,hCA,hCB,hCAd,hCBd,hCAi,hCBi,hCAx,hCBx⟩ :=
    exists_controlled_upperCaps_avoiding_otherBodies OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int
      hBody_pw hCapBody_cross
  have hlf := gropeNeighborhoods_locallyFinite OG N₀ hN₀_small G_W hGW_sub
  have hrel k := height2Grope_hasInessentialNeighborhood_exterior OG N₀ hN₀_disj hN₀_small G_W
    hGW_int hN₀_outer hN₀_other k
  obtain ⟨A,hApw,hAsub,hAsmall,C,hC,hfixed⟩ := h ε P OG N₀ hN₀_disj hN₀_small
    G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
  have hav k := oaiSupport_avoids OG N₀ hN₀_disj hN₀_outer (hAsub k)
  have hex k := ((Classical.choice (hfixed k)).toTowerModel (hC k)).exists_flat_framed (hav k).1
  choose W_int hW_sub hW_inner using hex
  exact flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs_v2 ε P OG W_int
    (fun i j hij => (hApw hij).mono (hW_sub i) (hW_sub j))
    (fun k => (hAsmall k).mono (hW_sub k))
    (fun k j => ((hav k).2 j).mono_right (hW_sub k))
    hW_inner

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.hP1B_v3_of_geometricTowerAssembly
