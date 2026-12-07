import Poincare4DModern.Core.OAIPreparedGeometricTowerAssemblyV3_4D
import Poincare4DModern.Core.OAIV3BalancedCapSeparation4D

/-! Separate the two genuine remaining problems: the first-layer
balanced core cap separation, and the downstream model/second-layer
assembly supplied with actual separated frames. In addition to generic
triple-free preparation, the reduction constructs those separated
frames by the compiled geometric normal thinning. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Downstream assembly on the actual first-layer balanced separated
caps (not a height-raising or cap-separation obligation). -/
def P1BSeparatedGeometricTowerAssemblyV3 : Prop :=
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
            ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map))
          (D : ∀ k : OG.κ, ClosedD2 → C(ClosedD2,M))
          (_hD_bdy : ∀ k (v : ClosedD2) (z : BoundaryS1), D k v (boundaryS1ToD2 z) =
            (G_W k).stage1.baseMap
              (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1,z.1)))
          (_hD_sub : ∀ k v, range (D k v) ⊆ interior (N₀ k))
          (_hD_obs : ∀ k v, Disjoint (range (D k v)) OG.obstacleWExt)
          (_hD_proper : ∀ k v, Disjoint ((D k v) '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
            (G_W k).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hD_foreign : ∀ k v l, k ≠ l → Disjoint (range (D k v))
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hD_caps : ∀ k v l, Disjoint (range (D k v)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
          (_hD_col : ∀ k v, Disjoint (range (D k v)) (range (OG.outerCollar k).collarMap))
          (E : V3BalancedCoreCaps Q)
          (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
            Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
          (_hFrameLF : LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) =>
            range (E.cap j.1 j.2).disc.framing)),
          ∃ A : OG.κ → Set M,
            Pairwise (fun i j => Disjoint (A i) (A j)) ∧
            (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
            (∀ k, HasControlDiameter r ε_int (A k)) ∧
            ∃ C : OG.κ → OAIInwardTowerChart M,
              (∀ k, (C k).V ⊆ A k) ∧
              (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
                ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k)))

/-- Both new residuals are strictly narrower tasks than the previous
joint geometric producer. The triple-free preparation and full
thickening are actual proved steps of the implication. -/
theorem P1BPreparedGeometricTowerAssemblyV3_of_separated
    (hSep : P1BHeight2CoreCapSeparationV3)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3) :
    P1BPreparedGeometricTowerAssemblyV3 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol Cgen
    Ncopy hNsub hNforeign hFactory
  let Ctf k := Classical.choice (Cgen k).exists_preparedTripleFreeCaps
  obtain ⟨B⟩ := hSep OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int
    hN₀_outer hN₀_other hBody_pw hCapBody_cross Q hlf Cgen Ctf
    Ncopy hNsub hNforeign hFactory
  obtain ⟨E,hPair,hFrameLF,_⟩ := B.exists_separatedFrames hlf
  exact hAssembly ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
    hBody_pw hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol E hPair hFrameLF

theorem hP1B_v3_of_separatedGeometricTowerAssembly
    (hSep : P1BHeight2CoreCapSeparationV3)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3) : hP1B_v3 :=
  hP1B_v3_of_preparedGeometricTowerAssembly
    (P1BPreparedGeometricTowerAssemblyV3_of_separated hSep hAssembly)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.P1BPreparedGeometricTowerAssemblyV3_of_separated
#print axioms Poincare4DModern.Core.hP1B_v3_of_separatedGeometricTowerAssembly
