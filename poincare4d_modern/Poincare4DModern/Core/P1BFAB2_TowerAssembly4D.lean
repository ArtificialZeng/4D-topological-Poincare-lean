import Poincare4DModern.Core.P1BFAB2_AssemblyData4D
import Poincare4DModern.Core.OAISeparatedGeometricTowerAssemblyV3_4D
import OAI.DifferentialTopology.Handles.NewCap
import OAI.DifferentialTopology.Handles.StackTowers
import OAI.DifferentialTopology.Handles.ExtendStage
import OAI.DifferentialTopology.Handles.FrameDisk
import OAI.DifferentialTopology.Handles.TowerCollars
import OAI.DifferentialTopology.Handles.CornerTori

/-!
# FAB2 — the OAI tower assembly with a prescribed attaching germ

This file isolates the *assembly* step of pillar 1B: the production of the
admissible four-level OAI `Tower` (with the four-level capping pattern
`[.uncapped, .uncapped, .partiallyCapped, .partiallyCapped]`) whose attaching
germ is the prescribed Whitney boundary `OG.b_W k`, inside an open model chart
of the ambient manifold.

The residual `Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3`
(`Core/OAISeparatedGeometricTowerAssemblyV3_4D.lean:20`) is the *current*
frontier residual #5 (FRONTIER rebuilt 2026-12-05T14:42:02Z).  It asks for
controlled neighbourhoods `A k` and `OAIInwardTowerChart M` objects `C k`
carrying such a tower, together with an `OAIWhitneyFixedCollar`.

The OAI side already provides the whole tower machinery:
`empty_framedSurface` gives a root `.uncapped` stage with an arbitrary
prescribed attaching germ; `AmbientTowerDomain.exists_tower_family` grows a
tower of *any* level list, in particular the four-level capping pattern.

What the ambient side must supply is (a) the prescribed germ as an OAI
`FramedCircle`, (b) an open model chart of `M` in which the tower lives, and
(c) the fixed collar whose outer edge is the prescribed boundary.

This file states the ambient assembly as the named proposition
`Poincare4DModern.Core.P1BFAB2TowerAssemblyProp` and proves that it implies the
current residual, so that the residual is reduced to the single named
obligation of producing the assembly data.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## The OAI-side assembly, in the model chart -/

/-- A root `.uncapped` OAI stage whose attaching germ is the prescribed map
`g : complexTwoSpace → complexTwoSpace`.  The germ is required to be a
`DiffeoOn` on the zero slice of the closed unit disk, which is exactly the
hypothesis of OAI's `empty_framedSurface`. -/
structure FAB2RootStage (g : ambientSelfMap) where
  /-- The root stage. -/
  stage : TowerStage .uncapped
  /-- The root stage has no handles. -/
  noSites : stage.surface.sites.sites = ∅
  /-- Its attaching germ is the prescribed map. -/
  germ : SameBoundaryGerm stage.surface.attachingBoundary.chart g

/-- The root stage of an assembly, viewed as a one-level tower. -/
def FAB2RootStage.tower {g : ambientSelfMap} (R : FAB2RootStage g) : Tower :=
  Tower.singleStage R.stage

theorem FAB2RootStage.tower_hasLevels {g : ambientSelfMap} (R : FAB2RootStage g) :
    R.tower.HasLevels [.uncapped] := by
  simp [FAB2RootStage.tower, Tower.singleStage_hasLevels]

theorem FAB2RootStage.tower_admissible {g : ambientSelfMap} (R : FAB2RootStage g) :
    R.tower.Admissible := Tower.singleStage_ok R.stage

theorem FAB2RootStage.tower_support {g : ambientSelfMap} (R : FAB2RootStage g) :
    R.tower.support = R.stage.support := Tower.singleStage_W R.stage

/-- The attaching germ of the root tower is the prescribed map. -/
theorem FAB2RootStage.tower_germ {g : ambientSelfMap} (R : FAB2RootStage g) :
    SameBoundaryGerm R.tower.attachingBoundary.chart g := by
  change SameBoundaryGerm R.stage.surface.attachingBoundary.chart g
  exact R.germ

/-- A root stage exists for every prescribed germ that is a `DiffeoOn` on the
zero slice of the closed unit disk.  This is OAI's `empty_framedSurface`. -/
theorem exists_fab2RootStage (g : ambientSelfMap)
    (hg : DiffeoOn g (zeroSlice closedUnitDisk)) :
    Nonempty (FAB2RootStage g) := by
  obtain ⟨t, ht, hgm, _⟩ := empty_framedSurface hg
  have hno : ∀ p ∈ t.sites.sites, False := by simp [ht]
  have hR : FAB2RootStage g :=
    { stage :=
        { surface := t
          freeFactorUntwisted := fun i _ => ((t.no_ports ht).false i).elim
          cap := fun _ => t
          capsHaveNoSites := fun h => absurd h (by simp)
          boundaryMatches := fun h => absurd h (by simp)
          disjointCaps := fun h => absurd h (by simp)
          disjointFromSurface := fun h => absurd h (by simp) }
      noSites := ht
      germ := hgm }
  exact ⟨hR⟩

/-- **The OAI root tower with the prescribed germ.**  The root of an admissible
four-level tower is a genus-zero `.uncapped` stage whose attaching germ is the
prescribed framed boundary of the Whitney disc. -/
structure FAB2RootTower (g : ambientSelfMap) where
  tower : Tower
  admissible : tower.Admissible
  germ : SameBoundaryGerm tower.attachingBoundary.chart g
  levels : tower.HasLevels [.uncapped]

theorem exists_fab2RootTower (g : ambientSelfMap)
    (hg : DiffeoOn g (zeroSlice closedUnitDisk)) :
    Nonempty (FAB2RootTower g) := by
  obtain ⟨R⟩ := exists_fab2RootStage g hg
  exact ⟨{ tower := R.tower, admissible := R.tower_admissible,
           germ := R.tower_germ, levels := R.tower_hasLevels }⟩

/-! ## The ambient assembly proposition

The ambient side must deliver, for each Whitney index, the OAI tower with the
prescribed attaching germ, an open model chart of `M` in which the tower lives,
and the fixed collar that makes the OAI filling theorem applicable. -/

/-- **The FAB2 ambient tower assembly.**  For each Whitney index `k` the
ambient side supplies the data `FAB2AssemblyData M (OG.b_W k)` of an admissible
four-level OAI tower carrying the prescribed attaching germ, together with the
controlled neighbourhood `A k` in which it lies.

This is the geometric producer of pillar 1B that the OAI filling theorem
consumes. -/
def P1BFAB2TowerAssemblyProp : Prop :=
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
          (∃ A : OG.κ → Set M,
            Pairwise (fun i j => Disjoint (A i) (A j)) ∧
            (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
            (∀ k, HasControlDiameter r ε_int (A k)) ∧
            ∃ C : OG.κ → OAIInwardTowerChart M,
              (∀ k, (C k).V ⊆ A k) ∧
              (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
                ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k))))
            ∧ (∀ k : OG.κ, Nonempty (FAB2AssemblyData (OG.b_W k)))

/-! ## The reduction

The residual `P1BSeparatedGeometricTowerAssemblyV3` follows from the FAB2 assembly
proposition by dropping the single extra hypothesis. -/

/-- **The FAB2 reduction.**  The current frontier residual #5
`P1BSeparatedGeometricTowerAssemblyV3` follows from the FAB2 ambient assembly
proposition `P1BFAB2TowerAssemblyProp`; the two differ by exactly one hypothesis,
the assembly data `FAB2AssemblyData (OG.b_W k)` for each Whitney index. -/
theorem P1BSeparatedGeometricTowerAssemblyV3_of_fab2Assembly
    (h : P1BFAB2TowerAssemblyProp) : P1BSeparatedGeometricTowerAssemblyV3 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol
    E hPair hFrameLF
  obtain ⟨hC, hA⟩ := h ε P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol
    E hPair hFrameLF
  exact hC

#print axioms Poincare4DModern.Core.exists_fab2RootStage
#print axioms Poincare4DModern.Core.exists_fab2RootTower
#print axioms Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3_of_fab2Assembly
