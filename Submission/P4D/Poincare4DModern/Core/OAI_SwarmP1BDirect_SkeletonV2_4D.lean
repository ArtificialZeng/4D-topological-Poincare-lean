import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Skeleton4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Attack_Findings4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Repaired 3-Step Direct Pillar 1B Skeleton (`OAI_SwarmP1BDirect_SkeletonV2_4D`)

Incorporates all three machine-checked AGY #51 findings (`OAI_SwarmP1BDirect_Attack_Findings4D`):
1. **Repair Option I (Height `4 → 5`, 6-level body, 7-level tower)**: upgrades Stage 1 to
   `SmoothModelGrope4D (OG.b_W k) 5` (`p1bSixLevelBodyPattern` / `p1bSevenLevelPattern`), so
   deleting `G_1` in BKKPR Prop. 18.1 leaves 4 surface stages (`F^1_+` height `3 → 2` verbatim)
   while `p1bDirect_fourLevel_of_extended` reduces 7-level towers to frozen 4-level charts.
2. **Repair Option II + Attack 2 (Step 2→3 seam & positive-genus guard)**: exports all four
   `D.Q.dual` clearance fields on `P1BDirectOneStoreyCappedTowerV2` (giving Step 3 both
   `≤ 64`-hop intrinsic BKKPR Prop. 18.1 and `≤ 21`-hop direct `G_2`-splitting inside the
   `≤ 99`-hop `p1bEps1` budget) and `AllUncappedNonempty` on `P1BDirectRerootedSixLevel`.
3. **Step 4 Eliminated**: proves `p1bDirectV2_step4_proved` from
   `attack1_graft_chart_any_nonempty_pattern`, reducing `P1BPreparedGeometricTowerAssemblyV3`
   and `hP1B_v3` to **only 3 open propositions** (`P1BDirectV2Step1..3`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — 6-Level Body / 7-Level Tower Patterns & Positive-Genus Predicate -/

section PatternsAndGenus

/-- 6-level body pattern (5 `.uncapped` surface stages + 1 `.partiallyCapped` disc stage). -/
abbrev p1bSixLevelBodyPattern : List StageType :=
  [.uncapped, .uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped]

/-- 7-level tower pattern (`p1bSixLevelBodyPattern ++ [.partiallyCapped]`). -/
abbrev p1bSevenLevelPattern : List StageType :=
  [.uncapped, .uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped, .partiallyCapped]

/-- Positive-genus guard: every `.uncapped` stage has `Nonempty r.surface.sites.sites`
(ruling out `attack2_exists_genusZero_admissible_tower` while allowing empty `.partiallyCapped`). -/
def AllUncappedNonempty : Tower → Prop
  | .terminal _ => True
  | @Tower.attach .uncapped r h =>
      Nonempty r.surface.sites.sites ∧ ∀ i : r.Outlet, AllUncappedNonempty (h i)
  | @Tower.attach .partiallyCapped _ h => ∀ i, AllUncappedNonempty (h i)

lemma AllUncappedNonempty.outlet_nonempty {r : TowerStage .uncapped} {h : r.Outlet → Tower}
    (hT : AllUncappedNonempty (Tower.attach r h)) : Nonempty r.Outlet := by
  obtain ⟨p, hp⟩ := hT.1
  exact ⟨⟨(⟨p, hp⟩, .first), Or.inl rfl⟩⟩

end PatternsAndGenus

/-! ## Section 2 — Repaired V2 Data Structures (`H5`, `T6`, `C1`, `S7`, Local Prep) -/

section V2DataTypes

section PerProblem
variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- **V2 Step 1 Output**: Pairwise-disjoint height-5 capped gropes `G5 k` in `δ_out`-controlled
rooms `U k ⊆ OG.obstacleWExtᶜ` (raising `2 → 7 → 5`), preserving Stage 1 and `D.Q.dual`,
with mutually disjoint, generic, triple-free, balanced Stage-5 caps. -/
structure P1BDirectHeight5GropeFamily (D : P1BDirectPreparedData ε P OG) where
  G5 : ∀ k : OG.κ, SmoothModelGrope4D (OG.b_W k) 5
  stage1_eq : ∀ k, (G5 k).stage = (D.G_W k).stage1
  U : OG.κ → Set M
  U_open : ∀ k, IsOpen (U k)
  U_pw : Pairwise (fun k l => Disjoint (U k) (U l))
  U_sub_ext : ∀ k, U k ⊆ OG.obstacleWExtᶜ
  U_small : ∀ k, HasControlDiameter r (p1bDeltaOut ε) (U k)
  U_lf : LocallyFinite (fun k => U k ∪ range (OG.outerCollar k).collarMap)
  carrier_sdiff_sub : ∀ k, SmoothModelGrope4D.carrier (h := 5) (G5 k) \ range (OG.b_W k).map ⊆ U k
  dual_outside_patch_clear : ∀ k,
    Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
      (SmoothModelGrope4D.carrier (h := 5) (G5 k))
  dual_higher_clear : ∀ k j,
    Disjoint (range (D.Q.dual k).framing)
      (SmoothModelGrope4D.carrier (h := 4) ((G5 k).childA j) ∪
       SmoothModelGrope4D.carrier (h := 4) ((G5 k).childB j))
  dual_foreign_clear : ∀ k l, k ≠ l →
    Disjoint (range (D.Q.dual k).framing) (SmoothModelGrope4D.carrier (h := 5) (G5 l))
  cap_pw : Pairwise (fun a b : Σ k : OG.κ, GropeLeafCapIndex (G5 k) =>
    Disjoint (range (gropeLeafCap (G5 a.1) a.2).disc.framing)
      (range (gropeLeafCap (G5 b.1) b.2).disc.framing))
  cap_open_body : ∀ k (i : GropeLeafCapIndex (G5 k)) l,
    Disjoint ((gropeLeafCap (G5 k) i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (SmoothModelGrope4D.bodyCarrier (h := 5) (G5 l))
  cap_self_transverse : ∀ k (i : GropeLeafCapIndex (G5 k)),
    ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      IsManifoldTransverseAt 4
        (discCoreMap4D (gropeLeafCap (G5 k) i).disc)
        (discCoreMap4D (gropeLeafCap (G5 k) i).disc) u v
  cap_self_finite : ∀ k (i : GropeLeafCapIndex (G5 k)),
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (gropeLeafCap (G5 k) i).disc.core p.1 = (gropeLeafCap (G5 k) i).disc.core p.2}.Finite
  cap_no_triple : ∀ k (i : GropeLeafCapIndex (G5 k)),
    ∀ u v w : ClosedD2,
      (gropeLeafCap (G5 k) i).disc.core u = (gropeLeafCap (G5 k) i).disc.core v →
      (gropeLeafCap (G5 k) i).disc.core u = (gropeLeafCap (G5 k) i).disc.core w →
      u = v ∨ u = w ∨ v = w
  cap_balanced : ∀ k (i : GropeLeafCapIndex (G5 k)),
    discSelfInterSignSum P.orient (gropeLeafCap (G5 k) i).disc = 0

/-- Re-rooted 6-level OAI body chart (`p1bSixLevelBodyPattern`) with `AllUncappedNonempty`. -/
structure P1BDirectRerootedSixLevel (D : P1BDirectPreparedData ε P OG)
    (U : OG.κ → Set M) (k : OG.κ) where
  tower : Tower
  admissible : tower.Admissible
  levels : tower.HasLevels p1bSixLevelBodyPattern
  uncapped_nonempty : AllUncappedNonempty tower
  W : Set complexTwoSpace
  Φ : complexTwoSpace → M
  chart : (Φ '' W) ≃ₜ W
  openW : IsOpen W
  openV : IsOpen (Φ '' W)
  chart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1
  smooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W
  regular : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)
  injective : InjOn Φ W
  L : Set complexTwoSpace
  compactL : IsCompact L
  base_sub : tower.support ∪ L ⊆ W
  image_sub : Φ '' W ⊆ U k
  innerBoundary : FramedDiskBoundary M OG.obstacleW
  collar : OuterWhitneyCollar4D innerBoundary (OG.b_W k)
  collar_sub_stage1 : range collar.collarMap ⊆ (D.G_W k).stage1.toThickened.thickening
  R : ℝ
  R_pos : 0 < R
  t₀ : ℝ
  t₀_lt : t₀ < 1 / 2
  product_eq : ∀ p : outerCollarAnnulus, t₀ ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
    let z := tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1)
    z ∈ L ∧ Φ z = collar.collarMap p
  old_inner_far : (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
    collar.collarMap '' {p : outerCollarAnnulus |
      (3 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  base_clear : Disjoint (Φ '' tower.interiorSupport) (collar.collarMap '' outerCollarClosedHalf)
  D_o : tower.Terminal → ambientSelfMap
  U_mod : tower.Terminal → Set complexTwoSpace
  D_diffeo : ∀ t, DiffeoOn (D_o t) (zeroSlice closedUnitDisk)
  D_germ : ∀ t, SameBoundaryGerm (D_o t) (tower.terminalBoundary t).chart
  model_open : ∀ t, IsOpen (U_mod t)
  model_disk : ∀ t, D_o t '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod t
  model_avoid : ∀ t, Disjoint (U_mod t) (tower.support ∪ L)
  model_pair : Pairwise (fun t s => Disjoint (U_mod t) (U_mod s))

def P1BDirectRerootedSixLevel.baseCarrier {D : P1BDirectPreparedData ε P OG}
    {U : OG.κ → Set M} {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D U k) : Set M :=
  T6.Φ '' (T6.tower.support ∪ T6.L) ∪ range T6.collar.collarMap

lemma P1BDirectRerootedSixLevel.isCompact_baseCarrier {D : P1BDirectPreparedData ε P OG}
    {U : OG.κ → Set M} {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D U k) :
    IsCompact T6.baseCarrier := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  exact ((T6.tower.compact_support.union T6.compactL).image_of_continuousOn
    (T6.smooth.continuousOn.mono T6.base_sub)).union (isCompact_range T6.collar.isEmbedding.continuous)

/-- **V2 Step 2 Output**: 6-level body charts `T6 k` (exporting all four `D.Q.dual` clearance
fields) plus body-clear, obstacle-clear, balanced, `p1bEps1 ε`-controlled Level-7 tower caps. -/
structure P1BDirectOneStoreyCappedTowerV2 (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D) where
  T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k
  T6_dual_foreign_clear : ∀ k l, k ≠ l →
    Disjoint (range (D.Q.dual k).framing) (T6 l).baseCarrier
  T6_dual_collar_clear : ∀ k,
    Disjoint (range (D.Q.dual k).framing) (range (T6 k).collar.collarMap)
  T6_dual_outside_patch_clear : ∀ k,
    Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
      ((T6 k).Φ '' ((T6 k).tower.support ∪ (T6 k).L))
  T6_dual_higher_clear : ∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
    (T6 k).tower = Tower.attach r₁ h₁ →
    ∀ i : r₁.Outlet, Disjoint (range (D.Q.dual k).framing) ((T6 k).Φ '' (h₁ i).support)
  cap7 : ∀ k (t : (T6 k).tower.Terminal),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6 k).tower.terminalBoundary t) (T6 k).Φ ((T6 k).D_o t) ((T6 k).U_mod t)
  cap7_open_disj_base : ∀ k (t : (T6 k).tower.Terminal) l,
    Disjoint ((cap7 k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (T6 l).baseCarrier
  cap7_foreign_base : ∀ k (t : (T6 k).tower.Terminal) l, k ≠ l →
    Disjoint (range (cap7 k t).disc.disc.framing) (T6 l).baseCarrier
  cap7_disj_obs : ∀ k (t : (T6 k).tower.Terminal),
    Disjoint (range (cap7 k t).disc.disc.framing) OG.obstacleWExt
  cap7_small : ∀ k (t : (T6 k).tower.Terminal),
    HasControlDiameter r (p1bEps1 ε) (range (cap7 k t).disc.disc.framing)

/-- **V2 Step 3 Output**: Updated 6-level body charts `T6' k` plus globally pairwise-disjoint
balanced Level-7 outlet disks `F7 k t` inside locally finite `p1bEpsInt ε`-controlled rooms `Ω k`. -/
structure P1BDirectSeparatedSevenLevelPreData (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D) where
  T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k
  F7 : ∀ k (t : (T6' k).tower.Terminal),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6' k).tower.terminalBoundary t) (T6' k).Φ ((T6' k).D_o t) ((T6' k).U_mod t)
  Ω : OG.κ → Set M
  openΩ : ∀ k, IsOpen (Ω k)
  chart_sub_Ω : ∀ k, (T6' k).Φ '' ((T6' k).tower.support ∪ (T6' k).L) ⊆ Ω k
  core_sub_Ω : ∀ k (t : (T6' k).tower.Terminal), range (F7 k t).disc.disc.core ⊆ Ω k
  Ω_allowed : ∀ k, Ω k ∪ range (T6' k).collar.collarMap ⊆ D.N₀ k ∪ OG.obstacleWExtᶜ
  Ω_small : ∀ k, HasControlDiameter r (p1bEpsInt ε) (Ω k ∪ range (T6' k).collar.collarMap)
  Ω_lf : LocallyFinite (fun k => Ω k ∪ range (T6' k).collar.collarMap)
  V_t : ∀ k, (T6' k).tower.Terminal → Set M
  V_open : ∀ k t, IsOpen (V_t k t)
  V_avoid_base : ∀ k t, Disjoint (V_t k t) ((T6' k).Φ '' ((T6' k).tower.support ∪ (T6' k).L))
  V_pair : ∀ k, Pairwise (fun t s => Disjoint (V_t k t) (V_t k s))
  V_collar : ∀ k t, Disjoint (V_t k t) ((T6' k).collar.collarMap '' outerCollarClosedHalf)
  V_obs : ∀ k t, Disjoint (V_t k t) OG.obstacleWExt
  disk_interior : ∀ k t (u : Euc2), ‖u‖ < 1 →
    (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_t k t
  preCarrier_pw : Pairwise (fun k l =>
    Disjoint
      ((T6' k).baseCarrier ∪ ⋃ t : (T6' k).tower.Terminal, range (F7 k t).disc.disc.core)
      ((T6' l).baseCarrier ∪ ⋃ t : (T6' l).tower.Terminal, range (F7 l t).disc.disc.core))

def P1BDirectSeparatedSevenLevelPreData.preCarrier {D : P1BDirectPreparedData ε P OG}
    {H5 : P1BDirectHeight5GropeFamily D} (S : P1BDirectSeparatedSevenLevelPreData D H5)
    (k : OG.κ) : Set M :=
  (S.T6' k).baseCarrier ∪ ⋃ t : (S.T6' k).tower.Terminal, range (S.F7 k t).disc.disc.core

lemma P1BDirectSeparatedSevenLevelPreData.isCompact_preCarrier {D : P1BDirectPreparedData ε P OG}
    {H5 : P1BDirectHeight5GropeFamily D} (S : P1BDirectSeparatedSevenLevelPreData D H5)
    (k : OG.κ) : IsCompact (S.preCarrier k) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : Finite (S.T6' k).tower.Terminal := inferInstance
  exact (S.T6' k).isCompact_baseCarrier.union
    (isCompact_iUnion fun t => isCompact_range (S.F7 k t).disc.disc.core.continuous)

end PerProblem

/-- Local 6-level body + Level-7 separated disk packet fed to `p1bDirectV2_step4_proved`. -/
structure P1BDirectSixLevelLocalPrep
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    (b : FramedDiskBoundary M K) (oldInner Obs : Set M) where
  tower : Tower
  admissible : tower.Admissible
  levels : tower.HasLevels p1bSixLevelBodyPattern
  W₀ : Set complexTwoSpace
  Φ : complexTwoSpace → M
  openW : IsOpen W₀
  smooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W₀
  regular : ∀ z ∈ W₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)
  inj : InjOn Φ W₀
  L : Set complexTwoSpace
  compactL : IsCompact L
  base_sub : tower.support ∪ L ⊆ W₀
  innerBoundary : FramedDiskBoundary M K
  collar : OuterWhitneyCollar4D innerBoundary b
  R : ℝ
  R_pos : 0 < R
  t₀ : ℝ
  t₀_lt : t₀ < 1 / 2
  product_eq : ∀ p : outerCollarAnnulus, t₀ ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
    let z := tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1)
    z ∈ L ∧ Φ z = collar.collarMap p
  old_inner_far : oldInner ⊆ collar.collarMap '' {p : outerCollarAnnulus |
    (3 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  base_clear : Disjoint (Φ '' tower.interiorSupport) (collar.collarMap '' outerCollarClosedHalf)
  D_o : tower.Terminal → ambientSelfMap
  U_mod : tower.Terminal → Set complexTwoSpace
  V_t : tower.Terminal → Set M
  model_open : ∀ t, IsOpen (U_mod t)
  model_avoid : ∀ t, Disjoint (U_mod t) (tower.support ∪ L)
  model_pair : Pairwise (fun t s => Disjoint (U_mod t) (U_mod s))
  room_open : ∀ t, IsOpen (V_t t)
  room_avoid : ∀ t, Disjoint (V_t t) (Φ '' (tower.support ∪ L))
  room_pair : Pairwise (fun t s => Disjoint (V_t t) (V_t s))
  room_collar : ∀ t, Disjoint (V_t t) (collar.collarMap '' outerCollarClosedHalf)
  room_obstacle : ∀ t, Disjoint (V_t t) Obs
  F : ∀ t, SwarmLevel4OutletDisk orient Obs (tower.terminalBoundary t) Φ (D_o t) (U_mod t)
  disk_interior : ∀ t (u : Euc2), ‖u‖ < 1 → (F t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_t t

end V2DataTypes

/-! ## Section 3 — The 3 Exact Open Intermediate Propositions (`P1BDirectV2Step1..3`) -/

section OpenSteps

/-- **Open Proposition 1**: Controlled height raising `2 → 7` + 2-color contraction `7 → 5`. -/
def P1BDirectV2Step1 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG),
    Nonempty (P1BDirectHeight5GropeFamily D)

/-- **Open Proposition 2**: 6-level OAI body realization (with `D.Q.dual` clearance and
`AllUncappedNonempty`) + `p1bEps1 ε`-controlled Level-7 tower caps via `OG.one_connected_compl_eta`. -/
def P1BDirectV2Step2 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D),
    Nonempty (P1BDirectOneStoreyCappedTowerV2 D H5)

/-- **Open Proposition 3**: Controlled Level-7 tower-cap separation into positive-genus 6-level
bodies + separated Level-7 disks (intrinsic BKKPR Prop. 18.1 `≤ 64` hops OR `D.Q.dual` `≤ 21` hops). -/
def P1BDirectV2Step3 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D),
    P1BDirectOneStoreyCappedTowerV2 D H5 →
    Nonempty (P1BDirectSeparatedSevenLevelPreData D H5)

end OpenSteps

/-! ## Section 4 — Unconditional Proof of 7-Level Step 4 & Frozen Target Assembly -/

section UnconditionalAssembly

private lemma p1bDirectV2_near_clear
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {K : Set M} {b : FramedDiskBoundary M K} {oldInner Obs : Set M}
    (T6 : P1BDirectSixLevelLocalPrep orient b oldInner Obs)
    (Φ : complexTwoSpace → M) (he : EqOn Φ T6.Φ T6.L) :
    ∀ z ∈ attachingCircle, ∀ᶠ p in 𝓝 z,
      ‖p.1‖ < 1 → Φ (T6.tower.attachingBoundary.chart p) ∉
        T6.collar.collarMap '' outerCollarClosedHalf := by
  intro z hz
  have hz' := attachingCircle_iff.mp hz
  have hrad : max (1 / 2 : ℝ) (2 * T6.t₀) < ‖z.1‖ := by
    rw [hz'.1]; exact max_lt (by norm_num) (by linarith [T6.t₀_lt])
  have hn : ‖z.2‖ < T6.R := by rw [hz'.2, norm_zero]; exact T6.R_pos
  filter_upwards [(continuous_fst.norm.continuousAt.eventually (Ioi_mem_nhds hrad)),
    (continuous_snd.norm.continuousAt.eventually (Iio_mem_nhds hn))] with p hp hpn
  intro hlt hb
  let u : Euc2 := (1 / 2 : ℝ) • oaiEuc2Iso.symm p.1
  let v : Euc2 := T6.R⁻¹ • oaiEuc2Iso.symm p.2
  have hu : ‖u‖ = ‖p.1‖ / 2 := by simp [u, norm_smul]; ring
  have hv : ‖v‖ = ‖p.2‖ / T6.R := by
    rw [show v = T6.R⁻¹ • oaiEuc2Iso.symm p.2 from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr T6.R_pos), LinearIsometryEquiv.norm_map, div_eq_inv_mul]
  let q : outerCollarAnnulus := ⟨(⟨u, mem_closedBall_zero_iff.mpr (by rw [hu]; linarith)⟩,
    ⟨v, mem_closedBall_zero_iff.mpr (by rw [hv]; exact (div_le_one T6.R_pos).mpr hpn.le)⟩), by
      change (1 / 4 : ℝ) ≤ ‖u‖
      rw [hu]; linarith [lt_of_le_of_lt (le_max_left (1 / 2 : ℝ) (2 * T6.t₀)) hp]⟩
  have hlo : T6.t₀ ≤ ‖(q.1.1 : Euc2)‖ := by
    change T6.t₀ ≤ ‖u‖; rw [hu]
    linarith [lt_of_le_of_lt (le_max_right (1 / 2 : ℝ) (2 * T6.t₀)) hp]
  have hhi : ‖(q.1.1 : Euc2)‖ < 1 / 2 := by change ‖u‖ < 1 / 2; rw [hu]; linarith
  have h1 : (2 : ℝ) • oaiEuc2Iso q.1.1.1 = p.1 := by
    change (2 : ℝ) • oaiEuc2Iso ((1 / 2 : ℝ) • oaiEuc2Iso.symm p.1) = p.1
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]; norm_num
  have h2 : T6.R • oaiEuc2Iso q.1.2.1 = p.2 := by
    change T6.R • oaiEuc2Iso (T6.R⁻¹ • oaiEuc2Iso.symm p.2) = p.2
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ T6.R_pos.ne', one_smul]
  have h := T6.product_eq q hlo hhi.le
  dsimp only at h
  rw [h1, h2] at h
  rw [he h.1, h.2] at hb
  obtain ⟨r, hr, hrq⟩ := hb
  exact hhi.not_ge (T6.collar.isEmbedding.injective hrq ▸ hr)

/-- **Unconditional 7-Level Step 4 Theorem** via `attack1_graft_chart_any_nonempty_pattern`. -/
theorem p1bDirectV2_step4_proved
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K Obs : Set M} {orient : SmoothOrientation4D M} {b : FramedDiskBoundary M K} {oldInner : Set M}
    (T6 : P1BDirectSixLevelLocalPrep orient b oldInner Obs)
    {U_room : Set M} (hU : IsOpen U_room)
    (hChart : T6.Φ '' (T6.tower.support ∪ T6.L) ⊆ U_room)
    (hCore : ∀ t, range (T6.F t).disc.disc.core ⊆ U_room) :
    ∃ C7 : OAIInwardTowerChartWithLevels M p1bSevenLevelPattern,
      C7.V ⊆ U_room ∧
      Nonempty (OAIWhitneyFixedCollarWithLevels b (U_room ∪ range T6.collar.collarMap) oldInner C7) := by
  classical
  let W₀' := T6.W₀ ∩ T6.Φ ⁻¹' U_room
  have hWo' : IsOpen W₀' := T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hU
  have hBase' : T6.tower.support ∪ T6.L ⊆ W₀' := fun z hz =>
    ⟨T6.base_sub hz, hChart (mem_image_of_mem _ hz)⟩
  have hImage' : T6.Φ '' W₀' ⊆ U_room := by rintro _ ⟨_, hz, rfl⟩; exact hz.2
  choose C _ using fun t => swarm_level4_resolve_outlet (T6.F t) hU (T6.room_open t)
    (hCore t) (T6.disk_interior t) zero_lt_one zero_lt_one
  obtain ⟨T7, W, Φ, φ, ha, hl, hatt, _, hInt, hWo, hVo, hSub, hΩ, hφ, hΦ, hEq, _, hChild⟩ :=
    attack1_graft_chart_any_nonempty_pattern T6.tower T6.admissible T6.levels hWo' T6.Φ
      (T6.smooth.mono inter_subset_left) (fun z hz => T6.regular z hz.1) (T6.inj.mono inter_subset_left)
      T6.L T6.compactL hBase' U_room hImage' T6.D_o T6.U_mod T6.V_t T6.model_open T6.model_avoid
      T6.model_pair T6.room_open T6.room_avoid T6.room_pair (fun _ => 1) (fun _ => 1) C
  let B := T6.collar.collarMap '' outerCollarClosedHalf
  have hB : IsClosed B := (isCompact_outerCollarClosedHalf.image T6.collar.isEmbedding.continuous).isClosed
  have hClear : Disjoint (Φ '' T7.interiorSupport) B := by
    rw [hInt, image_union, image_iUnion, disjoint_union_left, disjoint_iUnion_left]
    refine ⟨?_, fun t => ?_⟩
    · rw [image_congr (hEq.mono (T6.tower.nostrict.trans subset_union_left))]
      exact T6.base_clear
    · rw [image_congr ((hChild t).mono (C t).stage.nostrict)]
      exact (T6.room_collar t).mono_left (C t).interior_room
  have hNear : ∀ z ∈ attachingCircle, ∀ᶠ p in 𝓝 z,
      ‖p.1‖ < 1 → Φ (T7.attachingBoundary.chart p) ∉ B := by
    rw [hatt]
    exact p1bDirectV2_near_clear T6 Φ (hEq.mono subset_union_right)
  obtain ⟨U_in, hUo, hUW, hUI, hIn, hDisj⟩ := swarm_inward_neighborhood_avoiding T7 ha hWo
    (subset_union_left.trans hSub) Φ hΦ.continuousOn B hB hClear hNear
  let C7 : OAIInwardTowerChartWithLevels M p1bSevenLevelPattern :=
    { V := Φ '' W, W := W, U := U_in, chart := φ, openV := hVo, openW := hWo, openU := hUo,
      U_sub := hUW, tower := T7, admissible := ha, levels := hl, inward := hIn,
      interior_sub := hUI,
      boundary_sub := fun p hp => hSub (Or.inl (T7.inlet_subset (mem_image_of_mem _ hp))) }
  have hLift (z : C7.W) : C7.lift z = Φ z.1 := (hφ z).symm
  refine ⟨C7, hΩ, ⟨{
    innerBoundary := T6.innerBoundary, collar := T6.collar, collar_sub := subset_union_right,
    clear := ?_, R := T6.R, R_pos := T6.R_pos, t₀ := T6.t₀, t₀_lt := T6.t₀_lt,
    product_eq := ?_, old_inner_far := T6.old_inner_far }⟩⟩
  · apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨z, hz, he⟩
    have hb : T6.collar.collarMap p ∈ B := ⟨p, show (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ from le_of_lt hp, rfl⟩
    exact disjoint_left.mp hDisj (mem_image_of_mem Φ hz) (by rw [← hLift z, he]; exact hb)
  · intro p hlo hhi
    obtain ⟨hL, he⟩ := T6.product_eq p hlo hhi
    change ∃ h : T7.attachingBoundary.chart _ ∈ W, _
    rw [hatt]
    refine ⟨hSub (Or.inr hL), ?_⟩
    rw [hLift, hEq (Or.inr hL)]
    exact he.symm

section PerFamilyV2
variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

def P1BDirectSeparatedSevenLevelPreData.toLocalPrep
    (S : P1BDirectSeparatedSevenLevelPreData D H5) (k : OG.κ) :
    P1BDirectSixLevelLocalPrep P.orient (OG.b_W k)
      ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleWExt where
  tower := (S.T6' k).tower; admissible := (S.T6' k).admissible; levels := (S.T6' k).levels
  W₀ := (S.T6' k).W; Φ := (S.T6' k).Φ; openW := (S.T6' k).openW
  smooth := (S.T6' k).smooth; regular := (S.T6' k).regular; inj := (S.T6' k).injective
  L := (S.T6' k).L; compactL := (S.T6' k).compactL; base_sub := (S.T6' k).base_sub
  innerBoundary := (S.T6' k).innerBoundary; collar := (S.T6' k).collar
  R := (S.T6' k).R; R_pos := (S.T6' k).R_pos; t₀ := (S.T6' k).t₀; t₀_lt := (S.T6' k).t₀_lt
  product_eq := (S.T6' k).product_eq; old_inner_far := (S.T6' k).old_inner_far
  base_clear := (S.T6' k).base_clear
  D_o := (S.T6' k).D_o; U_mod := (S.T6' k).U_mod; V_t := S.V_t k
  model_open := (S.T6' k).model_open; model_avoid := (S.T6' k).model_avoid
  model_pair := (S.T6' k).model_pair
  room_open := S.V_open k; room_avoid := S.V_avoid_base k; room_pair := S.V_pair k
  room_collar := S.V_collar k; room_obstacle := S.V_obs k
  F := S.F7 k; disk_interior := S.disk_interior k

/-- Global room separation + `p1bDirectV2_step4_proved` + `p1bDirect_fourLevel_of_extended`. -/
theorem p1bDirectV2_assembly_of_separatedSevenLevel
    (S : P1BDirectSeparatedSevenLevelPreData D H5) :
    ∃ A : OG.κ → Set M,
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ k, A k ⊆ D.N₀ k ∪ OG.obstacleWExtᶜ) ∧
      (∀ k, HasControlDiameter r (p1bEpsInt ε) (A k)) ∧
      ∃ C : OG.κ → OAIInwardTowerChart M,
        (∀ k, (C k).V ⊆ A k) ∧
        (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
          ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k))) := by
  have hSub (k : OG.κ) : S.preCarrier k ⊆ S.Ω k ∪ range (S.T6' k).collar.collarMap :=
    union_subset
      (union_subset ((S.chart_sub_Ω k).trans subset_union_left) subset_union_right)
      (iUnion_subset fun t => (S.core_sub_Ω k t).trans subset_union_left)
  obtain ⟨A_sep, hAo, hPA, _, hAp, _⟩ := swarm_level4_separate_rooms
    S.preCarrier (fun _ => univ) S.isCompact_preCarrier
    (S.Ω_lf.subset hSub) S.preCarrier_pw (fun _ => isOpen_univ) (fun _ => subset_univ _)
  let U_room (k : OG.κ) : Set M := S.Ω k ∩ A_sep k
  have hUo (k : OG.κ) : IsOpen (U_room k) := (S.openΩ k).inter (hAo k)
  have hChart (k : OG.κ) :
      (S.toLocalPrep k).Φ '' ((S.toLocalPrep k).tower.support ∪ (S.toLocalPrep k).L) ⊆ U_room k :=
    fun x hx => ⟨S.chart_sub_Ω k hx, hPA k (Or.inl (Or.inl hx))⟩
  have hCore (k : OG.κ) (t : (S.toLocalPrep k).tower.Terminal) :
      range ((S.toLocalPrep k).F t).disc.disc.core ⊆ U_room k :=
    fun x hx => ⟨S.core_sub_Ω k t hx, hPA k (Or.inr (mem_iUnion.mpr ⟨t, hx⟩))⟩
  choose C7 hC7_sub hF7 using fun k =>
    p1bDirectV2_step4_proved (S.toLocalPrep k) (hUo k) (hChart k) (hCore k)
  choose C hC_V hFixed using fun k =>
    p1bDirect_fourLevel_of_extended (ps := [.uncapped, .uncapped, .uncapped])
      (C7 k) (Classical.choice (hF7 k))
  let A_out (k : OG.κ) : Set M := U_room k ∪ range (S.T6' k).collar.collarMap
  have hA_sep (k : OG.κ) : A_out k ⊆ A_sep k :=
    union_subset inter_subset_right (fun x hx => hPA k (Or.inl (Or.inr hx)))
  have hA_Ω (k : OG.κ) : A_out k ⊆ S.Ω k ∪ range (S.T6' k).collar.collarMap :=
    union_subset_union inter_subset_left Subset.rfl
  refine ⟨A_out,
    fun i j hij => (hAp hij).mono ((hA_sep i).trans subset_closure) ((hA_sep j).trans subset_closure),
    fun k => (hA_Ω k).trans (S.Ω_allowed k),
    fun k => (S.Ω_small k).mono (hA_Ω k),
    C, fun k => (hC_V k ▸ hC7_sub k).trans subset_union_left, hFixed⟩

end PerFamilyV2

/-- **Top-Level Repaired 3-Step Skeleton Theorem** targeting frozen `P1BPreparedGeometricTowerAssemblyV3`. -/
theorem swarm_p1bDirectV2_prepared_of_steps123
    (h1 : P1BDirectV2Step1) (h2 : P1BDirectV2Step2) (h3 : P1BDirectV2Step3) :
    Poincare4DModern.Core.P1BPreparedGeometricTowerAssemblyV3 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D_merid hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol Cgen
    Ncopy hNsub hNforeign hFactory
  let D : P1BDirectPreparedData ε P OG :=
    { N₀, hN₀_disj, hN₀_small, G_W, hGW_sub, hGW_int, hN₀_outer, hN₀_other, hBody_pw,
      hCapBody_cross, hInner_GW, Q,
      H, hH_bdy := hHbdy, hH_sub := hHsub, hH_obs := hHobs, hH_body := hHbody,
      hH_highA := hHA, hH_highB := hHB, hH_foreign := hHforeign, hH_caps := hHcaps, hH_col := hHcol,
      W, inv, hW_open := hWo, hW_contains := hWcontains, hW_sub := hWsub, hW_inj := hWinj,
      hW_image := hWimage, hInv_smooth := hinvcd, hInv_left := hinvl, hInv_right := hinvr,
      hInv_collar := hinvcol,
      CA, CB, hCA_sub := hCA, hCB_sub := hCB, hCA_disj := hCAd, hCB_disj := hCBd,
      hCA_int := hCAi, hCB_int := hCBi, hCA_cross := hCAx, hCB_cross := hCBx,
      hNlf := hlf, hRelative := hrel,
      D_merid, hD_bdy := hDbdy, hD_sub := hDsub, hD_obs := hDobs, hD_proper := hDproper,
      hD_foreign := hDforeign, hD_caps := hDcaps, hD_col := hDcol,
      Cgen, Ncopy, hNcopy_sub := hNsub, hNcopy_foreign := hNforeign, hFactory }
  obtain ⟨H5⟩ := h1 ε P OG D
  obtain ⟨C1⟩ := h2 ε P OG D H5
  obtain ⟨S7⟩ := h3 ε P OG D H5 C1
  exact p1bDirectV2_assembly_of_separatedSevenLevel S7

/-- **Literal Frozen `hP1B_v3` Reduction** from `P1BDirectV2Step1..3`. -/
theorem swarm_p1bDirectV2_hP1B_v3_of_steps123
    (h1 : P1BDirectV2Step1) (h2 : P1BDirectV2Step2) (h3 : P1BDirectV2Step3) :
    Poincare4DModern.Core.hP1B_v3 :=
  hP1B_v3_of_preparedGeometricTowerAssembly (swarm_p1bDirectV2_prepared_of_steps123 h1 h2 h3)

end UnconditionalAssembly

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bDirectV2_step4_proved
#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_prepared_of_steps123
#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_hP1B_v3_of_steps123
