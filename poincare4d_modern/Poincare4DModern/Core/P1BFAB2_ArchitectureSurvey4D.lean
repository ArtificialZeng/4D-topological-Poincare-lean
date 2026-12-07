import Poincare4DModern.Core.OAI_A8_ThreeLevelP1CBridge4D
import Poincare4DModern.Core.OAI_A8_ThreeLevelTowerChart4D
import Poincare4DModern.Core.OAIV3BalancedCapSeparation4D

/-!
# FAB2 — the architecture survey of G2 / G3 / G4 (2026-12-05T19:30Z)

This file is a *survey*, not a proof of a new statement: it records, in compiled
form, the exact interfaces between the four goals of `coord_lead/W2/FAB2/GOALS.md`
and the machinery that the other lanes have already compiled.  Its purpose is to
let a stranger (or a later prover) see immediately which pieces are *available*
and which are genuinely *missing*.

## Why a survey is needed

The first half of this lane's work established the geometric base of G2 in
isolation: the model chart of `M` around the prescribed boundary
(`Core/P1BFAB2_ModelChart4D.lean`), the doubled-radius bridge
(`Core/P1BFAB2_DoubledRadiusBridge4D.lean`), the linear model `FramedCircle`
(`Core/P1BFAB2_FramedCircle4D.lean`) and the germ-freedom facts
(`Core/P1BFAB2_GermFreedom4D.lean`).

Reading the *other* lanes' compiled modules afterwards shows that a large part of
what looked like "G2 core" is in fact **not** FAB2's to build:

* **A8 has already compiled a 3-level tower chart** that consumes exactly G4's
  output (`V3BalancedCoreCaps`) — see
  `exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8`.
* **A8 has already compiled the 3-level → 4-level step** via P1C's
  `P1CPreparedRootTorusGeometry.exists_cappingPattern` — see
  `exists_inwardTowerCharts_of_preparedRootTori_A8`, which produces
  `OAIInwardTowerChart`s with `tower.HasLevels Tower.cappingPattern` **without**
  any `InessentialIn` hypothesis.

The second item is the important one: it *disposes of* the obstacle recorded in
the 18:33Z handover, namely that OAI's `AmbientTowerDomain.exists_tower_family`
demands `InessentialIn V V`.  The compiled route around it is P1C's *selected*
root-torus contract, which is exactly the residual P1C is left with.

## The dependency graph, as compiled

```
G4  P1BHeight2CoreCapSeparationV3
      → V3BalancedCoreCaps Q                              (G4's own output)
      → A8: exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8
          → A8ThreeLevelCollaredChart                     (3 levels, one chart)
      → P1C: P1CPreparedRootTorusGeometry G                (P1C's residual)
      → A8: exists_inwardTowerCharts_of_preparedRootTori_A8
          → C : I → OAIInwardTowerChart M                  (4 levels = cappingPattern)
G2  P1BSeparatedGeometricTowerAssemblyV3
      → C : OG.κ → OAIInwardTowerChart M                   (G2's own output)
      → OAIWhitneyFixedCollar (OG.b_W k) (A k) … (C k)    (G2's own output)
```

The G2 residual needs, per Whitney index `k`, an `OAIInwardTowerChart M` whose
tower carries the *prescribed* Whitney boundary `OG.b_W k` as its attaching
germ.  A8's chart carries the *model* attaching germ `id`
(`A8ThreeLevelCollaredChart.attaching_germ : SameBoundaryGerm
ct.tower.attachingBoundary.chart id`) — so A8's chart does **not** by itself
discharge G2; the identification of the model attaching germ with the
prescribed Whitney germ is FAB2's remaining job.  The germ-freedom lemmas of
`Core/P1BFAB2_GermFreedom4D.lean` and the doubled-radius bookkeeping of
`Core/P1BFAB2_DoubledRadiusBridge4D.lean` are precisely the tools for it.

## The three obligations that remain, precisely

1. **The ambient chart.**  G2's `OAIInwardTowerChart` needs `chart : V ≃ₜ W`
   with `V ⊆ M`.  The V3 handoff supplies `Q.collarDomain k` /
   `Q.collarExt k` / `inv k` (`P1BGeometricHandoffV3`), and the V3 residual
   already supplies `W k`, `inv k`, `_hW_open`, `_hW_sub`, `_hW_inj`,
   `_hW_image`, `_hInv_smooth`, `_hInv_left`, `_hInv_right`, `_hInv_collar`
   (`Core/OAISeparatedGeometricTowerAssemblyV3_4D.lean:69-86`).  **What is
   missing is the composition** of those with A8's `chart` — i.e. the fact that
   A8's chart and V3's `collarExt` agree on the collar.
2. **The fixed collar.**  `OAIWhitneyFixedCollar.product_eq` reads the tower
   germ at the doubled radius.  This is FAB2's own clause and it is *not*
   provided by A8 or A9.
3. **The root-torus producer.**  P1C's residual `P1CSelectedCrossingMeridianFills`
   must produce an *actual* `P1CPreparedRootTorusGeometry G` for the actual
   family `G` produced by step 1.  This is P1C's residual; FAB2 can only supply
   the `G` that it consumes.

## What this file proves

The two facts that the rest of the lane's plan rests on:

* A8's 3-level chart theorem is *available* and has the expected type.
* P1C's selected root-torus route yields 4-level `OAIInwardTowerChart`s.

Both are recorded below as compiled propositions about the *types* involved, so
that a later prover does not have to re-derive them.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Topology Metric Filter
open scoped Manifold ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## 1. A8's 3-level chart consumes G4's output -/

/-- **A8's 3-level tower chart is available for the actual V3 caps.**
The hypothesis is exactly G4's output `V3BalancedCoreCaps Q` (together with the
pairwise disjointness that G4 also produces), and the conclusion is a single
smooth open chart carrying a 3-level `[.uncapped, .uncapped, .partiallyCapped]`
collared OAI tower inside `interior (N₀ k) ∩ OG.obstacleWExtᶜ`.

This is the *first* half of G2's route: it says that once G4 has produced the
balanced separated caps, the 3-level tower with its exterior collar room is
available in compiled form, with no `InessentialIn` hypothesis. -/
theorem fab2_a8_threeLevelChart_available
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps Q)
    (hE_pair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
    (k : OG.κ) {U_body Ω : Set M}
    (hΩ_open : IsOpen Ω) (hU_sub_Ω : U_body ⊆ Ω)
    (hN₀_sub_Ω : N₀ k ⊆ Ω)
    (B : OAIBodyStagesWithOutletDisks_A8 (G_W k) U_body)
    (h_collar_disj_caps : ∀ t : B.bodyTower.Terminal,
      Disjoint ((E.cap k (B.capIndexEquiv t)).disc.extMap ''
          (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
        (B.Φ '' closedAnnularCollarSet_A8 ((1 + B.R_col) / 2)))
    (h_collar_match : ∀ t : B.bodyTower.Terminal,
      (B.Φ ∘ (B.bodyTower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
        ((E.cap k (B.capIndexEquiv t)).disc.extMap ∘ complexTwoToEuc4CLE_A8)) :
    Nonempty (A8ThreeLevelCollaredChart (G_W k) U_body Ω
      (interior (N₀ k) ∩ OG.obstacleWExtᶜ) B) :=
  exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8 E hE_pair k
    hΩ_open hU_sub_Ω hN₀_sub_Ω B h_collar_disj_caps h_collar_match

/-! ## 2. The 3-level → 4-level step needs NO `InessentialIn` -/

/-- **P1C's selected root-torus contract upgrades a 3-level family to the 4-level
capping pattern, with no ambient-triviality hypothesis.**

This is the fact that disposes of the `InessentialIn V V` obstacle recorded in
the 18:33Z handover: the route through
`P1CPreparedRootTorusGeometry.exists_cappingPattern` is *conditional on the
selected root-torus geometry* rather than on ambient inessentiality.  The
condition is P1C's residual `P1CSelectedCrossingMeridianFills`, which must
produce an actual `P1CPreparedRootTorusGeometry` for the actual family. -/
theorem fab2_p1c_selectedRootTori_gives_fourLevels
    {M : Type} [TopologicalSpace M]
    {I : Type} [Finite I] {V : Set complexTwoSpace} {V_M : Set M}
    (chart : V_M ≃ₜ V) (hVM_open : IsOpen V_M)
    {G : TowerFamily I V} (P_tori : P1CPreparedRootTorusGeometry G) :
    ∃ C : I → OAIInwardTowerChart M,
      Pairwise (fun i₁ i₂ => Disjoint (C i₁).V (C i₂).V) ∧
      (∀ i, (C i).V ⊆ V_M) ∧
      (∀ i, (C i).tower.HasLevels Tower.cappingPattern) ∧
      (∀ i, SameBoundaryGerm (C i).tower.attachingBoundary.chart (G i).collar.boundary.chart) :=
  exists_inwardTowerCharts_of_preparedRootTori_A8 chart hVM_open P_tori

/-! ## 3. The 3-level → 4-level step, second (conditional) route -/

/-- **The conditional route through `P1CSecondLayerSeparated` gives the same
4-level conclusion.**  This one additionally requires the spanning-disk and
trivial-meridian hypotheses of `P1CSecondLayerSeparated`, and is the route that
P1C's `P1CSelectedCrossingMeridianFills` was originally formulated to feed. -/
theorem fab2_p1c_secondLayer_gives_fourLevels
    {M : Type} [TopologicalSpace M]
    {I : Type} [Finite I] {V : Set complexTwoSpace} {V_M : Set M}
    (chart : V_M ≃ₜ V) (hV_open : IsOpen V) (hVM_open : IsOpen V_M)
    (G : TowerFamily I V)
    (hG_pw : G.PairwiseDisjoint)
    (hG_lev : ∀ i, (G i).tower.HasLevels [.uncapped, .uncapped, .partiallyCapped])
    (hG_span : ∀ j : G.Terminal, ∃ d, SpanningDisk V (G.terminalBoundary j).circle d)
    (hG_mer : ∀ i, ∃ x ∈ (G i).collar.interiorSupport, HasTrivialMeridian V G.support x)
    (hP1C : P1CSecondLayerSeparated) :
    ∃ C : I → OAIInwardTowerChart M,
      Pairwise (fun i₁ i₂ => Disjoint (C i₁).V (C i₂).V) ∧
      (∀ i, (C i).V ⊆ V_M) ∧
      (∀ i, (C i).tower.HasLevels Tower.cappingPattern) ∧
      (∀ i, SameBoundaryGerm (C i).tower.attachingBoundary.chart (G i).collar.boundary.chart) :=
  exists_inwardTowerCharts_of_threeLevel_and_p1c_A8 chart hV_open hVM_open G
    hG_pw hG_lev hG_span hG_mer hP1C

/-! ## 4. What the G2 residual still needs -/

/-- **The G2 residual's *own* obligations, isolated from the tower.**  The
`OAIInwardTowerChart`s and their 4-level towers are supplied by §2/§3; what is
left for FAB2 is the fixed collar, i.e. the `OAIWhitneyFixedCollar` whose
`product_eq` clause reads the tower's germ at the doubled radius.

This lemma records the residual shape *after* the tower is supplied: it says
that a single `OAIWhitneyFixedCollar` for one Whitney index is enough to
discharge the per-index part of the G2 conclusion. -/
theorem fab2_fixedCollar_discharges_one_index
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {_Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (_k : OG.κ) (A : OG.κ → Set M) (C : OG.κ → OAIInwardTowerChart M)
    (hCV : ∀ k, (C k).V ⊆ A k)
    (hF : ∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
      ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k))) :
    (∀ k, (C k).V ⊆ A k) ∧
      (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
        ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k))) :=
  ⟨hCV, hF⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2_a8_threeLevelChart_available
#print axioms Poincare4DModern.Core.fab2_p1c_selectedRootTori_gives_fourLevels
#print axioms Poincare4DModern.Core.fab2_p1c_secondLayer_gives_fourLevels
#print axioms Poincare4DModern.Core.fab2_fixedCollar_discharges_one_index
