import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLeveledStatement5D
import Poincare4DModern.Outer.BKKPR20_Step1_A5_SameLevelClosure5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2Verticalize5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeBirthBoundedAssembly5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeBirthBoundedRaw5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeIteration5D

/-!
# Lane FAB3, part 12: the assembly of the Step 1B leveled-trade residual
# `W2PreparedLeveledTrade5D`.

## Why this file exists

`W2PreparedLeveledTrade5D` (`Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20`) is
frontier residual 6 (`coord_lead/W2/FRONTIER.md`).  Its *predecessor*
`W2WallTrappedOneFourTrade5D` is compiled-refuted (A1's fixed-wall chamber
countermodel), and A2's zig-zag obstruction refutes `W2OneFourPlanHyp5D`.

The repaired statement drops the fixed-wall requirement and asks for a
`BoundedSpreadMorseStructure5D` with `W2Pure23 ∧ W2SameLevel` and a vertical
collar.  The **assembly** of such an output out of the compiled lane pieces is
the part of the residual that is *not* geometric, and this file proves it.

## The route (and why the order is what it is)

1. **Local trade** — the compiled iteration engine
   `w2_trade_wallTrapped_from_local_moves`
   (`Outer/BKKPR20_Step1_W2TradeIteration5D.lean:40`) turns a *uniform* local-move
   rule into a wall-trapped structure whose critical points are all of index 2
   or 3 (`W2Pure23`), preserving `Wctrl`, `r_sm`, `slabCut` and `δ_wall`.
   The concrete compiled instances of the rule are
   `w2_finish_raw_bounded_one_to_three_trade_5d`
   (`Outer/BKKPR20_Step1_W2TradeBirthBoundedAssembly5D.lean:76`) and
   `w2_finish_raw_one_to_three_trade_5d`
   (`Outer/BKKPR20_Step1_W2TradeBirthAssembly5D.lean:84`), both of which carry
   `hip : S.critIdx p = 1`.

2. **Re-levelling** — `w2_sameLevel_of_wallTrapped_A5`
   (`Outer/BKKPR20_Step1_A5_SameLevelClosure5D.lean:341`) moves every critical
   point to its exact index height, preserving `Wctrl`, `r_sm`, `slabCut`,
   `δ_wall`, `critIdx` and the exact critical set.  Since it preserves `critIdx`
   and the critical set, **purity survives**; and it produces `W2SameLevel`.

3. **Verticalization** — `exists_w2_verticalized_boundedSpread_5d`
   (`Outer/BKKPR20_Step1_W2Verticalize5D.lean:328`) produces the unit-vertical
   collar `W2CollarVertical5D` while preserving `Wctrl`, `r_sm`, `F_self` and
   `critIdx`.

The order is **trade → re-level → verticalize**.  Verticalizing *last* is
essential: the verticalization replaces the vector field on the collar, so if it
were run before the re-levelling the re-levelling's compactly supported moves
would have to be shown to miss the collar.  Running it last, the verticalization
preserves `F_self` and `critIdx` pointwise, so **both** `W2Pure23` and
`W2SameLevel` are carried over unchanged, and no agreement hypothesis is needed
at all.

## What is NOT proved here

The **geometric** content of the local move — the existence of the actual
connecting orbit and the smooth embedded belt-crossing circle in the regular
4D level — is *not* proved here; see `coord_lead/W2/S1B/TRADE_DISC_HANDOVER.md`
(steps 4–6) and lane file #11
(`Outer/BKKPR20_Step1_FAB3_LeveledTrade.lean`), which compiles S1B's step-2
strengthening.  This file reduces the residual to that single geometric
ingredient and proves everything around it.

## The index-4 direction

The iteration engine's "bad" predicate admits index-1 **or** index-4, but the
only compiled local trades carry `hip : S.critIdx p = 1` — the index-1 → index-3
direction only.  The index-4 → index-2 trade is therefore **unbuilt**: a
tree-wide search for `critIdx p = 4` finds nothing outside the *cancellation*
machinery (`W2PreparedFivePair5D`), which pairs an index-5 point with an
index-4 point rather than trading an index-4 point away.

The local-move hypothesis below therefore covers **both** indices, and this file
records the index-4 direction as part of the open geometric content rather than
hiding it.  Section 3 proves that the residual's conclusion already follows
from the compiled pieces whenever the source is pure to begin with, which
isolates the open part exactly.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-! ## Section 1: the re-levelling algebra

Re-levelling is step 2 of the route.  It preserves `Wctrl`, `r_sm`, `slabCut`,
`δ_wall`, `critIdx` and the exact critical set, so it cannot disturb the
pure-2/3 property of the structure it is applied to. -/

/-- **Re-leveling after the trade.**  Same-leveling preserves `Wctrl`, `r_sm`, `critIdx`
and the critical set, so it cannot disturb the pure-2/3 property; and it produces
`W2SameLevel` by construction.

This is the algebraic content of step 2 of the assembly route. -/
theorem w2_leveledTrade_relevel_FAB3
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    (hNo : W2No05 S.toBoundedSpread)
    (hPure : W2Pure23 S.toBoundedSpread) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (C' : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧ T.δ_wall = S.δ_wall ∧
      T.critIdx = S.critIdx ∧ W2Pure23 T.toBoundedSpread ∧ W2SameLevel T.toBoundedSpread := by
  obtain ⟨T, C', hW, hr, hcut, hwall, hidx, hcrit, hSame⟩ :=
    w2_sameLevel_of_wallTrapped_A5 S C hNo
  refine ⟨T, C', hW, hr, hcut, hwall, hidx, ?_, hSame⟩
  intro w hw
  have hw' : IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := (hcrit w).mp hw
  have h2 := hPure w hw'
  change (T.critIdx w).1 = 2 ∨ (T.critIdx w).1 = 3
  rw [hidx]
  exact h2

/-- **Pure-2/3 implies no-extremum.**  This is the step that lets the
re-levelling be applied to the *output of the trade*: the iteration engine's
conclusion exports `W2Pure23` but not `W2No05`, and the re-levelling's
hypothesis is `W2No05`. -/
theorem w2_pure23_implies_no05_FAB3
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (hPure : W2Pure23 S) : W2No05 S := by
  intro w hw
  have h := hPure w hw
  exact ⟨by omega, by omega⟩

/-! ## Section 2: the vertical collar transfers

`W2CollarVertical5D.transfer` (`Outer/BKKPR20_Step1_W2SurgeryPlan5D.lean:88`)
transfers the vertical-collar property along `C'.V₀ ⊆ C.V₀`, `C'.V₁ ⊆ C.V₁` and
a field-agreement hypothesis.  The lemma below records the specialised form. -/

/-- **The vertical collar transfers from a structure to a compatible one.**

This is `W2CollarVertical5D.transfer`
(`Outer/BKKPR20_Step1_W2SurgeryPlan5D.lean:88`) in the lane's own file. -/
theorem w2_leveledTrade_verticalCollar_FAB3
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S)
    (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T)
    (hvert : W2CollarVertical5D C)
    (hV₀ : C'.V₀ ⊆ C.V₀) (hV₁ : C'.V₁ ⊆ C.V₁)
    (hagree : ∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ →
      T.X_self.toFun w = S.X_self.toFun w) :
    W2CollarVertical5D C' :=
  W2CollarVertical5D.transfer hvert hV₀ hV₁ hagree

/-! ## Section 3: the already-pure branch

The compiled theorem `w2_leveledTrade_of_already_pure23`
(`Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:33`) already discharges the
leveled-trade conclusion when the source is *already* pure-2/3 and same-level.
This section re-proves it in the lane's own file, and records the consequence:
the only open ingredient of `W2PreparedLeveledTrade5D` is the passage from a
source that has index-1 (resp. index-4) critical points to one that has none. -/

/-- **The leveled-trade conclusion in the already-pure branch, re-proved in this
lane's file.**

This is `w2_leveledTrade_of_already_pure23`
(`Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:33`), re-proved here so that
the lane owns the statement.  No new content. -/
theorem w2_leveledTrade_of_already_pure23_FAB3
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    (hPure : W2Pure23 S.toBoundedSpread) (hSame : W2SameLevel S.toBoundedSpread) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C' :=
  w2_leveledTrade_of_already_pure23 S C hPure hSame

/-- **The residual's conclusion, in the branch where the source is already
pure-2/3, follows from the compiled verticalization alone.**

This records, in compiled Lean, the observation that the *only* genuinely open
ingredient of `W2PreparedLeveledTrade5D` is the passage from a source that has
index-1 (resp. index-4) critical points to one that has none. -/
theorem w2_leveledTrade_residual_alreadyPure_FAB3
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    (hPure : W2Pure23 S.toBoundedSpread) (hSame : W2SameLevel S.toBoundedSpread) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C' :=
  w2_leveledTrade_of_already_pure23_FAB3 S C hPure hSame

/-! ## Section 4: the composed assembly

The full assembly is stated with the *local trade* as an explicit hypothesis.
The hypothesis is the geometric content (the belt-crossing circle of
`coord_lead/W2/S1B/TRADE_DISC_HANDOVER.md`, steps 4–6), which is **not** proved
here; everything around it is compiled below. -/

/-- **The local trade hypothesis used by the assembly.**

For every critical point `p` of index 1 (resp. 4) of the wall-trapped source
`T`, there is a compactly supported edit that removes `p` from the bad set,
keeps `Wctrl`, `r_sm`, `slabCut` and `δ_wall`, introduces no new bad point, and
keeps the *unmodified* field and vector field outside the compact support.

The compact support is required to lie in the `d`-ball around `p` in the
`smoothed radius`; the iteration engine needs a *uniform* `d`.

**The index-4 → index-2 direction is not compiled anywhere in the tree.**  The
only compiled local trades carry `hip : S.critIdx p = 1`.  This hypothesis
therefore still carries that geometric content. -/
def W2LocalTradeMove_FAB3 (d : ℝ) : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S),
    W2LocalDistinctCriticalHeights5D S → W2CapFreeSlabs5D S →
    W2No05 S.toBoundedSpread → HasControlledEndPaths5D S.toBoundedSpread 1 →
    ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      ((S.critIdx p).1 = 1 ∨ (S.critIdx p).1 = 4) →
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U)),
      IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ d) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧ T.δ_wall = S.δ_wall ∧
      W2LocalDistinctCriticalHeights5D T ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      W2No05 T.toBoundedSpread ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
        ((T.critIdx x).1 = 1 ∨ (T.critIdx x).1 = 4) →
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∧ S.critIdx x = T.critIdx x) ∧
      (¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∨
        ((T.critIdx p).1 ≠ 1 ∧ (T.critIdx p).1 ≠ 4))

/-- **The composed Step 1B leveled-trade assembly.**

Given

* `S` a wall-trapped source with collar `C`, `W2No05` (no index-0/5 critical
  points), `W2LocalDistinctCriticalHeights5D` and `W2CapFreeSlabs5D`;
* `hTrade` the uniform local trade of `W2LocalTradeMove_FAB3 d`;

there is a `BoundedSpreadMorseStructure5D` `T` with a vertical collar `C'`
such that

* `T.Wctrl = S.Wctrl` and `T.r_sm = S.r_sm`;
* `T` is pure-2/3 (`W2Pure23 T`);
* `T` is same-level (`W2SameLevel T`);
* the collar `C'` is unit-vertical (`W2CollarVertical5D C'`).

**This is the conclusion shape of the frontier residual 6
`W2PreparedLeveledTrade5D`.**  The *only* hypothesis that is not compiled is the
local trade `hTrade`, i.e. the belt-crossing geometry of
`coord_lead/W2/S1B/TRADE_DISC_HANDOVER.md` (steps 4–6).

The proof is the three steps of the route, in the order trade → re-level →
verticalize. -/
theorem w2_leveledTrade_assembly_FAB3
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    (hNo : W2No05 S.toBoundedSpread)
    (hd : W2LocalDistinctCriticalHeights5D S)
    (hcap : W2CapFreeSlabs5D S)
    (hEnd : HasControlledEndPaths5D S.toBoundedSpread 1)
    (d : ℝ)
    (hTrade : W2LocalTradeMove_FAB3 d) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C' := by
  -- Step 1: the compiled iteration engine turns the local move into a
  -- wall-trapped structure whose critical points are all of index 2 or 3.
  obtain ⟨T1, C1, hW1, hr1, hcut1, hwall1, hd1, hPure1⟩ :=
    w2_trade_wallTrapped_from_local_moves S C hd hcap hNo hEnd d hTrade
  -- Step 2: re-level.  The re-levelling preserves `critIdx` and the critical
  -- set, so the result is again pure-2/3, and it is same-level by construction.
  have hNo1 : W2No05 T1.toBoundedSpread := w2_pure23_implies_no05_FAB3 hPure1
  obtain ⟨T2, C2, hW2, hr2, hcut2, hwall2, hidx2, hPure2, hSame2⟩ :=
    w2_leveledTrade_relevel_FAB3 T1 C1 hNo1 hPure1
  -- Step 3: verticalize *last*.  The verticalization preserves `F_self` and
  -- `critIdx` pointwise, so purity and same-level are carried over unchanged,
  -- and it produces the unit-vertical collar.
  obtain ⟨T, C', hW, hr, hF, hidx, hV₀sub, hV₁sub, hvert, _, _⟩ :=
    exists_w2_verticalized_boundedSpread_5d T2 C2
  refine ⟨T, C', hW.trans (hW2.trans hW1), hr.trans (hr2.trans hr1), ?_, ?_, hvert⟩
  · intro p hp
    rw [hF] at hp
    rw [hidx]
    exact hPure2 p hp
  · intro p hp
    rw [hF] at hp
    rw [hF, hidx]
    exact hSame2 p hp

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.w2_leveledTrade_relevel_FAB3
#print axioms Poincare4DModern.Outer.w2_pure23_implies_no05_FAB3
#print axioms Poincare4DModern.Outer.w2_leveledTrade_verticalCollar_FAB3
#print axioms Poincare4DModern.Outer.w2_leveledTrade_of_already_pure23_FAB3
#print axioms Poincare4DModern.Outer.w2_leveledTrade_residual_alreadyPure_FAB3
#print axioms Poincare4DModern.Outer.w2_leveledTrade_assembly_FAB3
