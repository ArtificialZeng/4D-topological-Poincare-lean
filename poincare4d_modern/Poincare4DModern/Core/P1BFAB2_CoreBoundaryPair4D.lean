import Poincare4DModern.Core.OAIV3BalancedCapSeparation4D
import Poincare4DModern.Core.P1BFAB2_Balance4D

/-!
# FAB2 — G4's `coreBoundary_pair` follows from the pairwise framing disjointness

`Poincare4DModern.Core.V3BalancedCoreCaps` carries the field

```lean
coreBoundary_pair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
  Disjoint (range (cap j.1 j.2).disc.core ∪ range (height2CapBoundary (G_W j.1) j.2).map)
    (range (cap j'.1 j'.2).disc.core ∪ range (height2CapBoundary (G_W j'.1) j'.2).map))
```

This file proves the reduction

```lean
fab2_coreBoundary_pair_of_pairwiseFramingDisjoint
```

namely that `coreBoundary_pair` is a **consequence** of the pairwise *framing*
disjointness that the G2 residual already demands as its hypothesis `_hPair`:

```lean
Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
  Disjoint (range (cap j.1 j.2).disc.framing) (range (cap j'.1 j'.2).disc.framing))
```

## Why this is a reduction and not a new obligation

Both `core` and the attaching boundary `b.map` are subsets of the *framing range*:

* `FramedImmersedDisc.range_core_subset : Set.range f.core ⊆ Set.range f.framing`, and
* `FramedImmersedDisc.agrees_boundary : ∀ p : attachingRegion, framing p.1 = b.map p`,

so `Set.range b.map ⊆ Set.range f.framing`.  Hence

```lean
range (cap j).disc.core ∪ range (height2CapBoundary …).map ⊆ range (cap j).disc.framing
```

and therefore *pairwise framing disjointness implies pairwise disjointness of the
unions* — the whole of `coreBoundary_pair`, in one step, for all pairs of labels
(including labels in different Whitney indices `k`).

This matters because the compiled `V3BalancedCoreCaps.exists_separatedFrames` goes the
*other* way (`coreBoundary_pair` ⟹ pairwise framing disjointness), so without this
lemma the pair would be a circular dependency.  With it, the direction needed by
G4's downstream consumer (A8's `exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8`,
whose hypothesis `hE_pair` is exactly the pairwise *framing* disjointness) is the
one that is cheap.

## What remains open for G4

`coreBoundary_pair` is now *derived*.  The remaining field of `V3BalancedCoreCaps`
not supplied by the compiled preparation is `cap_balance`, which this lane has
reduced to the injective-core case (`Core/P1BFAB2_Balance4D.lean`); the general
algebraic case (`k₊ = k₋` for a cap with genuine self-intersections) remains open.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
variable [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
variable {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
variable {OG : TwoScaleProp16_1Output P δ_out η_fill}
variable {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-! ## 1. The core range and the boundary range sit inside the framing range -/

omit [SecondCountableTopology M] in
/-- **The attaching boundary of a cap is contained in the cap's framing range.**
This is the second half of the reason why `coreBoundary_pair` follows from
pairwise framing disjointness. -/
theorem fab2_boundary_map_subset_framing_range
    {b : FramedDiskBoundary M K} (C : CInfFramedDisc b) :
    Set.range b.map ⊆ Set.range C.framing := by
  rintro _ ⟨p, rfl⟩
  exact ⟨p.1, C.agrees_boundary p⟩

omit [SecondCountableTopology M] in
/-- **The core range of a cap is contained in the cap's framing range.** -/
theorem fab2_core_subset_framing_range
    {b : FramedDiskBoundary M K} (C : CInfFramedDisc b) :
    Set.range C.core ⊆ Set.range C.framing :=
  C.range_core_subset

/-! ## 2. `coreBoundary_pair` from pairwise framing disjointness -/

/-- **`coreBoundary_pair` is a consequence of the pairwise framing disjointness.**

The hypothesis is *exactly* the `_hPair` hypothesis of the G2 residual
`Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3` and the `hE_pair`
hypothesis of A8's `exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8`,
so G4's `coreBoundary_pair` adds **no** new geometric content beyond it. -/
theorem fab2_coreBoundary_pair_of_pairwiseFramingDisjoint
    {_Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (cap : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i))
    (hframe : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (cap j.1 j.2).disc.framing) (range (cap j'.1 j'.2).disc.framing))) :
    Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (cap j.1 j.2).disc.core ∪ range (height2CapBoundary (G_W j.1) j.2).map)
        (range (cap j'.1 j'.2).disc.core ∪ range (height2CapBoundary (G_W j'.1) j'.2).map)) := by
  intro j j' hj
  have hsub : ∀ k (i : Height2CapIndex (G_W k)),
      (range (cap k i).disc.core ∪ range (height2CapBoundary (G_W k) i).map)
        ⊆ range (cap k i).disc.framing := by
    intro k i
    exact union_subset (fab2_core_subset_framing_range (cap k i).disc)
      (fab2_boundary_map_subset_framing_range (cap k i).disc)
  exact Disjoint.mono (hsub j.1 j.2) (hsub j'.1 j'.2) (hframe hj)

/-- **The same conclusion, phrased with the framing ranges of the *actual* cap family
of a `V3BalancedCoreCaps`.**  This is the form G4's downstream consumers need:
given a `V3BalancedCoreCaps` whose caps are pairwise framing-disjoint, the
`coreBoundary_pair` field is redundant. -/
theorem fab2_coreBoundary_pair_of_E_pairwiseFramingDisjoint
    {_Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps _Q)
    (hframe : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing))) :
    Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap j.1 j.2).disc.core ∪ range (height2CapBoundary (G_W j.1) j.2).map)
        (range (E.cap j'.1 j'.2).disc.core ∪ range (height2CapBoundary (G_W j'.1) j'.2).map)) :=
  fab2_coreBoundary_pair_of_pairwiseFramingDisjoint (_Q := _Q) E.cap hframe

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2_boundary_map_subset_framing_range
#print axioms Poincare4DModern.Core.fab2_core_subset_framing_range
#print axioms Poincare4DModern.Core.fab2_coreBoundary_pair_of_pairwiseFramingDisjoint
#print axioms Poincare4DModern.Core.fab2_coreBoundary_pair_of_E_pairwiseFramingDisjoint
