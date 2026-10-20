# DS140 actual whole halfhandle finite tail adjunction

Mathematical author: DeepSeek (deepseek-flash/max).  The primary module
`ActualWholeHalfhandleTailAdjunction.lean` and the all-owned `Audit.lean` were
authored and compiled in this task.  The predecessor DS139
`ActualWholeHalfhandleSeparation.lean` was already an immutable
author-compiled candidate at host commit `e3c6b5348` (source sha256
`584b382781bebf0bf59b03cb3070f84a65e5ea67f4c0ea856e077aa4624dce75`); it was
consumed read-only.  The exact Codex sources
`ActualWholeCalibratedHalfhandle{,Laws}.lean` (commit
`49d2e40615969f2a4ab8315c9ee5105b34e88cfb`) and
`ActualFilledRegularTailIdentity.lean` were also consumed read-only.

## What is constructed

All objects live in the literal same ambient
`W = CappedCylinder (U : Set P)`.

* `Aold R m = ActualClosedTailCompactRegion.retainedSet R m`, the original
  closed retained tail of the same original realization `R` and the same
  regular stage `m`.
* For one actual bottom whole calibrated half-handle
  `F : BottomWholeCalibratedHalfhandle R C H` (arbitrary foot level `a`):
  `AplusB R m F = Aold R m ∪ range F.map`.
* For one actual top whole calibrated half-handle
  `G : TopWholeCalibratedHalfhandle R C H`:
  `AplusT R m G = Aold R m ∪ range G.map`.
* For finite actual families `Fb i` (`i : Ib`) and `Ft j` (`j : Jt`):
  `Aplus R m Fb Ft = Aold R m ∪ ⋃ i, range (Fb i).map ∪ ⋃ j, range (Ft j).map`.
  The closedness proof is for `[Fintype Ib] [Fintype Jt]` only; it uses
  `isClosed_iUnion_of_finite` twice and never asserts closedness of an
  arbitrary infinite union.

These are literal subsets of the same `W`, built from the actual whole
half-handle maps (whole disk, normal coordinates, actual collars and
retimings), not from an abstract certificate.

## Exact declarations

Single bottom (`F : BottomWholeCalibratedHalfhandle R C H`):

* `bottom_injective : Function.Injective (bottom (U:Set P))`
* `top_injective : Function.Injective (top (U:Set P))`
* `bottom_preimage_range_map F :
    bottom (U:Set P) ⁻¹' range F.map = range F.base.map`
* `top_preimage_range_map F : top (U:Set P) ⁻¹' range F.map = ∅`
* `positive_normal_not_bottom F q (hq : 0 < (q.2 : ℝ)) :
    F.map q ∉ range (bottom (U:Set P))`
* `bottom_single_isClosed_and_traces R m F :
    IsClosed (AplusB R m F) ∧
    bottom (U:Set P) ⁻¹' AplusB R m F =
      bottom (U:Set P) ⁻¹' Aold R m ∪ range F.base.map ∧
    top (U:Set P) ⁻¹' AplusB R m F = top (U:Set P) ⁻¹' Aold R m`

Single top (`G : TopWholeCalibratedHalfhandle R C H`), mirror:

* `top_preimage_range_map_top G :
    top (U:Set P) ⁻¹' range G.map = range G.base.map`
* `bottom_preimage_range_map_top G :
    bottom (U:Set P) ⁻¹' range G.map = ∅`
* `positive_normal_not_top G q (hq : 0 < (q.2 : ℝ)) :
    G.map q ∉ range (top (U:Set P))`
* `top_single_isClosed_and_traces R m G :
    IsClosed (AplusT R m G) ∧
    top (U:Set P) ⁻¹' AplusT R m G =
      top (U:Set P) ⁻¹' Aold R m ∪ range G.base.map ∧
    bottom (U:Set P) ⁻¹' AplusT R m G = bottom (U:Set P) ⁻¹' Aold R m`

Finite families:

* `Aplus_closed R m Fb Ft : IsClosed (Aplus R m Fb Ft)`
* `Aplus_bottom_preimage R m Fb Ft :
    bottom (U:Set P) ⁻¹' Aplus R m Fb Ft =
      bottom (U:Set P) ⁻¹' Aold R m ∪ ⋃ i, range (Fb i).base.map`
* `Aplus_top_preimage R m Fb Ft :
    top (U:Set P) ⁻¹' Aplus R m Fb Ft =
      top (U:Set P) ⁻¹' Aold R m ∪ ⋃ j, range (Ft j).base.map`
* `Aold_subset_Aplus`, `bottom_range_subset_Aplus`, `top_range_subset_Aplus`:
  literal old-tail and whole-image inclusions in `Aplus`.

Final producer:

* `exists_finite_enlarged_closed_tail` takes exactly the original data:
  the original realization `R`, stage `m`, finite index types, original
  regular tubes, foot levels, original collars, saved charts, the signed
  original-axis derivative signs at both feet, and the existing pairwise
  disjointness of the original closed physical tube ranges on each end.  It
  invokes the compiled DS139 producer
  `finite_whole_halfhandle_separation` to choose both actual families
  internally, and returns `Fb`, `Ft` together with:
  `IsClosed (Aplus R m Fb Ft)`, both exact physical trace equations above,
  `Aold R m ⊆ Aplus ...`, every whole bottom/top image contained in
  `Aplus ...`, and `Set.univ.PairwiseDisjoint` of the whole images indexed by
  `Sum Ib Jt`.

No desired actual map, trace equation, closedness certificate or disjointness
certificate is an input.  The only disjointness input is the existing original
closed-tube physical disjointness supplied upstream.

## Proof notes

`Aold` is closed by rewriting
`original_retained_eq_compl_interior_filledHull R m` (the existing filled
regular tail identity) and taking the complement of the open interior.  Each
whole image is closed by `F.closed_embedding.isClosed_range`.  Finiteness of
the index types is what permits the finite `iUnion` of closed images.

For the bottom trace, if `bottom x = F.map q`, then `F.map q` lies in the
physical bottom range, so `F.mem_bottom_iff q` gives `q.2 = 0`.  Writing
`q = (q.1, 0)`, `F.zero q.1` identifies the point with
`bottom (F.base.map q.1)`, and `bottom_injective` gives
`x = F.base.map q.1`.  Conversely every `F.base.map z` is hit by
`F.map (z,0)`.  This also shows explicitly that a positive-normal whole-image
point cannot be an old physical bottom boundary point
(`positive_normal_not_bottom`).  A bottom image never meets the top end by
`F.not_top`.  The top statements are the exact mirror using
`G.mem_top_iff`, `G.zero`, `top_injective`, and `G.not_bottom`.

## Audit

`Audit.lean` audits every declaration owned by module
`ActualWholeHalfhandleTailAdjunction` (28 constants, including definitions and
generated match constants).  Every owned constant depends only on
`propext`, `Classical.choice` and `Quot.sound`; none is unsafe, partial,
`implementedBy`, or an owned axiom.  It also checks and prints the exact types
and axiom sets of the two single-handle checkpoints, the three finite-family
public theorems, the positive-normal lemmas, and the final producer.

Primary build: `build/ActualWholeHalfhandleTailAdjunction-011.json`, exit 0,
source sha256 `957576b7c840eb7729e4bc6c7a6171cd246a004c6e3e058b142df30c4eeac4e4`.
Audit build: `build/Audit-002.json`, exit 0, source sha256
`ee3b6d52622db58324dd6c1eba1397ab13c85e1f87eb16dce93fbf18a3d24de1`.
All earlier failed/WIP primary receipts 001-010 are preserved.

## Scope

This is the actual finite half-handle tail adjunction and its two exact
physical trace equations on the same literal `W`.  It does not prove CP3
retained intersections, native smooth extension, boundary/frontier/corner
smoothing, the relative handle exchange itself, global `pi_0`, the global
closed manifold product, DET/Whitney, cancellation, or the final Poincare
statement.  Those remain with Codex/upstream consumers.
