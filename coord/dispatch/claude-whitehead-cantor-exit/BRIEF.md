# CL-WHITEHEAD-CANTOR-EXIT — actual Cantor exits for the original clasp disk

Status: prepared contract, not a proof. Root owns formal dispatch and registration.
Owner proposed: the existing Claude proof session, `agent/claude`.
No further reading of the entire project is needed.

## What this consumes and what is still missing

Your final `WhiteheadSpanningDiskBoxHeight.lean` at `9fb2875a` already supplies the
original truncated disk, its exact longitude boundary, two horizontal original
meridian disks, and box avoidance for every `0 ≤ w < W`. Do not reconstruct them.
The missing finite input is a choice of the **actual radial exit coordinates** in
the endpoint-deleted Cantor set. DS045 supplies actual finite-word middle-third
gaps; its `CantorGapIntervals.lean` at `bca4b268` is compiled and reusable.

The endpoint-deleted set is not yet supplied by either of these modules. A bounded
search of those modules and the current `shrinking/` sources found no existing
exit-level producer. The old `DesignTree`/`WhiteheadStages` uses shifted radial
maps; this packet does not identify it with Freedman's actual product-radial stages.

Source: Freedman 1982, printed p.408, conditions (b), (c) and the paragraph starting
“To miss … it is only necessary to make sure that … lifts to C.S.⁻ level”. The
following sub-induction requires distinct nearby coordinates in this same set.
Local source:
`/Users/zeng/Lean4D-worktrees/claude/research/sources/freedman1982.pdf`,
text lines 2154–2200 in adjacent `freedman1982.txt`.

## Exclusive scope

Create only:

`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/whitehead_cantor_exit/WhiteheadCantorExit.lean`

and that new directory's build/evidence files, plus your task handoff.
Suggested namespace: `Poincare4D.BingShrinking.Whitehead.CantorExit`.
Imports: `CantorGapIntervals`, `WhiteheadSpanningDiskBoxHeight`.
Do not change DS045 or any existing spanning-disk producer. No active source change
was present in the bounded Claude source/handoff status check at HEAD `59a7a454`.
Preserve any newer work that appeared since that check; report overlap before
duplicating it.

## Fixed definitions and exact primary target

Use the original DS045 `leftEndpoint`, `rightEndpoint`, `closedGap`. In the new
namespace define, without changing their meaning:

```lean
open Set Metric Topology
open DS045CantorGapIntervals
open Poincare4D.BingShrinking.Whitehead

def cantorExitLevels : Set ℝ :=
  (cantorSet ∩ Ioo 0 1) \ (⋃ v : List Bool, closedGap v)
def gapCentre (v : List Bool) : ℝ :=
  (leftEndpoint v + rightEndpoint v) / 2
def gapHalfWidth (v : List Bool) : ℝ :=
  (rightEndpoint v - leftEndpoint v) / 2
def closedGapTube (R : ℝ) : Set Ambient :=
  {x | (x.1, x.2.2) ∈ spanClosedTube R ∧
    x.2.1 ∈ ⋃ v : List Bool, closedGap v}

theorem exists_symmetric_cantor_exits (v : List Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < rightEndpoint v - leftEndpoint v ∧
      leftEndpoint v - η ∈ cantorExitLevels ∧
      rightEndpoint v + η ∈ cantorExitLevels
```

This is a producer, with no assumed desired avoidance, endpoint exclusion, or
chosen Cantor membership. The `Ioo 0 1` clause also excludes the two outer endpoints;
it is harmless because the two requested exits are strictly inside the gap's
parent cylinder. The subtraction of **closed** gaps excludes all their endpoints,
not merely their interiors. Do not replace it by membership in `cantorSet` alone.

A concrete possible route, not a mandatory implementation: use
`quarter_mem_cantorSet`, iterated `/3`, reflection, and `wordMap_mem_cantorSet`.
For a sufficiently large `n`, take `t = (1/3)^n / 4`, then the two levels are
`wordMap v ((1-t)/3)` and `wordMap v ((2+t)/3)`. The shared displacement is
`η = t / 3^(v.length+1)`. Endpoint exclusion must actually be proved: the alternating
tail gives non-terminating Cantor coordinates; equivalently these rational levels
have a factor 4 in their reduced denominator while the middle-third endpoints are
triadic. You choose the best Lean implementation. Avoid a new general perfect-set
library if the explicit witness suffices.

## Immediate genuine consumers in the same exclusive task

First prove the exact box identification:

```lean
theorem spanBox_gapCentre (R : ℝ) (v : List Bool) :
    spanBox R (gapCentre v) (gapHalfWidth v) =
      {x | (x.1, x.2.2) ∈ spanClosedTube R ∧ x.2.1 ∈ closedGap v}
```

Then instantiate `W = gapHalfWidth v + η`. Deliver
`exists_cantor_box_avoiding_disk` with the exact proposition
`InstantiatedDiskGoal` in `TypeSmoke.lean` (same definitions, renamed namespace).
It supplies:

- `gapHalfWidth v < W < gapHalfWidth v + ε`;
- the two **actual** levels `gapCentre v ± W ∈ cantorExitLevels`;
- the existing continuous height, its zero boundary, prescribed hatch values and
  bound, closed embedding and homeomorphism from the closed complex unit disk;
- the strengthened exact equality

```lean
boxLift W (gapCentre v) '' truncDisk R ∩ closedGapTube R =
  boxLift W (gapCentre v) '' truncEdge R
```

- the already proved open-box avoidance for this actual gap.

The strengthened equality has a direct existing consumer: use
`boxLift_image_inter_tube` and the two exact horizontal hatch-image theorems. Their
exit levels miss every closed gap, whereas the unchanged boundary level is the
centre of the selected original gap. Do not reprove the height/clasp geometry.
Keep the existing exact longitude-boundary theorem available as an immediately
instantiated corollary if needed; its original `tubeChart` formula must be preserved.

You may commit the exit producer as soon as it compiles and continue the consumer
without waiting for review. Follow the existing milestone discipline: compile
only changed modules, audit named terminals for `propext`, `Classical.choice`,
`Quot.sound`, then proof commit and handoff with SHA and exact object path.

## Source convention and claim boundary

Handoff07 already documents why the printed p.408 choice
`W = (gapWidth+r′)/2`, together with `r′ ∈ C.S.⁻`, cannot by itself be substituted
for the actual two exit memberships. This packet therefore proves those memberships
directly and consumes the existing theorem for arbitrary `W`; it does not silently
“correct” the printed formula or assume its intended normalization.

Likewise the proved amplitude is `|θ| ≤ W < gapHalfWidth+ε`, the precise bound for
an arbitrarily small enlargement of the **closed gap**. This is not the unsupported
bound `|θ| ≤ ε` when `ε` is smaller than the gap half-width. Any later proof relating
this enlargement to earlier disks must supply its actual buffer geometry.

`closedGapTube R` is exactly the original tube times all closed Cantor gaps. It has
not yet been identified with all actual descendant/ramified boxes. This task closes
a finite radial input. It does not close the multi-disk disjointness, sub-induction,
uniform limit, limiting local flatness, §8 Type-II pair, DET, or original theorem.
Do not add these as hidden assumptions or extend into them without a concrete
next consumer.

## Prepared build environment

`environment.json` combines the existing official435 object banks. Source paths
and exact producer SHAs are in `dependencies.json`. The final `type-smoke.json`
records actual compilation of all three contract expressions plus producer imports;
the smoke is only a type check, not a proof of the requested propositions.

Once the new source exists, run:

```sh
python3 /Users/zeng/Lean4D-worktrees/integration/coord/dispatch/claude-whitehead-cantor-exit/compile.py \
  /Users/zeng/Lean4D-worktrees/claude/research/git_claude/whitehead_cantor_exit/WhiteheadCantorExit.lean \
  WhiteheadCantorExit
```

The helper restricts writes to the assigned new scope and its objects/evidence.
Inherited producer objects are read-only; no existing dependency needs rebuilding.
