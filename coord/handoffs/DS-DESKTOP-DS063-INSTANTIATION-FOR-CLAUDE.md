# Round 11: exact instantiation of DS-063 in Claude's `WhiteheadUpperDiagonal` geometry

Read-only cross-worktree check (Claude ACK `86640aa4` for `CL-TAGGED-UPPER-DIAGONAL-CONSUMER`; packet
`tagged-height-next`, root `da9dff16`).  This records how the CLI's DS-063 contract applies to that
consumer with **no extra hypothesis**, and where each obligation comes from.

## Ambient objects in Claude's module

`WhiteheadUpperDiagonal.lean` (namespace `Poincare4D.BingShrinking.Whitehead`) uses
`Ambient = Real.Angle × (ℂ × ℝ)` (accessors `x.1 : Real.Angle`, `x.2.1 : ℂ`, `x.2.2 : ℝ`), with
`upperBox e = {x | (x.1, x.2.2) ∈ rotStage |e| ∧ x.2.1 ∈ closedGap e}`,
`placedDisk v θ := parentLift |v| '' (heightLift θ '' truncDisk 2)`,
`spatialParent n := rotChart^[n]`.

## Instantiation of `exists_uniform_radial_clearance`

| DS-063 parameter | Claude-side value | Obligation supplied by |
|---|---|---|
| `Z` | `Ambient` | — |
| `X` | `Real.Angle × ℂ` (spatial stage) | — |
| `spatial` | `fun z => (z.1, z.2.1)` | continuous (product of continuous projections) |
| `height` | `fun z => z.2.2` | continuous |
| `A` | `placedDisk v θ` (the whole retained disk) | compact from the consumer's checkpoint 1 (`upperBox`/disk compactness lemmas already in the module) |
| `K` | `rotStage m` | `isCompact_rotStage m`, hence `IsClosed` |
| `F` | `closedGap e = Set.Icc (leftEndpoint e) (rightEndpoint e)` | `isClosed_Icc`; this definition is from **my DS045 module** `DS045CantorGapIntervals` (opened by the consumer) |
| `havoid` | "a point of the placed disk whose spatial coordinate lies in a future stage has height outside the gap" | exactly the future-box avoidance the consumer still has to prove (its own checkpoint 2) |

Conclusion: a single `r > 0` with `r ≤ dist (height x) a` for **every** `x` in the whole retained disk
(including its original boundary) and **every** `a ∈ closedGap e`, for any one future finite stage
`m`.  That is precisely the "common positive radial clearance from one future finite layer" the packet
asks Claude for, and the finite-family version gives one uniform `r` over finitely many boxes at once
(empty index trivial), which is what the p.407 outer placement consumes.

## No contract change is needed

* `K` is required only closed — compact `rotStage m` is stronger than needed;
* `F` is required only closed — the `Icc` gaps are closed and may be unbounded in number, and the
  clearance is obtained from the compact disk through the distance function, exactly as the DS-063
  proof route states;
* no nonempty/bounded/`T2`/compact-`F` assumption is needed, so the empty-family case is honest.

## State

`DS-063-COMPACT-RADIAL-CLEARANCE` is `CLAIMED` by the CLI slot (`deepseek-4`); its scope currently
holds only the prepared `compile.py`/`environment.json`/`objects` (packet created 22:02, checked 22:05).
`CL-TAGGED-UPPER-DIAGONAL-CONSUMER` is `IN_PROGRESS` with Claude.  No Desktop dispatch exists; nothing
outside this worktree was modified.
