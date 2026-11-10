# Ideal design P4b: the heights of one disk of a path design (2026-11-10)

Claude (lead, LEAD-011), branch `agent/claude`. Specification `research/git_claude/ideal_path_design/SPEC.md` §4–§5;
Freedman 1982, pp. 408–409, for one disk.

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`idealDiskHeights_holds : idealDiskHeightsTarget`. Target frozen in `9a4127fe5` before the proof.

## Statement

The disk belongs to a tube over the cell of a word `e`; the last step of the tube has the sign bit `s`. The tubes
below it are a relative design `R` (`IsRelDesign`: `R w` is the finite set of relative paths over the cell
`e ++ w`; `R [] = {[]}`; (ext); (anti)). For every exit tolerance `ε > 0` and budget `κ > 0` there are `W` and a
continuous height `θ` on the capsule plane with:

1. the facts of the October prototype `exists_rotated_subinduction`: exits `gapCentre e ∓ W` are Cantor exit
   levels, `gapHalfWidth e < W < gapHalfWidth e + ε`; `|θ − (gapCentre e + boxHeight W)| ≤ κ`, with equality off the
   interiors of the two hatches; `θ` is the gap centre on the truncated boundary; clasp separation; the lift is
   injective and its image of the truncated disk is a flat 2-cell; the lifted disk misses the open box of the gap;
2. on the hatch `h` the height lies on the side `h` of the gap of `e`;
3. **gap avoidance**: a hatch point in the tube of `r ∈ R w` whose height is on the word `w` (`OnWord e w`) has its
   height in no closed gap of word length `≤ |e| + |w| + 1`;
4. **clearance**: for every `w` and every such gap one `δ > 0` keeps all those heights `δ` away from the gap;
5. **injectivity on the limit set**: `θ` is injective on the hatch points which, for every depth, lie in a tube of
   the design over a word of that length with height on that word.

Items 3 and 4 hold one level deeper than the word of the tube. That is the room the disks of the tubes over
`e ++ w ++ [d]` need: their heights are near the closed gap of `e ++ w ++ [d]`, and item 4 gives the distance by
which the present disk stays away from that gap inside the tubes over `e ++ w`.

Non-vacuity: `isRelDesign_unary` (one unary tower is a relative design).

## Proof

- Labels are a hatch and a chain of links `(digit, full relative path, angle)`. The piece of a label is the
  `hatchHomeo`-image of the hatch disk of its path at its angle (`idealHatchPieces_holds`). `diskSystem` is the
  resulting `DigitPieceSystem`: children nest in the interior of the parent, and two children are disjoint by
  different angles of one path, or by (anti) and the sibling clause.
- `digitPieceMargin_holds` with margin depth `1` runs from the base stage of the prototype (the two hatches at the
  exit levels).
- `exact_trace`: by induction on the word, a hatch point in the tube of `r ∈ R w` with height on the word `w` lies
  in a realized piece with path `r` and digits `w`. The step uses (ext), the exact hatch trace, the angle
  decomposition `anglesFrom_add` and the exactness clause of the engine.
- Clearance: the realized pieces with digits `w` form a compact set on which the limit avoids the gap.
- Injectivity: two limit points in one realized piece of depth `j` are `(7/8192)^j / 16` close, since a path over
  a word of length `j` has at least `j` steps.

## Record

| module | receipt | exit | log |
|---|---|---|---|
| IdealDiskHeightsTarget (frozen) | `-002` | 0 | empty (`-001` exit 1: a wrong namespace in an `open` line, kept) |
| IdealDiskHeights | `-001` | 0 | empty |
| AuditIdealDiskHeights | `-001` | 0 | gate and axioms output only |

Audit: 74 owned declarations std3 and safe; exact frozen type; 28 consumed names pinned to their modules; 36
consumption checks; the non-vacuity witness has an `IsRelDesign` type. Probes 001–003 archived (the proof compiled
at the first attempt).

Environment: own objects and `ideal_path_design/objects` prepended to the `digit_piece_heights` environment (the
same `ideal_clean_trace` base; no module name occurs twice among the own directories).

Not claimed: several disks, disjointness of different disks, the four-dimensional design, the decomposition,
shrinking, standardness, DET, Poincaré. Light per-leaf record; no independent review yet.
The original theorem is INCOMPLETE.
