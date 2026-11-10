# Ideal design I6a: Lemma 8.1 for a path design (2026-11-10, CLOSED)

Claude (lead, LEAD-011), branch `agent/claude`. Freedman 1982, Lemma 8.1 (p. 427): the image of each spanning disk
is flat in the quotient by the Whitehead continua. Route (lead plan §4b, row I6a): stages adapted to one disk, the
slice-fixing model move of scope `slice_unclasp`, then `pieceQuotient_holds` with the disk as the relative set.

Environment: own objects, `ideal_disk_sep/objects`, then the `slice_unclasp` environment. Official Lean 4.35.0;
axioms `propext`, `Classical.choice`, `Quot.sound`.

## M1. Mixed stages (`mixedStages_holds`)

**Proved**: `mixedStages_holds : mixedStagesTarget`. Target frozen in `41d55583a` before the proof.

`mixIdx P N L k` are the pairs `(e, p)` with `|e| = L k` and `p ∈ P (e.take (N k))`; the mixed piece is
`piece4 e p` (the tube over the first `N k` digits, the padded cell of the whole word); `mixStage P N L k` is the
union. For a path design and monotone `N`, `L` with `N k ≤ L k` and `N` unbounded: the mixed pieces are a piece
system, and `⋂ₖ mixStage P N L k = ⋂ₙ stage4 P n`. With the transfer clause of `pieceQuotient_holds`, every Step 1
map is a quotient map of the mixed piece system.

Proof: disjointness by `cellN_disjoint_of_ne` or (anti); nesting by `IsPathDesign.ancestor` and
`cellN_take_subset`; the intersection by truncating a mixed piece to depth `n ≤ N k`, and conversely from the chain
of pieces through a point (`exists_chain`).

| Module | Official | Result |
|---|---|---|
| `MixedStagesTarget` | `-001` | exit 0 |
| `MixedStages` | `-001` | exit 0, no warning |
| `AuditMixedStages` | `-001` | exit 0: exact frozen type; 13 owned declarations, each safe and on the three standard axioms; pinned names; consumption checks |

Not claimed in M1: shrinking relative to a disk, Lemma 8.1.

## M2. The stages shrink relative to one disk (`diskShrink_holds`)

**Proved**: `diskShrink_holds : diskShrinkTarget` (revision 2 of the target, frozen in `2ce498708` before the official
compile of the proof). For a path design `P` without empty paths, a disk family `θ` for a tolerance below the gaps
and a disk `(e₀, p₀)` with `IsDiskSep`: `ShrinksInside (stage4 P) (placedDisk p₀ (θ e₀ p₀))`.

Proof (`DiskShrink.lean`, 888 lines):
* Mixed stages adapted to the disk: tubes of depth `N k = |e₀| + 1 + k`, cells of depth `L k` (`depthL`), where
  `L (k+1)` is so large that the level window of a chart, of length `(3/2)(1/3)^{L(k+1)}`, is shorter than the
  separation constants of the disk for the words of length `k + 1`.
* Charts: the Step 1 charts `chartOf` for the index set `dIdx`, precomposed with the angular reparametrization
  `shiftOf` (`angleShift_holds`) which moves the model slice onto the slice angle of the chart.
* The disk in a chart (`chart_disk_point`, `chart_disk_pair`): a point of a charted torus on the disk is a hatch
  point in the core tube of the relative path of the chart, at a height on the word of the chart
  (`onWord_of_mem_cellN`: padded cells and the gap avoidance of the disk); `IsDiskSep` puts two such points on one
  trace disk, which is the slice of the model at a trace angle `β`.
* Slice angles: `β` for a chart meeting the disk, `π/2` otherwise (a fixed point of `branch false`); the charted
  slices are small (`chart_slice_small`: the trace similarity of scale `pathScale r ≤ (7/8192)^{|r|}` and the uniform
  continuity of `pathMap p₀`).
* `sliceStages_holds` gives `ShrinksInside (mixStage P N L) disk`; `shrinksInside_stage4_of_mixStage` gives the
  statement for `stage4 P` (`stage4 P (L k) ⊆ mixStage P N L k ⊆ stage4 P (N k)`).

## M3. Lemma 8.1 (`idealLemma81_holds`)

**Proved**: `idealLemma81_holds : idealLemma81Target` (revision 2). For every Step 1 map `π : Ambient → Q` and every
disk with `IsDiskSep`: (1) for all `m`, `η > 0` a homeomorphism `g : Ambient ≃ₜ Q` within `η` of `π`, equal to `π`
off `stage4 P m` and on the disk; (2) `IsFlatTwoCell (π '' placedDisk p₀ (θ e₀ p₀))`.

Proof: M2, the relative clause of `pieceQuotient_holds` for the piece system of the stages, and the flatness of the
placed disk (`idealDiskDisjoint_holds`) carried by `g` (`IsFlatCellOf.image_homeomorph`).

This is a variant of Freedman's Lemma 8.1 (a global homeomorphism instead of an embedding of `d × Δ²`; one disk at a
time; the ideal path design, not actual tubes); agreement near the boundary of the disk is not stated.

## Review

`REVIEW-I6A-20261110.md`: independent pre-proof review of revision 1 of both targets (commit `68a6a8d00`):
`diskShrinkTarget` PASS, `idealLemma81Target` PASS_WITH_SCOPE, no BLOCKER or MAJOR; the reviewer proved both
statements in scratch (not project evidence) and found that the depth functions of revision 1 were redundant.
Dispositions: revision 2 of both targets (`2ce498708`). The proof modules were not reviewed by a second party
(kernel and gates only).

| Module | Official | Result |
|---|---|---|
| `DiskShrinkTarget` | `-001` (rev 1), `-002` (rev 2) | exit 0 |
| `IdealLemma81Target` | `-001` (rev 1), `-002` (rev 2, comment and imports) | exit 0 |
| `DiskShrink` | `-001` | exit 0, empty log |
| `AuditDiskShrink` | `-001` | exit 0: exact frozen type; 90 owned declarations, each safe and on the three standard axioms; pinned names; consumption checks |
| `IdealLemma81` | `-001` | exit 0, empty log |
| `AuditIdealLemma81` | `-001` | exit 0: exact frozen type; 2 owned declarations; pinned names; consumption checks |

Probes: `dev/probe-runs/` holds every scratch run with source and log (`003`, `006` failed and were corrected;
`008` and earlier `DiskShrink`/`IdealLemma81` runs were against revision 1 of the targets; `011`–`014` against
revision 2). Probes are not evidence.

Not claimed: a homeomorphism fixing several disks at once; nullity or disjointness of the images of the disks
(scope `ideal_step_two`); Steps 2–3; Theorem 8.1; the adapter to actual tubes; standardness; DET; Poincaré.
**The original theorem `poincare_4d_topological` is INCOMPLETE.**
