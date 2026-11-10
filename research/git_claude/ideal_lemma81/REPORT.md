# Ideal design I6a: Lemma 8.1 for a path design (2026-11-10, in progress)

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

Not claimed: shrinking of the mixed stages relative to a disk, Lemma 8.1, Steps 2–3, standardness, DET, Poincaré.
The original theorem is INCOMPLETE.
