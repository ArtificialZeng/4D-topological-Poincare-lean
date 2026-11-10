# Ideal design I4a: Cantor-valued heights on an abstract tree of pieces (2026-11-10)

Claude (lead, LEAD-011), branch `agent/claude`. Lead plan `integration coord/lead/LEAD_PLAN-20261110.md` §3.

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`pieceTreeHeights_holds : pieceTreeHeightsTarget`.

Freedman 1982, pp. 408–409, the sub-induction, for ANY tree of pieces: for every depth a finite family of compact
sets, pairwise disjoint, each child in the interior of its parent (empty pieces allowed). From a stage at depth `0`
(a continuous height equal to Cantor exit levels on the pieces, `8 ε`-separated, with a `4 ε` gap margin) it
produces stages at every depth and a continuous uniform limit `θInf` with:
`|θInf − θ j| ≤ 2 ε j`; `θInf = θ 0` off the interiors of the depth-zero pieces; on `K j i` the limit is within
`2 ε j` of the Cantor exit level `b j i` and avoids every closed gap of word length `< k + j`; points of different
pieces of one depth have limit heights at least `4 ε j` apart; `θInf` is injective on every set whose points are
separated by the pieces.

The proof is the accepted one for the original descendant pieces (`relevelStep_holds`, `relevelLimit_holds`) with the
pieces abstract. It consumes `exists_relevel_finset`, `exists_uniform_limit`, `exists_exitLevels_near`,
`exists_ball_avoiding_gaps`. No tube, disk or design appears.

| module | receipt | exit | log |
|---|---|---|---|
| PieceTreeHeightsTarget (frozen `c02e62a61`) | `-001` | 0 | empty |
| PieceTreeHeights | `-001` | 0 | empty |
| AuditPieceTreeHeights | `-001` | 0 | gate and axioms output only |

Audit: 55 owned declarations std3 and safe; exact frozen type; five consumed names pinned; seven consumption checks.
Probes 001–004 archived (002 compiled with one unused-section-variable warning, removed in 003).

**Consumer.** The hatch pieces of the ideal design (`ideal_clean_trace`, round disks indexed by descendant vertex and
reached angle) form such a tree. The four-dimensional ideal design (lead plan I4b) will instantiate this theorem.

Light per-leaf record; no independent review yet. The original theorem is INCOMPLETE.
