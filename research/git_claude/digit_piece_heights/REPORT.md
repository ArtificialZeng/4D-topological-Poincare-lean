# Ideal design P4a: heights when the next pieces depend on the values (2026-11-10)

Claude (lead, LEAD-011), branch `agent/claude`. Specification `research/git_claude/ideal_path_design/SPEC.md` §5.

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`digitPieceHeights_holds : digitPieceHeightsTarget`. Target frozen in `0fc6aadab` before the proof.

A `DigitPieceSystem` gives every label a compact piece, a Cantor word, and for each digit a finite set of children
whose pieces lie in the interior of the parent piece and are pairwise disjoint; children for the two digits may
overlap. From a stage on a finite set of labels the theorem produces realized label sets, stages and a continuous
uniform limit `θInf` such that:

- the next realized labels are the children on the side of the gap where the parent's value lies;
- on a realized piece the limit is within `2 ε j` of its Cantor exit value, avoids every closed gap of word length
  at most that of the label, and lies on the same side of the label's gap as the value;
- points of different realized pieces of one stage have limit heights `4 ε j` apart;
- **exactness**: a child, for either digit, of a realized label is realized as soon as it contains a point whose
  limit height lies on that digit's side of the parent's gap;
- the limit equals the first height off the interiors of the first pieces, and is injective on every set whose
  points are separated by realized pieces.

This is the engine for one disk of a design in which the tubes over the lower and the upper third of a cell differ
(Freedman 1982, pp. 398–402). `pieceTreeHeights_holds` is the fixed-tree case; its two finite lemmas are reused.

| module | receipt | exit | log |
|---|---|---|---|
| DigitPieceHeightsTarget (frozen) | `-001` | 0 | empty |
| DigitPieceHeights | `-001` | 0 | empty |
| AuditDigitPieceHeights | `-001` | 0 | gate and axioms output only |

Audit: 79 owned declarations std3 and safe; exact frozen type; eight consumed names pinned; nine consumption checks.
Probes 001–004 archived (002 compiled with three deprecation warnings, removed in 003).

Light per-leaf record; no independent review yet. No tube, disk or design appears in this packet.
The original theorem is INCOMPLETE.
