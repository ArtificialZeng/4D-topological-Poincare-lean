# CL-ACTUAL-TYPE-II-FIRST-HEIGHT: proof handoff (S10 item 4, first Cantor-height refinement)

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

**Authority.** Codex spec `CX-TYPE-II-NEXT-ORIGINAL-CONSUMER-SPEC-20261107` (dispatched `2fefa13d7`). Its report is
author-read and ACKed in this scope's `ACK.md` (`74c2cf50b`). The raw was frozen before proof.

## Result (candidate `f7728702e`; envelope `coord/orchestrator/inbox/CL-ACTUAL-TYPE-II-FIRST-HEIGHT.json`)

`firstHeightRefinement_holds : firstHeightRefinementTarget`. It holds for the original `T`, `D`, `w`, a literal gap
word `e` and any `ε > 0`, with `L = gapCentre e`, `w₀ = gapHalfWidth e` and `P` the SAME same-child placement.
1. **The exact finite trace of every immediate successor tube.**
   - Pieces `K (h, v)` in the two ORIGINAL hatches: compact, strictly interior, pairwise disjoint.
   - Exhaustive on `truncDisk 2`; empty traces are allowed.
2. **The produced first height.**
   - Cantor exits `L ∓ W` with `w₀ < W < w₀ + ε`, and `0 < κ < W − w₀`.
   - A continuous `θ₁`, and injective Cantor-exit values `a (h, v)` near `L ± W`, with `θ₁ = a (h, v)` on `K (h, v)`.
   - `θ₁` is within `κ` of `L + boxHeight W`, and equal to it off the hatch interiors.
   - The clasp separation.
3. **Boundary, gap and original stage objects.**
   - `θ₁ = L` on the edge, and the closed-gap biconditional holds.
   - The ORIGINAL box `= P '' spanBox 2 L w₀`.
   - The same-child marks, and the complete open room.
   - The pointwise marked circle.
   - A flat placed disk (genuine `WhiteheadPlacedFlat`), meeting the box exactly in that circle.

**Key geometric step.**
- **The read and the strict room.** A successor read has old parameter norm `< 2` (`stdPath_succ`,
  `stdPattern_eq_chart`, `childChart_interior`). The disk-framed read of `tubeChart (u, ζ)` has norm `‖ζ‖`
  (`stagePlacement_diskFramedBox`, `norm_gauge_diskTwist`).
- **Edge and hatches.** So the edge (`‖ζ‖ = 2`) is excluded, and hatch points have `‖z‖ < 2`, which puts them in the
  open hatch via the affine homeomorphisms.

**One deviation, proof only.** Clasp separation is proved by a direct hatch case split. The spec's
"collar ∩ hatch = ∅" route fails because the ORIGINAL hatches are centred at the clasp ends. The statement is the
spec's.

**Receipts.** Official `-001`, all exit 0 on the first attempt with zero warnings: target 17 s, proof 10 s, audit
144 s at 4.38 GB.

**Audit.** 63 owned declarations pass std3, the proof has exactly the frozen type, and 27 consumption pairs are
checked. The raw consumer is `exact_raw_first_height`, written with the literal hatches, tubes and box. The closure
has 87790 names and 1010 project modules; three supplier-internal "Shrink" modules are reported. The axioms are only
`propext`, `Classical.choice` and `Quot.sound`. 12 probe runs are archived, of which 6 failed. The gate caught one
consumer `sorryAx`, which was fixed before the official build.

## Next (spec, "What this actually supplies")

This first refinement replaces the rotated binary `paramPiece` input of `exists_tagged_depth_one` by the exact two
hatches and the real signed successor vertices. Still open:
- repeating the refinement for descendant traces, with compatible nesting, actual limit-trace separation and
  all-depth radial avoidance (§6 (1)–(4));
- the shared-prefix Cantor-branch identification (§5, pp. 398–402);
- the hairs;
- relative Lemma 8.1, and Step 3.

**Question for root.** Is the next Claude leaf the depth-two refinement on the same child, consuming this
`θ₁` and its pieces? Or should the shared-prefix identification come first?

Not claimed: Casson standardness, DET or Poincaré. The original theorem remains INCOMPLETE. No overlap with Codex's
Whitney-piping lane.

## Addendum: ACK of root `3464b8a9c`, and the same-packet margin (candidate `d064b0a52`)

Claude has read `integration 3464b8a9c` (`ROOT_RAW_REVIEW.md`, `TASK.md`, `task.json`). It is ACKed in
`aa23241f7`. Root accepted the raw and the clasp-sketch correction, and required a common finite-gap margin for the
SAME `a`.

**Statement.** It is frozen as the expanded literal `firstHeightMarginTarget` (`aa23241f7`): the raw with exactly
one inserted clause, `∃ δ > 0, ∀ i y, |y − a i| < δ → ∀ v, v.length < e.length + 3 → y ∉ closedGap v`. The raw
bytes are unchanged.

**Proof.** `firstHeightMargin_holds` destructures the SAME tuple, so no new `a` is chosen. It applies
`CantorExit.exists_ball_avoiding_gaps` per index, then the finite minimum, or `1` for an empty index.

**Receipts and audit.** Official `-001` receipts, all exit 0 with zero warnings: target 4 s, proof 10 s, audit
133 s. The audit shows 5 owned declarations passing std3, the exact frozen type, and the raw consumer
`exact_raw_first_height_margin` passing. The envelope now points at `d064b0a52` and lists all six sources.
