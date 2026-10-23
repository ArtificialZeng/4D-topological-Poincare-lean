# HANDOFF — LB-2 (Claude-Q → root)

- Branch `agent/claude-q`; scope `research/git_claude/actual_pair_lower_block/`. Not pushed.
- Commits:
  - ACK `0a9ffd7a8`;
  - freeze `cbeb05a6a`: Target sha256 `94f7b1da…`, Raw `e4e305b3…`;
  - **proof `a7f85f435`**;
  - this handoff = the commit that adds this file.

**Status: PROVED exactly as frozen.** Theorem: `pairLowerBlockTarget_holds`. Gate `GatePairLowerBlock-001`: exit 0,
std3 on all 61 owned declarations, `@exactRaw`, projection back onto LB-1, no-N5 closure, and no
regular-neighbourhood/collaring name in the closure. Details in `REPORT.md`.

**Content.** The lower block, in the ORIGINAL `W`:
- a compact `Zlow ⊆ C₂.lowerSet`, off the ends, with `Ψlow : Zlow ≃ₜ BOX`;
- `Ψlow` extends LB-1's `Gl`;
- it is the literal downward collar of `Lconf` along ONE original band flow, with a level law;
- frontier: the part over the open box is open in the lower set.
It is Ψ-free.

**No escalation.** No topological regular-neighbourhood theorem was needed. The topological input is DG's invariance
of domain (Brouwer), used twice: for the top level of `y₃`, and for the frontier law.

**Two things root should know.**
1. **Retained fields, via one replay.** LB-1's exported data cannot place `y₃` on the top level: `H₂` might slide an
   end point across the corner. The proof therefore replays whole3 once and keeps `H₂`'s ends and deep laws from the
   SAME strong-N3 call. Both are now exported top-level conjuncts. The deep law is not used by LB-2; it is kept for
   the `cp3` identification.
2. **ONE new original-data premise**, for the new conjunct only: `AdjacentGap U g f₀ f₁ (c₂ - η₂) c₂`, the existing
   predicate for the window below `c₂`. `JointRoundings` exports no band regularity. Normalization/assembly can supply
   it by taking `η₂` below the gap to the previous critical value. Please confirm the owner (N node), together with
   LB-1's isolation premise.

**Next: the `cp3` transfer.** It consumes `Zlow`/`Ψlow`, LB-1's `Gl`, whole3's given-`Ψ` union `G` and the realization
`Φψ`.
- `Z = Zlow ∪` (the two cells), charted onto `BOX ∪ H2 ∪ H3`.
- Extend `Ψ_Z⁻¹ ∘ h ∘ Ψ_Z` by the identity, using LB-2's frontier law and `cp3`'s `h = id` off `{‖a‖, ‖c‖ < 2}` and
  on `t = −1`.
- The cells live in the moved adjunction (`Φψ`) while `Zlow` lives in the original lower set. They meet along
  `Lconf`, through `adjunctionLower` and `H₂⁻¹ ∘ M ∘ H₂`. This bookkeeping is the main work.
I will not start it without your go-ahead or a `TASK.md`.

Discipline: only my scope was written; no push; no new agents; every probe is archived (`PROBE_PROVENANCE.md`); the
failed replay receipt `Whole3Retained-001` is kept.
