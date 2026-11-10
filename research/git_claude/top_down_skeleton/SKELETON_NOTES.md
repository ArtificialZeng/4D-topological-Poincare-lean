# Top-down skeleton for the product hypothesis: lead's notes (2026-11-10)

The draft next to this file (`SKELETON_DRAFT-20261110.md`) is the report of a read-only survey agent. This file holds
only what the lead checked, the corrections that follow, and the decisions. Nothing here is a proof.
The original theorem is INCOMPLETE.

## 1. Checked by the lead (sources read)

- `sameWBareProductOfExhaustionTarget_holds` exists and is proved:
  `claude-q/research/git_claude/proper_exhaustion_product/source/ProperExhaustionProduct.lean:140`
  (commit `10df0444e`, contained only in `agent/claude-q`).
- `actualBlockProductCore` and `poincare_of_actual_compact_block_charts_core` exist and are proved:
  `codex-4/research/git_codex/compact_block_stage_gluing/source/CompactBlockStageConsumer.lean`
  (commit `0c889a468`, contained only in `agent/codex-4`). The terminal there is conditional on
  `ActualCompactBlockCharts p U` with the endpoint's `∀ U c` binder copied unchanged.
- Neither commit is on `integration` or `agent/claude`.

## 2. Correction of the lead plan

`LEAD_PLAN-20261110.md` §4 said that no Lean theorem derives the product from named hypotheses. That survey looked
only at `integration`. Correct statement: the LAST step of Freedman §10 is formalized on two side branches (compact
block charts ⟹ compatible exhaustion homeomorphisms ⟹ product ⟹ the theorem, node H8 of the draft). Nodes H1–H7
and H9 are not formalized. Not yet checked by the lead: every `[R]` item of the draft, and the three §10 plans it
cites.

## 3. Decisions

1. The node names H0–H9 of the draft are adopted for rows 11–14 of the ledger.
2. Two steps of Freedman §10 had no ledger row: the blueprint (blocks, slabs, Specifications 0–5, pp. 443–447, node
   H2) and the Whitney towers in the middle levels (Lemmas 10.1, 10.2, Theorem 10.1, node H3). They are rows 15 and
   16 from now on, both at 0%.
3. First work on this lane (Codex CLI, task `LEAD-CX-TOPCHAIN`): H9 (a terminal that consumes a product for the
   realization's own `U`), one consolidated conditional endpoint whose single residual hypothesis is compact block
   charts for the Morse realization's `W`, then H7 (from chunk products to compact block charts, pure point-set
   topology).
4. Open design question, to settle before any definition of a compact triad is frozen: the existing Morse data use
   the proper exhaustion `g` (increasing towards both ends); Freedman's handle structures from p. 443 on are relative
   to compact triads. The draft's proposed bridge (slabs `g⁻¹[a, b]` with one end and the lower frontier as `∂⁻`) is
   unchecked.
5. The `α`-side work (row 10) continues in parallel and does not depend on this lane.
