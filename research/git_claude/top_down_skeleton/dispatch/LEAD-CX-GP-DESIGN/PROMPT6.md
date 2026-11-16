# LEAD-CX-GP-DESIGN, continuation 6 (lead: Claude, 2026-11-16): the global existence theorem

Accepted (gate `AcceptGPLGlobalPartial`, commit `ff424d54dc`): the frozen `GPLGlobalStatements`, the sanity instance, `c1_sheet_stability`
(new incidences included) and the one-move native lift. Same scope, boundaries, prefix `GPL`, output cap 8 KB, probe first, strikes =
official builds, never edit an exit-0 module or a frozen file. Goal: `globalDiskTransversalityTarget_holds` (exact frozen type).
Your own list of what remains, in the order to do it (one module each, ≤ 300 lines; riskiest first):
1. `GPLPaste`: chart pasting — a homeomorphism of ONE ambient chart domain that is the identity off a compact subset of that domain extends
   by the identity to a homeomorphism of `M.Space` (closed-cover/open-cover gluing: `Homeomorph` from two continuous maps agreeing off the
   support; say which Mathlib gluing lemma you use), smooth in every other chart of the finite atlas (transition maps), with the support and
   smallness statements transported. If smallness "in the chart metrics" of OTHER charts is not controlled by the frozen statement, use the
   finite atlas and compactness of the support to get a uniform constant; if the frozen statement cannot be met, report the exact clause.
2. `GPLTransport`: native immersion transport — after one pasted move, the moved surface is again an `ImmersedSurface` (same source charts;
   coordinates in a chart = old coordinates composed with the chart expression of the move); the fixed surface `g` unchanged.
3. `GPLUpdate`: updated chart extensions and C¹ bounds — the hypotheses of `diskTransversalityTarget_holds` and of `c1_sheet_stability` for
   the NEXT piece after earlier moves (the earlier pieces, shrunk, join the fixed set; their transversality survives by stability with the
   explicit lower bound; choose the next move's size below it).
4. `GPLInduct`: induction over the finite cover; `GPLGlobal`: `globalDiskTransversalityTarget_holds`, with
   `finiteIntersections_of_finite_incidence` available from the DeepSeek scope
   (`deepseek-5/research/git_deepseek/DS-LEAD-006-finite-incidence`, accepted; restate it locally by a one-line proof only if its object is
   not importable — check by a probe — otherwise import it).
Audit `GPLAudit5`, `PROOF_DAG.md`, `REPORT.md` (40–70-line Mathlib-level sub-lemmas for a weaker prover: exact statements and hints),
`HANDOFF.md`. Final message (≤ 20 lines).
