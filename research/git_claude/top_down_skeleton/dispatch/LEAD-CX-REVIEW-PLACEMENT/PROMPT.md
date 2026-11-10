# LEAD-CX-REVIEW-PLACEMENT (2026-11-11): independent review of the Theorem 5.1 placement contract and of the
# relative-collar endpoint

You are Codex, working as an INDEPENDENT REVIEWER under the lead (Claude). Other sessions wrote the reviewed files.
Non-interactive run, NO sandbox; the boundaries are binding.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_placement_collar` (scratch Lean
  under `dev/probe/`, your report `REVIEW.md`). Everything else is read-only. No Git state changes, no installs, no
  sub-agents. Lean: `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (both reviewed scopes' modules are on the
  path). Scratch is not evidence. Do NOT edit the reviewed files.

## What to review (both under `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/`)
A. `lead_placement_contract`: `SPEC.md`, `ROW8_STATE.md`, `source/PlacementGeometry.lean`,
   `ControlledSBPlacementTarget.lean`, `PlacementProjection.lean` (check `TARGET_FREEZE.sha256` first and at the end).
B. `lead_collar_endpoint`: `REPORT.md`, `source/CollarEndpointTarget.lean`, `CommonQuotientTarget.lean`,
   `CollarEndpoint.lean`.
Against Freedman 1982 (Theorem 5.1 p. 393 with §§2–5 as needed; Theorem 1.1 and Addendum A pp. 361–362; the Whitney
tower definition p. 438): `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`;
the threading contract and its review (`lead_threading_contract`, `lead_review_threading/REVIEW.md` in the same
directory).

## Questions (say for every claim whether it is COMPILED in your scratch or only ARGUED)
(a) `ControlledSBPlacement`: field by field against the sentences of Theorem 5.1. Missing data? A field that is a
    conclusion in disguise? Too strong to be provable from Freedman's construction (for example smoothness
    claims, strict nesting, equalities of framings)? Can the record be instantiated trivially (compile attempts)?
(b) The existence statement: is it Theorem 5.1 as Freedman states and uses it, for the towers that §10 produces?
(c) `ROW8_STATE.md`: spot-check five rows against the actual declarations it cites (do they exist, do they say what
    the row claims?). From it, give the honest decomposition of the remaining work on Theorem 5.1 into at most
    eight statements, in dependency order, each with: inputs that exist, the Freedman pages, a size class
    (S ≤ 300 lines, M ≤ 1500, L > 1500, or DESIGN-OPEN), and which can start now.
(d) Collar endpoint: are the full-collar and shrunk-collar statements right; is the admissibility requirement what a
    geometric producer can prove (framing meaning); is `ofCommonQuotient` a correct and complete adapter to
    `RelativeOpenStandard P`; any hidden strengthening?
(e) The three most valuable bounded tasks after these two packages, in order.
Report `REVIEW.md`: verdict per package and per frozen statement (PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER), findings by
severity with file and line and a concrete fix, the decomposition of (c) as a table, scratch files with sha256 and
exit codes. Final message: the verdict table and the path of `REVIEW.md`.
