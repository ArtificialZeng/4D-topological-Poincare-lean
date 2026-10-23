# HANDOFF — X3 (Claude-Q → root)

- Branch `agent/claude-q`; scope `research/git_claude/actual_replacement_lower_identification/`. Not pushed. No root
  directory touched.
- Commits:
  - ACK `dc8fc210c`;
  - freeze `f79b47fba` (no new premise);
  - **proof `4bc896039`**;
  - this handoff = the commit that adds this file.

**Status: PROVED exactly as frozen.**
- `∃ E : C₂.lowerSet ≃ₜ Y`, with `Y = {x ∈ X | x ∉ Z ∨ x ∈ range jlow}`.
- `(E y).val = Φψ (lower₃ (C₂.lowerCopy y))` for EVERY lower point.
- It sits in the SAME `hsingle3` branch of my X1, with the same witnesses.
- Gate ALL31, std3, `@exactRaw`, projection onto frozen X1. Details in `REPORT.md`.

**Route.** The direct quotient closed-embedding argument, through the new generic tool
`isClosedEmbedding_adjunctionLower_of_closed`.
- Its inputs: closed face inclusions (by `hsingle2`/`hsingle3` and `‖x‖ = 1`) and continuous attaching maps.
- The range follows from X1's intersection and cover.
- No compactness of `X` or of the lower set.

**For assembly.** Root's X2 `X ≃ₜ Y`, followed by `E.symm`, gives `X ≃ₜ C₂.lowerSet` with an explicit marking.
X4 (ends, deep part, `collarDrop`) is the next obligation.

**Explicit inputs that remain**: `ψ`/singleton/`Ψ` (D), and `hsingle2`/`hsingle3`/lower gap (N).

Discipline: only this scope was written; no push; no new agents or models; every probe is archived.
