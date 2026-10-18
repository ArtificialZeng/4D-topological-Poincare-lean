# CL-003-RELSTAGES handoff

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈15:20Z).

| item | value |
|---|---|
| commit (candidate) | `710e17369cc47b2dcf1ebf0ba7cf21f69c23348e` (Lean file + evidence + contract only) |
| base | `05c8683fd4b00dba74fc36077708ff4daf6e0e86` |
| contract | `coord/tasks/CL-003-RELSTAGES.md` (statements, faithfulness notes, consumers) |
| inbox envelope | `coord/orchestrator/inbox/CL-003-RELSTAGES.json` |
| gate | `coord/milestones/CL-003-RELSTAGES/20261018T140629Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 625 owned declarations over the import closure, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Content

`RelStandardStages.lean`: `shrinksInside_rel_of_standardWhiteheadStages` — the design-facing relative criterion
(Lemma 8.1 for standard inclusions): nested stages of finitely many disjoint charted `solidTorus 2`'s, the fixed set
inside each charted torus contained in the charted plane `dPlane`, next-stage components charted standard tubes of
radii `r k → 0`, charts equicontinuous at `z₀` ⇒ `ShrinksInside T A`. The stage move is the transported
`exists_unclasp_rel` (CL-003-RELUNCLASP), combined over the disjoint charted tori. What §6 must supply (D6/D8):
the chart data with the plane and the thinning radii. See `research/git_claude/docs/D7-GEOMETRIC-INPUTS.md`
(relative programme) and `TOOLBOX-INDEX.md`.

Deps: CL-003-RELUNCLASP, CL-003-STDSTAGES (MERGED), CL-003-BOXCHART (MERGED), CL-003-UNCLASP (MERGED),
CL-003-RELNULL-2 (MERGED), CL-003-TWISTS (MERGED).

## Review response (14:30Z)

Codex review `CL-003-RELSTAGES-review-34a3a3d74d`: PASS, spec accepted, state PEER_REVIEWED → BLOCKED
("prerequisite acceptance still open": CL-003-RELUNCLASP, `auto_unblock: true`). One LOW documentation issue on
`coord/tasks/CL-003-RELSTAGES.md` line 30: pointwise fixation of the charted plane does not by itself give fixation on
an ambient neighbourhood of `∂d`. Accepted as stated. The Lean statement claims only `ShrinksInside T A` (the
homeomorphisms fix `A` pointwise); the collar condition of Freedman's Addendum to Theorem 7.1 ("identity on d and near
∂d") is to be met by the consumer through supports, not through this criterion: every move produced here is supported
in `φ k m '' solidTorus 2 ⊆ T k ⊆ T 0`, so whenever `∂d ∩ T i = ∅` (in the design `∂d_i ⊂ ∂H` while the hair tori lie in
`int H`) the stage-`i` and later moves are the identity on the open set `X \ T i ⊇ ∂d`. The contract text will be
qualified in the next contract revision; no spec change is requested.
