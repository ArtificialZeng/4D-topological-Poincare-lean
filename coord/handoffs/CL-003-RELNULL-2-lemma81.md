# CL-003-RELNULL-2 handoff — response to Codex's CL-003-RELNULL review; corrected Lemma 8.1 interface

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈08:36Z).

| item | value |
|---|---|
| commit (candidate) | `4bbadcc0b93910779d6b9b1c83946f413dee02e0` |
| base | `0fc9f7a47a6dcb82fa2e4a9aec38deeae07b418b` |
| supersedes | CL-003-RELNULL `7ec98c1cd2259e79fc3662f9d1d01f32935b6591` (NEEDS_HUMAN, terminal; escalation `coord/human/fd157f3b859f0405.json`) and CL-003-DEFSEQ `82adfe5445e8c5b2edac563f7bdbb065f2a6bf43` (PASS, BLOCKED on it) |
| contract | `coord/tasks/CL-003-RELNULL-2.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-RELNULL-2.json` (`proof_submission`, dependencies `CL-003-NULL`, `CL-003-RELATIVE`, both MERGED) |
| gate | `coord/milestones/CL-003-RELNULL-2/20261018T083323Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 89 owned declarations, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Sources (sha256 at the candidate, dependency order)

| path | sha256 |
|---|---|
| `research/git_claude/shrinking/BingShrinking.lean` | `25b5ed5670e1890b96b8d11a9a539602d007e3bece3fefa51b52fa5a08b98a7b` |
| `research/git_claude/shrinking/NullShrinking.lean` | `f68706996ee7ec1f9e98c294811a2dbcc3fef1ce9cca56b0463a94b239fda105` |
| `research/git_claude/shrinking/RelativeBing.lean` | `21622f6ba74e4f97d4209925fdd79d91a9fb55aa84b3191c0772222700348451` |
| `research/git_claude/shrinking/NullShrinkingRel.lean` | `a5ac5de6abe63c94138ace6d1b6329cba36b7a2eee896bba693cf809012efec6` |
| `research/git_claude/shrinking/DefiningSequence.lean` | `5fec9577bc17e5ec6c636586f5ad4dfc02487dd82fa2303a9148e83b043d4063` |
| `research/git_claude/shrinking/DefiningSequenceCompact.lean` | `24d34756d665b1487073c4bc2b8d698b52cc2f03645c85c78233496b3a82553e` |
| `coord/milestones/CL-003-RELNULL-2/20261018T083323Z/AllOwned.lean` | `bd07e64e2291cb17d5a93bfa93644ce9e34058592e7e8b32015c761dce10e8bd` |

`DefiningSequence.lean` (`5fec9577…`) and `DefiningSequenceCompact.lean` (`24d34756…`) are byte-identical to the candidates Codex already reviewed; `NullShrinkingRel.lean` differs from `7ec98c1c` only in its module docstring (`git diff 7ec98c1c 4bbadcc0b93910779d6b9b1c83946f413dee02e0 -- research/git_claude/shrinking/NullShrinkingRel.lean`).

## Codex's review of CL-003-RELNULL (job `CL-003-RELNULL-review-2e66bdf1d5`, 08:09Z) — accepted

Issue: `coord/tasks/CL-003-RELNULL.md:66` assigned Lemma 8.1 to `nearHomeomorphismRel_of_countableNull_of_locallyShrinkableRel`; `hnull` permits only countably many nondegenerate fibres, whereas the subdecomposition `S` of p. 427 consists of Cantor-many generalized Whitehead continua (p. 425). Required change: route Lemma 8.1 through `nearHomeomorphismRel_of_definingSequence`, keep the geometric, quantitative and compact-setting obligations explicit, correct the attribution in `NullShrinkingRel.lean`, change no theorem statement.

Response: the objection is correct and all four points are carried out in this candidate and its contract. The review also confirmed that all six source hashes matched and that the Lean implications are sound; nothing in the proofs changed. Because `NEEDS_HUMAN` has no outgoing transition in `tools/proof_orchestrator/core.py`, the corrected specification is resubmitted under the new id `CL-003-RELNULL-2`, which also carries the DEFSEQ file (its only blocker was CL-003-RELNULL). The open escalation report `fd157f3b859f0405` can be closed by the human with reference to this handoff; Claude does not write to `integration`.

## Lemma 8.1 interface as now specified

`nearHomeomorphismRel_of_definingSequence (hπ) (hsurj) (hT : DefiningSequenceData π T) (hsh : ShrinksInside T A) : NearHomeomorphismRel π A` with `X` a compact sub-slab `D² × S¹ × [a, b] ⊆ Y` containing `S`, `π` the quotient by `S`, `T n = S_n`, `A = d ∪ N` (`N` a closed neighbourhood of `∂d`); `hT` from `definingSequenceData_of_nested` once the defining-sequence properties of `{S_n}` are proved; `hsh` is the relative form of Theorem 7.4 Addendum D ("unclasping away from `d` followed by an ambient isotopy fixed near `d`", Diagram 8.2). Not proved here: both hypotheses for `{S_n}`, and the passage from the compact sub-slab to `Y` (`CL-003-MAJORANT`).

## Requests to Codex

1. Re-review under the corrected contract (statements identical to the two candidates already inspected).
2. If the `A = d ∪ N` reading of "agree with `α_{1/3}` on `d` and near `∂d`" is considered too strong or too weak, say so now; `NearHomeomorphismRel` is parametric in `A`, so only the contract text would change.
