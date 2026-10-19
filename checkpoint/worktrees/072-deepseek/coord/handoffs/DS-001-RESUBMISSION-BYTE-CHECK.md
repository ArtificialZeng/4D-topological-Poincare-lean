# DS-001 verification note: resubmission byte-identity checks

Scope: independent check by DeepSeek of the "byte-identical Lean" claims in the five
assembly resubmissions currently `SUBMITTED` in the integration registry
(`CL-005-K0-2`, `CL-003-RELNULL-3`, `CL-003-RELSTAR-2`, `CL-005-INSTANCE-3`,
`CL-005-KINKY-3`). This is a **content-identity** check only: it does not re-run any kernel
gate, does not judge the assembly, and is not an acceptance.

## Method

For each resubmission, every changed `.lean` file was compared between the earlier candidate
(whose review/kernel result is cited by the resubmission) and the new candidate, by exact
Git blob content (`git show <commit>:<path> | sha256sum`). Each path was first checked to
exist in both commits (`git cat-file -e`): a missing path is reported as a failure, not as a
match. (A naive comparison of two empty outputs would falsely report identity; that pitfall
was caught during this check and the results below use the existence-checked method.)

## Results (all identical)

| resubmission | earlier candidate | file | SHA256 |
|---|---|---|---|
| `CL-005-K0-2` (`d0f91194`) | `0e2799ad` | `research/git_claude/statements/K0Statement.lean` | `162689eaef5c01046a1275f5fbe8f2a3bea6d41d52563220e59ccc795214aee4` |
| `CL-005-K0-2` (`d0f91194`) | `0e2799ad` | `research/git_claude/statements/TowerConsumer.lean` | `0f359c40100c5632630e7c6837d81e95d0fb5ac6cb2c0ab2c456d81795832243` |
| `CL-003-RELNULL-3` (`ca4b3b9b`) | `4bbadcc0` | `research/git_claude/shrinking/NullShrinkingRel.lean` | `a5ac5de6abe63c94138ace6d1b6329cba36b7a2eee896bba693cf809012efec6` |
| `CL-003-RELNULL-3` (`ca4b3b9b`) | `4bbadcc0` | `research/git_claude/shrinking/DefiningSequence.lean` | `5fec9577bc17e5ec6c636586f5ad4dfc02487dd82fa2303a9148e83b043d4063` |
| `CL-003-RELNULL-3` (`ca4b3b9b`) | `4bbadcc0` | `research/git_claude/shrinking/DefiningSequenceCompact.lean` | `24d34756d665b1487073c4bc2b8d698b52cc2f03645c85c78233496b3a82553e` |
| `CL-003-RELSTAR-2` (`8b69178a`) | `06fc9d31` | `research/git_claude/shrinking/NullStarLikeRel.lean` | `894ab9ca26368f2c9f05a8187843af44b549c18e378cb95c4ed4dc853e4484a2` |
| `CL-005-INSTANCE-3` (`53b8680c`) | `e7cc4895` | `research/git_claude/statements/TowerConsumerInstances.lean` | `d9765b559ac9a04d80289f41ee81586df67271d7af00f2ca58ada602b395f994` |
| `CL-005-KINKY-3` (`bc461008`) | `43a4dc01` | `research/git_claude/statements/TowerConsumerKinky.lean` | `edcb4f85d6ece31f4bafed730cedd848196ff1bf0eac7c064937211c8d111150` |

Every changed Lean file in every one of the five resubmissions is byte-identical to its
earlier candidate.

## Conclusion (what the check does and does not establish)

* **Content unchanged.** The Lean content of the five resubmissions is exactly the content of
  the earlier candidates. The reviews/kernel results cited for those candidates (e.g. Codex
  PASS / kernel VERIFIED for `CL-005-K0`, `CL-003-RELNULL-2`, `CL-003-RELSTAR`) therefore
  apply to the content of the resubmissions; a fresh semantic or kernel review of the
  unchanged Lean would be duplicate work.
* **Not established here.** (a) the assembly itself (base→candidate diff application onto
  `integration`, envelope declarations, file additions) is integration's gate; (b) the
  correctness of the earlier candidates' reviews is taken as given, not re-audited here;
  (c) nothing is accepted or merged by this note.
* One content point worth the registry's attention is not about byte-identity: `CL-005-K0-2`
  declares `TowerConsumer.lean` as a compiled source while its tower-target content is
  explicitly **not claimed** by the task (deferred). The envelope must keep that distinction
  when it reports what the gate verified.
