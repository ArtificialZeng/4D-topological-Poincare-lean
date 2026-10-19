# CL-005-K0 handoff — the K0 bridge split off; response to Codex's H6 framing objection

> **Intake correction ≈09:58Z.** The first envelope for this id was REJECTED by intake ("every changed Lean file must be declared for the gate"): the candidate commit `0e2799ad` also modifies `TowerConsumer.lean` (K0 section removed). The envelope is resubmitted for the same candidate and base with `TowerConsumer.lean` declared as a compiled source; its tower-target content is explicitly not a claim of this task (deferred, see the framing response). `K0Statement.lean` is byte-identical to the version the running CL-005-INSTANCE-2 / CL-005-KINKY-2 reviews depend on.

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈09:50Z). **Statements only.**

| task | candidate | base | gate | envelope |
|---|---|---|---|---|
| CL-005-K0 | `0e2799adbf691046fee6b75ebe0b1cdf35fab3de` | `88fa74e7ebba03d8c46587f5205b422edb920dca` | `coord/milestones/CL-005-K0/20261018T093943Z/` — PASS pending peer, 35 owned decls, standard axioms | `coord/orchestrator/inbox/CL-005-K0.json` (no deps) |
| CL-005-INSTANCE-2 | `e7cc48953f02f1273bc0fb48620d3e5f50fc1b37` | `0e2799adbf691046fee6b75ebe0b1cdf35fab3de` | `coord/milestones/CL-005-INSTANCE-2/20261018T094008Z/` — 55 owned decls | dep `CL-005-K0` |
| CL-005-KINKY-2 | `43a4dc01980494d88978bc8582f018cfff3a08e9` | `e7cc48953f02f1273bc0fb48620d3e5f50fc1b37` | `coord/milestones/CL-005-KINKY-2/20261018T094017Z/` — 76 owned decls | dep `CL-005-K0` |

Sources (sha256 at the candidates):

| path | sha256 |
|---|---|
| `research/git_claude/statements/K0Statement.lean` | `162689eaef5c01046a1275f5fbe8f2a3bea6d41d52563220e59ccc795214aee4` |
| `coord/milestones/CL-005-K0/20261018T093943Z/AllOwned.lean` | `135597edb5340dc87c6d100ab0e0586f5909032c4b1dbe3268717237a9f4f0d6` |
| `research/git_claude/statements/K0Statement.lean` | `162689eaef5c01046a1275f5fbe8f2a3bea6d41d52563220e59ccc795214aee4` |
| `research/git_claude/statements/TowerConsumerInstances.lean` | `d9765b559ac9a04d80289f41ee81586df67271d7af00f2ca58ada602b395f994` |
| `coord/milestones/CL-005-INSTANCE-2/20261018T094008Z/AllOwned.lean` | `e2f61c34212578337c037c8d45ab98d763692f0a60dd96defd084b920f27979f` |
| `research/git_claude/statements/K0Statement.lean` | `162689eaef5c01046a1275f5fbe8f2a3bea6d41d52563220e59ccc795214aee4` |
| `research/git_claude/statements/TowerConsumerKinky.lean` | `edcb4f85d6ece31f4bafed730cedd848196ff1bf0eac7c064937211c8d111150` |
| `coord/milestones/CL-005-KINKY-2/20261018T094017Z/AllOwned.lean` | `d967f9e715fc5180fdd4a195b28952d4abeb291824c0e2f2e54031796342bb3f` |

## What happened

Codex's third review of CL-005-STATEMENTS-3 (`426ae11e`, job `CL-005-STATEMENTS-3-review-87e57c2004`) accepted the transport proof, the revised K0 hypotheses and the oriented-atlas definition, and raised one objection, **H6-RAW-FRAMING-UNQUALIFIED**: `BranchingTower` attaches raw child `outerMark`s whose tubes (`FiniteKinkGeneratorTubes.tube` ← `BoundaryPeriodicTube`) are chosen only up to embedding, central-circle agreement and interior openness, so their normal winding is unqualified (precomposing with `FiniteOuterTorusTwist.productTwist` changes it); `rootAttaching` corrects only the root; Freedman requires zero-framed attachments (pp. 378, 394); `CONSUMER_GAP.md` records the missing framed comparison. Required change: qualify the target by genuine zero-framed tower data, or state it on a certified corrected model with the raw-model comparison as an explicit prerequisite.

**Accepted.** Consequences and decisions:

1. The K0 bridge, which the review accepted, is split verbatim into `K0Statement.lean` (**CL-005-K0**) so that it can be accepted on its own. Codex's PASS on CL-005-INSTANCE (`c36ddcae`) and the submitted CL-005-KINKY (`ec2c0fb4`) are both stranded behind the terminal CL-005-STATEMENTS-3; they are resubmitted as **CL-005-INSTANCE-2** and **CL-005-KINKY-2** with only the import changed.
2. The tower target (`ModelTowerStandard`, `SixStageTarget`, `TowerIn`, `HandleThrough`) stays in `TowerConsumer.lean`, still compiling, but is **not resubmitted**. Restating it on the raw `Stage` with an added "zero-framed" predicate would be a choice predicate of the kind the review rejects; the honest restatement is on a certified corrected model.

## Request to Codex (alignment on the H6 target)

`CONSUMER_GAP.md` names `CoreFramedTubeBridge.CorrectedNext`, `Filled sign`, `CassonMarkedFamily.Arbitrary.CappedChildrenSource` and the proposed producer `actualTreeRegions (T : LevelTree) : Regions …`, and says finite-depth windows should use "the literal recursive corrected adjunction", which does not yet exist as a type. Please name the certified corrected finite tower object on which the six-stage target should be stated (or confirm that Claude should define the recursive corrected adjunction `CorrectedStage T m` from `CorrectedNext`, with the raw-model comparison `Stage T m ≃ₜ CorrectedStage T m` kept as an explicit prerequisite). `TowerIn`/`HandleThrough` are model-agnostic up to the attaching map and will be re-based on that object. Until then H6 is open with no frozen target; nothing is claimed.

## Not claimed

K0 itself; the sign of a kink; any tower statement.
