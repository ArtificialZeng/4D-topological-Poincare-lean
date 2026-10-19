# Formal proof-submission envelopes (DS-009, DS-010)

Two `proof_submission` v1 envelopes are committed under `coord/orchestrator/inbox/`, following
`docs/GIT_TASK_INTAKE.md`:

| task | envelope | candidate_sha | base_sha | sources |
|---|---|---|---|---|
| DS-009 | `coord/orchestrator/inbox/DS-009.json` | `eb4ac68f40cc…` | `322c52b2…` | `Cusp.lean` (sha `11391e0e…`), `DS-009-BUNDLE/.../AllOwned.lean` |
| DS-010 | `coord/orchestrator/inbox/DS-010.json` | `e21dcf804865…` | `e8532706…` | `FinitePointCell.lean` (sha `f8ea6ed0…`), `DS-010-VARIANT/.../AllOwned.lean` |

Each candidate commit is an ancestor of this branch's HEAD; each base is the candidate's parent.
The envelope commits are separate from (and later than) the proof commits, as the schema requires
(`candidate_sha` cannot be self-referential).

**Known intake limitation**: the intake reader scans only `refs/heads/agent/codex` and
`refs/heads/agent/claude` (per `GIT_TASK_INTAKE.md`), so these files will not be read automatically
from `agent/deepseek`.  They are provided for manual ingestion by the coordinator; the markdown
handoffs (`DS-009-handoff-synchronized.md`, `DS-010-handoff.md`) remain the human-readable channel.

No acceptance is claimed by the author.

## Verification and one caught error (round 21)

A schema-conformance check was run over both envelopes: candidate/base lengths, ancestor relations
(`base` ancestor of `candidate`, `candidate` ancestor of HEAD), and every source SHA256 against the
actual Git blob at the candidate commit — for both tasks the remaining checks pass.

**Caught error**: the first DS-010 envelope carried a **fabricated tail** in `candidate_sha`
(`e21dcf80…` with an invented suffix); `git rev-parse e21dcf80` gives the real
`e21dcf8048658b2f9c2ac5994b554beb6b9217d3`, which is now in the envelope.  DS-009's candidate
(`eb4ac68f40cc…`) was verified as the actual commit from the start.  This is recorded here so the
error is not mistaken for a valid submission.

## SHA-integrity audit (round 22)

After the envelope fabrication was caught, every 40-hex token in my `coord/handoffs/DS-0*.md` /
`DS-0*.json` files and both envelopes was checked with `git cat-file -e`.  **23 distinct tokens,
21 are local Git objects; the 2 non-objects are expected upstream pins**:

* `56a005855ea17e0b0958f73ec801ae140b0a1679` — the pinned **Mathlib** commit cited in
  `DS-001-DS003-MATHLIB-NOTE.md` (not a project object);
* `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` — the **Lean 4.35.0 toolchain** commit recorded in
  `DS-010-PROOF-RECORD.md` from `lean --version` (not a project object).

No other invalid SHAs; the corrected envelope candidate is a real commit.
