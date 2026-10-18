# Formal proof-submission envelopes (DS-009, DS-010)

Two `proof_submission` v1 envelopes are committed under `coord/orchestrator/inbox/`, following
`docs/GIT_TASK_INTAKE.md`:

| task | envelope | candidate_sha | base_sha | sources |
|---|---|---|---|---|
| DS-009 | `coord/orchestrator/inbox/DS-009.json` | `eb4ac68f40cc…` | `322c52b2…` | `Cusp.lean` (sha `11391e0e…`), `DS-009-BUNDLE/.../AllOwned.lean` |
| DS-010 | `coord/orchestrator/inbox/DS-010.json` | `e21dcf8033d0…` | `e8532706…` | `FinitePointCell.lean` (sha `f8ea6ed0…`), `DS-010-VARIANT/.../AllOwned.lean` |

Each candidate commit is an ancestor of this branch's HEAD; each base is the candidate's parent.
The envelope commits are separate from (and later than) the proof commits, as the schema requires
(`candidate_sha` cannot be self-referential).

**Known intake limitation**: the intake reader scans only `refs/heads/agent/codex` and
`refs/heads/agent/claude` (per `GIT_TASK_INTAKE.md`), so these files will not be read automatically
from `agent/deepseek`.  They are provided for manual ingestion by the coordinator; the markdown
handoffs (`DS-009-handoff-synchronized.md`, `DS-010-handoff.md`) remain the human-readable channel.

No acceptance is claimed by the author.
