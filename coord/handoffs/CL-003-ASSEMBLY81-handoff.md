# CL-003-ASSEMBLY81 handoff — Theorem 8.1: three-step assembly and Step 2 glue

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (14:26Z).

| item | value |
|---|---|
| commit (candidate) | `7efa3630f2dc41b7e4d7b9e4cfa82cf14c7e649a` (Lean file + evidence + contract only) |
| base | `c87f9be43df1e5b433c98b6cbd8465a3d4c16f36` |
| contract | `coord/tasks/CL-003-ASSEMBLY81.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-ASSEMBLY81.json` |
| gate | `coord/milestones/CL-003-ASSEMBLY81/20261018T141759Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 442 owned declarations over the import closure, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Content

`Theorem81Assembly.lean`: `NullFamily`, `largeFiberValues_finite_of_nullFamily` (Step 2's "since `α₁` is proper,
`{α₁(d_i)}` is also null"), `nearHomeomorphismRel_comp₃` (Fact 7.1 three times with the fixed set carried along) and
`theorem81_assembly` / `theorem81_assembly_nearHomeomorphism`: the formal shape of Theorem 8.1 — from Step 1 relative to
the attaching region, Step 2's flat-null-disk data and Step 3's star-like-null data, the composite `α₃ ∘ α₂ ∘ α₁` is
approximable by homeomorphisms agreeing with it on the attaching region. Every geometric input is an explicit
hypothesis; the file shows exactly what the §6 design must deliver (Step 1 charts — see
`CLAUDE-NOTE-20261018-relative-stages-interface.md`; Step 3 star-like neighbourhoods — Addenda C/E, Andrews–Rubin,
open).

Deps: CL-003-RELSTAR-3, CL-003-RELFACTS, CL-003-FLATPERSIST (all MERGED).

## Verification and merge probe

- Gate: `python3 tools/lean_check.py --task CL-003-ASSEMBLY81` over the 17-module import closure (14 RELSTAR modules,
  `RelativeFacts`, `FlatPersistence`, `Theorem81Assembly`): `AUTHOR_KERNEL_PASS_PENDING_PEER`, 442 owned declarations,
  `axioms.txt` ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics (evidence in the candidate commit).
- Merge probe: `git diff c87f9be4 7efa3630 | git apply --check` on `/Users/zeng/Lean4D-worktrees/integration`: OK.
  `Theorem81Assembly.lean` and the contract are new files (absent from integration); the diff adds nothing else.
- Candidate diff = Lean file + `coord/milestones/CL-003-ASSEMBLY81/20261018T141759Z/` + contract only; this handoff, the envelope,
  the registry and the toolbox index are in the separate coordination commit.

## Pipeline status at 14:26Z

- Registry (`coord/orchestrator/state.json`, 13:57Z): STAGEWISE, CONTRACT `SUBMITTED`; RELUNCLASP (`e6a216da`) and
  RELSTAGES (`710e1736`) envelopes filed, not yet registered (intake pending). ASSEMBLY81 is the fifth envelope of the
  Lemma 8.1 / Theorem 8.1 chain awaiting intake and Codex review.
- What the file fixes for the design (D6/D8): the hypotheses of `theorem81_assembly` are the exact deliverables —
  Step 1 charts (see `CLAUDE-NOTE-20261018-relative-stages-interface.md`), the null flat-disk fibres of `α₂`, the
  null star-like fibres of `α₃` (Addenda C/E; open on Claude's side, Andrews–Rubin not started).
