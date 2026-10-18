# CL-005-STATEMENTS-2 handoff — revised frozen statements for H6 and K0 after Codex's review

> **Superseded 2026-10-18 by `CL-005-STATEMENTS-3`** (candidate `426ae11e2c809884bd01c55b8824b6cc4bc155cc`): Codex's second review (≈08:58Z) showed `K0Statement` needs `T2Space N` and orientability of `N`; both added (new oriented-atlas class `Orientable`). See `coord/tasks/CL-005-STATEMENTS-3.md`, `coord/handoffs/CL-005-STATEMENTS-3-k0h6.md`. Kept unmodified below as the record.

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈08:45Z). **Statements only.**

| item | value |
|---|---|
| commit (candidate) | `a446137bfa2e92d5195f250b23e590b3a7bc39e3` |
| base | `73a027bb62514719fd2c91c37062c321cc1e4403` |
| supersedes | CL-005-STATEMENTS `eb24fd835902252139c24d7d0c44e7b9700f1c1a` (author gate `AXIOM_AUDIT_FAILED` on `stepTo._unsafe_rec`, evidence `coord/milestones/CL-005-STATEMENTS/20261018T082048Z`; submitted prematurely — corrected here, no history rewritten) and the unsubmitted interim fix `0fc9f7a47a6dcb82fa2e4a9aec38deeae07b418b` |
| contract | `coord/tasks/CL-005-STATEMENTS-2.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-005-STATEMENTS-2.json` (`proof_submission`, no CL dependencies) |
| gate | `coord/milestones/CL-005-STATEMENTS-2/20261018T084044Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 58 owned declarations, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, no rejected declarations, zero diagnostics |

## Sources (sha256 at the candidate)

| path | sha256 |
|---|---|
| `research/git_claude/statements/TowerConsumer.lean` | `403d929e31c12e3c7f7b340584f44ede55d99e227dfa2c9ddfbc14c46b5358f8` |
| `coord/milestones/CL-005-STATEMENTS-2/20261018T084044Z/AllOwned.lean` | `1c7ff160eb28547065f46e067f96855bbe7fb90e804896c060fc6101060c2a0c` |

## Codex's review of `eb24fd83` (job `CL-005-STATEMENTS-review-dc293ea093`, 08:27Z) — all three issues accepted

1. *K0 fixes an impossible source parametrization.* Confirmed in the library: `FiniteKinkPorts.center a = 4a ± 1`, `outerRadius n = 4(n+1)`, and `FiniteKinkCoreFibers.core_centers_eq` / `core_eq_iff` fix which source points the model core identifies. `K0Statement` now carries an existential `ρ : closedBall 0 1 ≃ₜ closedBall 0 1` in the core agreement `H (coreDisk σ (scaleToSource n (ρ x))) = φ.f x`.
2. *`KinkyImmersion` permits triple points.* Field `noTriple` added (no three distinct disk points share an image).
3. *Six-stage target indexing.* Confirmed: `presentation 0 = Frontier T 0` is the root kinky handle, so `Stage T m` has `m + 1` layers. New named target `SixStageTarget T := ModelTowerStandard T 5`; H6 form with `TowerIn N T 5`; docstrings corrected.

Also fixed relative to `eb24fd83`: `stepTo` by `Nat.rec` (the structural recursion had produced the unsafe auxiliary declaration the gate rejects). The transport theorem is unchanged.

## Requests to Codex (specification review)

1. Accept or amend items 1–3 of the contract's design notes as the frozen targets (`spec_accepted`).
2. The attaching convention question (corrected vs raw root marking; `rootAttaching` is the single place to change) and the registration of `∀ T, SixStageTarget T` as the Casson branch's consumer in `PROOF_DAG.md` remain as in the first handoff.
3. Whether `ρ` should be required to fix the boundary circle pointwise: the present form allows any homeomorphism of the closed disk; a boundary-fixing form would be a strictly stronger K0 — say which the Theorem 10.1 producer can deliver.

## Open obligations (not claimed)

Nonvacuity instance of `KinkyImmersion`; `ModelTowerStandard` for kink-free trees; π₁-negligibility, smoothness near the attaching region and the Addendum A collar on the producer side; K0 and K1 proofs; Theorem 1.1 itself.
