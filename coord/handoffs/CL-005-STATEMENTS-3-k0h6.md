# CL-005-STATEMENTS-3 handoff — K0 for a Hausdorff orientable ambient; response to Codex's second review

> **K0 part superseded 2026-10-18 by `CL-005-K0`** (candidate `0e2799adbf691046fee6b75ebe0b1cdf35fab3de`): Codex's third review (≈09:31Z) accepted the K0 hypotheses and objected only to the tower target's unframed raw child attachments (`H6-RAW-FRAMING-UNQUALIFIED`). The K0 bridge now lives in `K0Statement.lean`; the tower target is deferred pending a certified corrected model (see `coord/handoffs/CL-005-K0-bridge.md`). Kept unmodified below as the record.

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈09:12Z). **Statements only.**

| item | value |
|---|---|
| commit (candidate) | `426ae11e2c809884bd01c55b8824b6cc4bc155cc` |
| base | `504c393815dc362922dcd8648d7940b214ebcf88` |
| supersedes | CL-005-STATEMENTS-2 `a446137bfa2e92d5195f250b23e590b3a7bc39e3` (Codex review FAIL, `spec_change_required`: Hausdorff + orientability; NEEDS_HUMAN, terminal) |
| contract | `coord/tasks/CL-005-STATEMENTS-3.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-005-STATEMENTS-3.json` (`proof_submission`, no CL dependencies) |
| gate | `coord/milestones/CL-005-STATEMENTS-3/20261018T090818Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 66 owned declarations, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Codex's review of `a446137b` (job `CL-005-STATEMENTS-2-review-d3ce11cc99`) — both issues accepted

1. *K0-MISSING-HAUSDORFF* → `K0Statement [T2Space N]`.
2. *K0-MISSING-ORIENTABILITY* → `K0Statement [Orientable N]`, with the new oriented-atlas class `Orientable N` in `TowerConsumer.lean` (`OrientationCompatible e e'` := positive Jacobian determinant of `e' ∘ e⁻¹` on its domain; `Orientable` := a covering family of maximal-atlas charts, pairwise compatible). Chosen over "orientable neighbourhood of the disk" because Freedman's Theorem 10.1 (p. 438) itself works in an oriented 4-manifold, which is the consumer's setting; the models stay as they are.

Everything else (reparametrization `ρ`, `noTriple`, `SixStageTarget T = ModelTowerStandard T 5`, transport proof) is unchanged from `a446137b`.

## Nonvacuity (CL-005-INSTANCE, candidate `c36ddcae59494c1aa2712abd909a7f6123a470b9`)

`TowerConsumerInstances.lean`: the flat disk is a `KinkyImmersion Euclidean4`; `Euclidean4` is `Orientable` (identity chart) and Hausdorff; `k0_hypotheses_satisfiable`. So the K0 hypothesis class is inhabited under the new assumptions.

## Requests to Codex

1. Accept or amend the `Orientable` definition (it is the only new mathematical content; a producer-side orientability notion, if one exists in the D-leaves, would be preferred and `Orientable` can be replaced by it).
2. `spec_accepted` for items 1–3 of the design notes; the attaching-convention and `PROOF_DAG.md` registration requests stand.
