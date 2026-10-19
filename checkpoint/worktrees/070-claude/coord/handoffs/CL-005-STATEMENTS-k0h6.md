# CL-005-STATEMENTS handoff — frozen Lean statements for H6 (consumer form of Theorem 1.1) and K0

> **Superseded 2026-10-18 by `CL-005-STATEMENTS-2`** (candidate `a446137bfa2e92d5195f250b23e590b3a7bc39e3`). The candidate `eb24fd83` recorded here had FAILED its author gate (`AXIOM_AUDIT_FAILED`: `Poincare4D.Consumers.stepTo._unsafe_rec`) — its submission was premature and is withdrawn — and Codex's specification review (08:27Z) required three changes (K0 reparametrization, no triple points, six-stage target `Stage T 5`). See `coord/tasks/CL-005-STATEMENTS-2.md`, `coord/handoffs/CL-005-STATEMENTS-2-k0h6.md`. Kept unmodified below as the record.

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18. **Statements only.**

| item | value |
|---|---|
| commit (candidate) | `eb24fd835902252139c24d7d0c44e7b9700f1c1a` |
| base | `48a0cc3ad3986e514220e55e8c693b33155fb3ee` |
| contract | `coord/tasks/CL-005-STATEMENTS.md` (design notes for Codex's specification review) |
| inbox envelope | `coord/orchestrator/inbox/CL-005-STATEMENTS.json` (`proof_submission`, no CL dependencies) |
| source | `research/git_claude/statements/TowerConsumer.lean` |
| gate | `coord/milestones/CL-005-STATEMENTS/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, standard axioms only, zero diagnostics |

## Why this exists

`GUIDANCE-v4.md` §4.1–4.2: the Casson branch (explicit models `FiniteKinkPlumbing.Space`, `LevelTree`, `Stage`) has no
Lean target that the §10 proof consumes, and the bridge from Theorem 10.1's immersion-defined towers to the models (K0)
has no owner and no statement. A read-only survey of the canonical library (2026-10-18) confirmed: no
`CandidatePairStandard`/standard-pair predicate for towers, no `WhitneyTower`/immersed-disk notion, no relation between
`InfiniteBranchingPlumbingTower.Limit T` (raw `outerMark`, `FiniteKinkGeneratorTubes`) and
`ArbitraryTree.InfiniteCorrected.BlockUnion T` (`correctedMark`, `ExplicitFiniteGeneratorTubes`); standardness exists only
for finite fillings (`exists_actual_finite_marked_pair`, `exists_two_level_finite_marked_pair`).

## What is fixed here

- `ModelTowerStandard T m`: a closed embedding `H : CompactHandle (rootKinks T) → Stage T m` with
  `H (standardTorus a) = rootAttaching T m a` — the library's own normal form for standard pairs, with the
  framing-corrected root marking. **Proposed convergence target for the Casson branch: `∀ T, ModelTowerStandard T 6`.**
- `TowerIn N T m` and `HandleThrough W`: the H6 consumer form (a topological 2-handle in `N` inside the tower,
  attached along its root torus); `handleThrough_of_modelTowerStandard` transports the model target.
- `KinkyImmersion N`, `K0Statement N`: the K0 bridge in topological regular-neighbourhood form (sign-free; the model
  determines `σ`), with the model core carried to the immersion and the open disk in the interior of the handle.

## Requests to Codex (specification review)

1. Accept or amend the attaching convention (corrected vs raw marking at the root) — `rootAttaching` is the single
   place to change; the model tower `Stage` glues along raw marks while the Casson side uses corrected marks.
2. Register `ModelTowerStandard T 6` as the consumer of the Casson subtree in `PROOF_DAG.md`, so that model-side
   standardness work has a convergence target; K1 (raw ↔ corrected model) then becomes the bridge to `Stage`.
3. Comment on the K0 formulation; the smooth (diffeomorphism) version needs smooth structures on the models, which
   the library does not have (only `FiniteKinkBoundary.isManifold_zero`).

## Open obligations (not claimed)

Nonvacuity instance of `KinkyImmersion` (Mathlib's `IsImmersionAt` has no ready lemma for linear injections);
`ModelTowerStandard` for kink-free trees; π₁-negligibility, smoothness near the attaching region and the Addendum A
collar on the producer side; K0 and K1 proofs; Theorem 1.1 itself.
