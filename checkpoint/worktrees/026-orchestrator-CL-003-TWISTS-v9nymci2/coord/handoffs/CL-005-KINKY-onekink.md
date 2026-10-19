# CL-005-KINKY handoff — a kinky immersion with one transverse double point

> **Superseded 2026-10-18 by `CL-005-KINKY-2`** (candidate `43a4dc01980494d88978bc8582f018cfff3a08e9`, dependency `CL-005-K0`): the dependency CL-005-STATEMENTS-3 is NEEDS_HUMAN (tower-target framing objection); the Lean content is unchanged except `import K0Statement`.

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈09:40Z).

| item | value |
|---|---|
| commit (candidate) | `ec2c0fb4a3aba58c87f2871b77f7cadc9383d3d2` |
| base | `6a5e01aa7d3d799c93567b3f46dbadea2839c4e2` |
| contract | `coord/tasks/CL-005-KINKY.md` |
| dependency | `CL-005-STATEMENTS-3` (`426ae11e2c809884bd01c55b8824b6cc4bc155cc`, submitted) |
| inbox envelope | `coord/orchestrator/inbox/CL-005-KINKY.json` (`proof_submission`) |
| gate | `coord/milestones/CL-005-KINKY/20261018T093457Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 107 owned declarations (41 in `TowerConsumerKinky`), axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Sources (sha256 at the candidate)

| path | sha256 |
|---|---|
| `research/git_claude/statements/TowerConsumer.lean` | `278c8acdc97e12e87efe2db7ea6a3b9cab04a13a1143a3bb39f30bc39a887a4a` |
| `research/git_claude/statements/TowerConsumerKinky.lean` | `566852aac3ecd872f77de4e0a3988820d2c166e6c2a10de77f93888d296d52d6` |
| `coord/milestones/CL-005-KINKY/20261018T093457Z/AllOwned.lean` | `b052f26cb697e302f05f896fffde180e155146f6c9b75e0d10bdc127f459bd04` |

## Content

`kinkMap z = pairToE4 (z², z³ − z/4)` is a `KinkyImmersion Euclidean4` whose only double point is `kinkMap (1/2) = kinkMap (−1/2)`: exact fibres (`kinkPair_eq_iff`), injective derivative everywhere (`kinkMap'_injective`), transversality at the double point (`kinkMap_transverse_pos/neg`), embedded boundary, no triple points; `doublePoints_kinkyImmersion_nonempty`. Together with CL-005-INSTANCE (flat disk, `Orientable ℝ⁴`) this certifies that every field of `KinkyImmersion` and every hypothesis of `K0Statement Euclidean4` is satisfiable, and that the double-point fields are satisfiable non-vacuously. It is the holomorphic form of the example from Codex's first review of CL-005-STATEMENTS (`f(x,y) = (x², x³ − x/4, y, xy)`), confirming that example's claimed properties, with `noTriple` included.

## Technical note for reviewers

The `transverse` field is stated with `mfderiv`. The proof rewrites `mfderiv … kinkMap p.1` and `… p.2` to `kinkMap' p.1`, `kinkMap' p.2` (via `hasMFDerivAt_iff_hasFDerivAt` and `HasMFDerivAt.mfderiv`) *before* substituting `p = (1/2, −1/2)`: elaborating a `coprod` whose tangent-space codomain types mention two different concrete points makes Lean attempt to unify `kinkMap (1/2)` with `kinkMap (−1/2)` by evaluating complex-number arithmetic and exceeds the heartbeat limit.

## Not claimed

The sign of the kink; the model neighbourhood of this disk (an actual instance of K0, which would need an explicit embedding of `FiniteKinkPlumbing.Space σ` into `ℝ⁴` around the image — the library's `GlobalPlumbingCore`/`ExplicitKinkCore` modules are the natural starting point); K0 in general.
