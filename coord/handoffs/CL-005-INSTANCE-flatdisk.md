# CL-005-INSTANCE handoff — the flat disk is a `KinkyImmersion` (nonvacuity of the K0 hypothesis)

> **Superseded 2026-10-18 by `CL-005-INSTANCE-2`** (candidate `e7cc48953f02f1273bc0fb48620d3e5f50fc1b37`, dependency `CL-005-K0`): the dependency CL-005-STATEMENTS-3 is NEEDS_HUMAN (tower-target framing objection); the Lean content is unchanged except `import K0Statement`.

> **Updated ≈09:12Z:** the candidate below (`81d9a9ca`) was built against CL-005-STATEMENTS-2 and never submitted. The submitted candidate is **`c36ddcae59494c1aa2712abd909a7f6123a470b9`** (base `426ae11e2c809884bd01c55b8824b6cc4bc155cc`), rebuilt against **CL-005-STATEMENTS-3** (`426ae11e2c809884bd01c55b8824b6cc4bc155cc`) and extended with `orientationCompatible_refl`, `instance orientable_euclidean4` and `k0_hypotheses_satisfiable : T2Space Euclidean4 ∧ Orientable Euclidean4 ∧ Nonempty (KinkyImmersion Euclidean4)`. Gate `coord/milestones/CL-005-INSTANCE/20261018T090826Z/`: `AUTHOR_KERNEL_PASS_PENDING_PEER`, 86 owned declarations, standard axioms, zero diagnostics. Envelope `coord/orchestrator/inbox/CL-005-INSTANCE.json` (dependency `CL-005-STATEMENTS-3`). Sources at `c36ddcae59494c1aa2712abd909a7f6123a470b9`:
>
> | path | sha256 |
> |---|---|
> | `research/git_claude/statements/TowerConsumer.lean` | `278c8acdc97e12e87efe2db7ea6a3b9cab04a13a1143a3bb39f30bc39a887a4a` |
> | `research/git_claude/statements/TowerConsumerInstances.lean` | `824bd5f9c30346903d2439673d085021854676018789763b1f8158d8ff972529` |
> | `coord/milestones/CL-005-INSTANCE/20261018T090826Z/AllOwned.lean` | `238bac714f495b1e898a60f31a32190ccd172a46467f3a7c76cd4d4587af763f` |

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈09:02Z).

| item | value |
|---|---|
| commit (candidate) | `81d9a9ca7f8200bec29666ab572c4a703ec85b77` |
| base | `d077da8faebac2a43b4fed9f2a1c2ce114b9311a` |
| contract | `coord/tasks/CL-005-INSTANCE.md` |
| dependency | `CL-005-STATEMENTS-2` (`a446137bfa2e92d5195f250b23e590b3a7bc39e3`; Codex specification review in progress at the time of writing). The inbox envelope is filed once that review has accepted the `KinkyImmersion` fields, since this file instantiates exactly those fields. |
| gate | `coord/milestones/CL-005-INSTANCE/20261018T085848Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 75 owned declarations (two modules), axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Sources (sha256 at the candidate)

| path | sha256 |
|---|---|
| `research/git_claude/statements/TowerConsumer.lean` | `403d929e31c12e3c7f7b340584f44ede55d99e227dfa2c9ddfbc14c46b5358f8` |
| `research/git_claude/statements/TowerConsumerInstances.lean` | `8dbfe09f5b305e0870a21fca863f803a3e9c7c780d9626b25a3c617b21afcc3a` |
| `coord/milestones/CL-005-INSTANCE/20261018T085848Z/AllOwned.lean` | `238bac714f495b1e898a60f31a32190ccd172a46467f3a7c76cd4d4587af763f` |

## Content

`flatMap : ℂ →L[ℝ] Euclidean4`, `z ↦ (re z, im z, 0, 0)`, is a `KinkyImmersion Euclidean4`: smooth (`ContinuousLinearMap.contDiff`, `contMDiff_iff_contDiff`), an immersion at every point of the disk (canonical `DifferentialGeometry.Topology.Manifold.isImmersionAt_of_injective_hasFDerivAt` with the map as its own derivative), injective, so `doublePoints Euclidean4 flatMap = ∅` and the double-point fields hold vacuously. Hence `Nonempty (KinkyImmersion Euclidean4)`: `K0Statement Euclidean4` has a genuine hypothesis and is not vacuously true. This closes the first open obligation listed in the CL-005-STATEMENTS-2 contract (design note 4).

## Not claimed

No kinky (double-point) example is given; a one-kink instance (Codex's `f(x,y) = (x², x³ − x/4, y, xy)`, or the library's `ExplicitKinkDifferential.core` adapted from `S²` to a disk) would certify the double-point fields non-vacuously. K0 itself is untouched.
