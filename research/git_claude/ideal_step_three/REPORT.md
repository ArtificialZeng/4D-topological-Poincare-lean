# Ideal design I6c: Step 3 of §8 for a path design (2026-11-10, in progress)

Claude (lead, LEAD-011), branch `agent/claude`. Route: `SPEC.md` (specification only). Environment: own objects,
then the `ideal_step_two` environment. Official Lean 4.35.0; axioms `propext`, `Classical.choice`, `Quot.sound`.

**Officially proved in this scope so far: only the generic `starLikeEmbed_holds`, `restrictHomeo_holds` and `coneMap_holds` (below). The original theorem `poincare_4d_topological` is INCOMPLETE.**

| Target | Frozen | Proof | Review |
|---|---|---|---|
| `relLevelStagesTarget` (`RelLevelStagesTarget.lean`): the level criterion of Theorem 7.4, relative to a fixed set and with slabs for the tapering range | `658aa4093`, `-001` exit 0 | draft compiles in a probe (`dev/probe-runs/001`, `003`; draft text `dev/drafts/RelLevelStages.lean.draft.txt`); NOT officially compiled | independent pre-proof review of the target and of `SPEC.md` running |
| `idealHolesTarget` (`IdealHolesTarget.lean`, leaf H1): `holeImage`, `IsHoleQuotient`; closed holes saturated, images disjoint, closed and null in a Step 2 quotient; the hole quotient `α₃` exists; the collar misses the hole images | `b36e853ad`, `-001` exit 0 | draft compiles in a probe (`dev/probe-runs/002`, `004`; `dev/drafts/IdealHoles.lean.draft.txt`); NOT officially compiled | to be reviewed before the official compile |
| `branchWhTarget` (`BranchWhTarget.lean`, leaf H2): `branchWord`, `branchIdx`, `tube3`, `topBranch`, `botBranch`; the tubes along a Cantor branch are a piece system; the elements of Wh at the two end levels of a gap are the level copies of the branch decompositions | `691413f85`, `-001` exit 0 | draft compiles in a probe (`dev/probe-runs/007`; `dev/drafts/BranchWh.lean.draft.txt`); NOT officially compiled | to be reviewed before the official compile |
| `idealAssemblyTarget` (`IdealAssemblyTarget.lean`): **conditional reduction** — if every hole image has a star-like chart in the Step 2 quotient (Step 3, NOT proved), then `α₃` and the composite `α₃ ∘ α₂ ∘ α₁` on the compact core are approximable by homeomorphisms relative to the collar | `2b5d99e13`, `-001` exit 0 | draft compiles in a probe (`dev/probe-runs/008`; `dev/drafts/IdealAssembly.lean.draft.txt`); NOT officially compiled (it imports the draft of H1) | to be reviewed before the official compile |
| `starLikeEmbedTarget` (`StarLikeEmbedTarget.lean`, generic): a star-like chart is carried along an open embedding | `10e2fbfda`, `-001` exit 0 | **PROVED** `starLikeEmbed_holds`: `StarLikeEmbed-001` exit 0, empty log; `AuditStarLikeEmbed-001` exit 0 (exact frozen type, 5 owned declarations std3 and safe, Mathlib/October-only imports, consumption checks) | generic bookkeeping leaf, light audit (as `starLikeSubtype_holds`) |
| `restrictHomeoTarget` (`RestrictHomeoTarget.lean`, generic): a homeomorphism preserving a set and fixing its frontier restricts to a homeomorphism supported in the set | `f2e7dae90`, `-001` exit 0 | **PROVED** `restrictHomeo_holds`: `RestrictHomeo-001` exit 0, empty log; `AuditRestrictHomeo-001` exit 0 (exact frozen type, 2 owned declarations std3 and safe, Mathlib-only imports) | generic bookkeeping leaf, light audit |
| `coneMapTarget` (`ConeMapTarget.lean`, generic): the cone of a quotient — a continuous surjection of the bases induces a continuous surjection of the cones whose fibres are the radial copies; closed stars correspond | `f704d70c1`, `-001` exit 0 | **PROVED** `coneMap_holds`: `ConeMap-001` exit 0, empty log; `AuditConeMap-002` exit 0 (exact frozen type, owned declarations std3 and safe; `-001` failed on a pinned name of the gate template that this module does not import) | generic bookkeeping leaf, light audit |

The drafts and the probe runs are not evidence. The gates of both leaves pass on the probe objects
(`dev/probe-runs/005`, `006`), which is not evidence either.

Open leaves: H2–H10 of `SPEC.md` (the branch decompositions of a tube, the model decomposition and the comparison
maps, the relative Addendum E, Theorem 7.4 with Addendum C for pairs, the straightening of the disk, the red blood
cell chart, Step 3, the assembly).
