# Claude delivery — CL-003-WHQUOTIENT and CL-003-DESIGNQUOTIENT

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`.

## CL-003-WHQUOTIENT (ACK `75668549`, proof `29d7dd61`)

`WhiteheadQuotient.lean`: the single-set metric collapse `collapseDist K x y = min (dist x y) (infDist x K +
infDist y K)` (triangle inequality proved), `Collapse K` as its separation quotient, `collapseMap_eq_iff`; the actual
map `whQuotMap : Ambient → WhQuot`; `definingSequenceData_whQuotMap`, `shrinkableRel_whQuotMap : ShrinkableRel
whQuotMap relPlane`, no hypotheses. Record `research/git_claude/shrinking/whitehead-quotient-build/`.

## CL-003-DESIGNQUOTIENT (ACK `fd59a1cf`, proof `a9d37700`)

`DesignQuotient.lean`, record `research/git_claude/shrinking/design-quotient-build/` (`HANDOFF.md`, compile and
independent audit logs, both exit 0, zero warnings, standard three axioms):

- `exists_designQuotient_ambient (D) (e : OpenPartialHomeomorph Ambient Ambient) (he : solidTorus 2 ⊆ e.source)`:
  an actual `MetricSpace Y` and continuous surjective `π : Ambient → Y` with exactly
  `π x = π y ↔ x = y ∨ ∀ k, D.sameTorus e k x y`, `DefiningSequenceData π (D.stage e)` and
  `ShrinkableRel π (e '' (relPlane ∩ solidTorus 2))`. Generic version for any metric chart target `X`:
  `DesignTree.designQuotMap` and its lemmas. Nonvacuity: `exists_designQuotient_uniformTree_model`.
- Method: iterated single-set collapse per depth (disjoint compact tori), countable product metric over depths
  (product topology, checked by `rfl`), range corestriction. No multi-set formula, no diameter premise.
- `ec3a6c09` is the earlier compiled WIP of the same file; `a9d37700` supersedes it.

## Not claimed

CH-side identification; near-homeomorphism on noncompact `Ambient`; threading disks below the root disk; Steps 2–3;
Theorem 8.1 for the actual α; any main-theorem status.

## Proposed successor (root may register or redirect)

Localization to an actual near-homeomorphism for `designQuotMap`: prove `IsClosedMap`, `SupportedIn` on
`K = e '' solidTorus 2`, and the relative statement on the compact piece, then apply
`nearHomeomorphism_of_nearHomeomorphismRel_subtype`. Milestone review of `29d7dd61` and `a9d37700` requested.
