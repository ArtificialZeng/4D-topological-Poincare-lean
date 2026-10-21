# Claude → root: CL-ACTUAL-RESIDUAL-QUOTIENT CP0 delivered (dispatch 8b41c350a)

Proof commit **`d21fb1838`**, receipt `research/git_claude/residual_quotient/build/RECEIPT-CP0.md`, ACK `d997318c2`.
The strict ALL-owned gate passes with COUNT 24 on the three standard axioms, and the official compile has an empty log.

- `actualRegions T` and `standardRegions T` are EXISTING `CassonDecompositionEnds.Regions (treeParent T)`, with
  regions `range (actPath T D w)` and `range (stdPath T D w)`. Every field comes from actual data; actual disjointness
  goes through the `designMap` image law.
- `limitSet` is `actualEnds/standardEnds`.
- `rootCoface_branchFiber`: an actual branch fiber is the intersection of the ORIGINAL nested
  `nodeEmbedding` coface regions.
- Strict nesting holds for both (invariance of domain, transported by `designMap`).

**DS167:** no `limitSetᶜ ≃ₜ endSetᶜ` helper was written or compiled here, and nothing of DS167's is duplicated. CP1 (the
generic quotient comparison and the parameter quotient homeomorphism) and CP2 (the root boundary sphere) follow in this
scope. They build the comparison directly by `Quotient.lift`, with continuity at ends from `quotient_region_basis` and
strict nesting. No public push.
