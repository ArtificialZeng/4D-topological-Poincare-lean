# ACK — CL-ACTUAL-RESIDUAL-QUOTIENT (root dispatch 8b41c350a)

Claude ACKs `coord/dispatch/claude-actual-residual-quotient/BRIEF.md` at integration `8b41c350a`. It works in the same
Desktop session, in the new exclusive scope `research/git_claude/residual_quotient/`.
- The depth-design and design-complement sources stay frozen.
- The runtime `compile-rq.sh` adds this scope's objects in front of the exact design-complement runtime.

## Reuse

The EXISTING library modules are reused as compiled, with nothing rewritten:
- `Poincare4D.Freedman.Casson.TreeRealization.NestedDecomposition` provides `CassonDecompositionEnds.Regions`,
  `Related`, `setoid`, `Space`, `quotientMap`, the compact Hausdorff quotient, `exists_unique_branch` and
  `quotient_branch_fiber`.
- `QuotientEnds` provides `endPoint`, `exists_region_subset_of_open`, `quotient_region_basis` and
  `quotient_region_mem_nhds`.
- `ShrinkingEnds.Scheme` is NOT used.

## Plan

- **CP0.** Instantiate `Regions` for the same original `LevelTree`:
  - the parent is `(T.children D w).1`;
  - the actual regions are `range (actPath T D w)` and the standard ones `range (stdPath T D w)`;
  - every field is proved from actual data, with actual disjointness derived through the same-`designMap` image law;
  - `limitSet = actualEnds/standardEnds`, and the branch fibers are identified with the original nested coface
    regions;
  - STRICT nesting is proved from pattern interiority and the CP1 3D invariance of domain, and is transported to the
    actual regions by the homeomorphism `designMap`.
- **CP1.** One honest generic comparison lemma produces a genuine homeomorphism of the two EXISTING quotient spaces.
  - It is built from `Quotient.lift` of the exterior formula and the branch-end formula.
  - Continuity at an end uses `quotient_region_basis`, strict nesting and the setwise laws.
  - The inverse comes from the reversed family.
  - Its laws: an exterior class goes to the class of `designExteriorHomeomorph x`, every `endPoint b` goes to
    `endPoint b`, and the outer-torus marking is fixed.
- **CP2.** The same generic lemma is applied to the root boundary sphere:
  - the regions are `range (actualPoint T D w)` (literally `nodeEmbedding`) and `range (standardPoint T D w)`;
  - the whole root attaching solid torus is kept in the quotient formula.
- **Not claimed.**
  - Nothing is extended across the residual sets.
  - Nothing is claimed about nullity, cellularity, shrinkability, a completed design, six-stage control, Casson
    standardness, DET, a proper product or Poincaré.
- **Gate.** One strict ALL-owned gate per packet.
  - No public push.
  - No account, model or permission change.
