# Independent review: proper self-intersections

**FINAL PASS.** I read all 57 lines of `ProperSelfIntersections.lean`, its
single public theorem and complete proof, and checked its use of the previously
reviewed `CompactSelfIntersections` theorem. No correction is required.

Frozen SHA-256:
`29637136bd75c38bbfbab162eb0d5d968f9efad9f86fef424b2e6e3899be367d`.

`IsProperMap.finite_doubleValues_of_injective_fderiv_difference` is a correct
small consumer: for a proper `C¹` immersion from a finite-dimensional real
normed vector space, with injective difference derivative at all distinct
coincidences, its non-unique values in any compact target set form a finite
set. The target requires neither completeness nor finite-dimensionality.

The essential whole-source step is real, not an extra hypothesis. If `f x`
and `f z` equal a point of the compact target set `C`, then both source points
lie in the actual compact set `f ⁻¹' C`, by native
`IsProperMap.isCompact_preimage`. Applying the existing compact self-pair
finiteness theorem there captures every possible second source. The proof's
identity `D = (fun p ↦ f p.1) '' P` is checked in both directions, with the
equalities oriented correctly. Outside `D`, the final argument excludes any
different source point, anywhere in the source space.

Here “double values” means values with at least two preimages. It does not
assert that those fibres have exactly two elements, or that no triple values
exist. Finiteness is only claimed inside the chosen compact target set, not
globally on a noncompact target. The source is a real normed vector space,
not yet an arbitrary manifold. Empty compact sets are allowed.

Native `IsProperMap.isCompact_preimage` in
`Mathlib/Topology/Maps/Proper/Basic.lean:210` and
`IsCompact.finite_selfPairs_of_injective_fderiv_difference` supply the main
proof. A targeted search in the pinned and latest Mathlib checkouts did not
find this exact finite-double-values package. This is a useful properness
corollary of the compact-source API, not a new general-position theorem or a
construction of a proper immersion.

Independent small gate **17047** completed with exit code 0: own whole source
freshly rebuilt with an empty log; the one public theorem and its complete
type checked; only `propext`, `Classical.choice`, `Quot.sound`. The source
matches its frozen manifest, and all tracked source/cache/config hashes are
unchanged. The environment excludes the author's research object directory
and project/reference paths.

As requested, this run reused the earlier independently rebuilt peer objects
for `FiniteRegularFiber` and `CompactSelfIntersections`, plus ordinary cached
Mathlib. Their actual object bundles and source hashes are recorded. This is
**one fresh source / one public query**, not a new full dependency rebuild or
an independent 4.36 check. Evidence:
`evidence_proper_self_intersections_435/verification.json` and its two logs;
reproducer: `verify_proper_self_intersections.py`.

No author, reference or canonical file was changed.
