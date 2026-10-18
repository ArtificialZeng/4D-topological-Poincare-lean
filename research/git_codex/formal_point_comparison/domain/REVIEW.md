# Scoped semantic review: ShrinkFormalDomain

Verdict: no semantic defect found in the complete new source.

Reviewed source: `ShrinkFormalDomain.lean`, SHA-256
`0b4396fc07cc510379442b1e1c7df731e55fa56bcefece5bbdf4f53844baf551`.
This is a nonauthor review of this module only. The reviewer authored the
consumed `FormalReparam` API and the separate ambient contraction module;
neither is independently revalidated by this review.

- `shrinkDomain` changes the spatial base domain to the supplied open `V`
  contained in the original domain. Both physical tangent points remain in
  the original ambient `M`; the second point is not required to lie in `V`.
  Its actual bundle-map source is precisely the inverse image of the old
  source under `totalInclusion`, and its value is the old value there.
- `shrinkDomain_agrees` supplies one spatial neighborhood `V` containing
  the original `X`, and the actual open source of the new representative
  over the entire parameter family. The proof establishes both source
  memberships and value equality on that source, not just section equality.
  Consequently `germ_shrinkDomain` preserves the original quotient class.
- `exists_ball_representative` starts from an arbitrary original formal
  germ and extracts its representative. Openness at zero of the intersection
  of the prescribed `W` with that representative's domain produces the
  positive radius. The constructed representative has exactly that ball as
  domain, lies inside `W`, is convex, and represents the original germ.
  Neither a fitted ball nor an extension of the original formal map is
  assumed. Arbitrary parameter `A` is retained without compactness.
- The normed real vector-space assumptions suffice for `convex_ball`;
  no finite-dimensional or inner-product premise is hidden in the result.

Author execution evidence, checked without rerunning Lean:
`build/ShrinkFormalDomain-002.json` binds the above source hash and records
official Lean 4.35.0 exit 0 in 2.15 seconds. Its log has no warning/error
diagnostics and prints exactly `propext`, `Classical.choice`, `Quot.sound`
for `exists_ball_representative` and `shrinkDomain_agrees`.
This review does not claim a new independent compilation or all-owned audit.

The module supplies the spatial restriction needed before the two ambient
contractions. It does not itself prove fixed-fibre comparison, equality of
their normalized endpoints, homotopy concatenation, or a horizontal
homotopy equivalence. Those remain separate consumers.
