# Point comparison span: bounded semantic review

Verdict: no semantic defect found in the three complete sources below.
The actual terminal conclusion is a span of two formal parameter families
with the prescribed starting germs and a common normalized endpoint.

## Exact reviewed sources and author execution

Paths below are relative to this directory; hashes are SHA-256.

| Source | Source hash | Successful author record | Result |
|---|---|---|---|
| `local_inverse/LocalPointInverse.lean` (194 lines) | `79415e38b2effd9185b319dfabf49ebe31671ed33e02364536944e5ecaaa7cf9` | `local_inverse/build/inverse-04.json` and `.log` | Exit 0, 3.37 s |
| `normalization/NormalizedEndpointAgreement.lean` (88 lines) | `a9b71514662367b4a6849d9a5f1c2f2506fbe5e6aa18d592c396ca7991da46d5` | `normalization/build/NormalizedEndpointAgreement-001.json` and `.log` | Exit 0, 1.84 s |
| `assembly/ActualPointComparisonSpan.lean` (72 lines) | `a7c8aee7832421b4825bee1529f7ccb62a8e8813aefddd84ab0092f03c82dcff` | `assembly/build/ActualPointComparisonSpan-001.json` and `.log` | Exit 0, 2.99 s |

Each current source hash matches its successful receipt. These records use
official Lean 4.35.0; their logs contain no warning/error diagnostics and
print only `propext`, `Classical.choice`, `Quot.sound` for the public
terminals. The local inverse also has a successful `terminal-01` signature
check. Earlier failed inverse attempts remain historical failed attempts;
their error-recovery `sorryAx` output is not evidence about the final build.
No new compilation, all-owned audit, or old dependency audit was performed.

## Local inverse

`exists_regular_point_inverse` accepts an arbitrary original
`FormalRepresentative (E := E) A E E {0}`, with finite-dimensional real
inner-product `E` and compact Hausdorff parameter `A`. It does not require
a global base map on `A × E`, a regular realization, or derivative equality.

`internalTotal` inserts the actual intrinsic pair from the open subtype
into the original ambient `E × E`. Its injectivity and section equation
justify the constructed `intrinsicRepresentative`, whose source is the
exact inverse image of the original source. Applying the existing fixed-point
inverse on this subtype therefore consumes the original local datum.
`openImageHomeomorph` returns the produced domain to `E` without changing
its topology, and the transported family is actually regular.

The proof separately obtains a uniform neighborhood inside the source of
the selected *ambient* differential using compactness of `A` and the tube
lemma. Intersecting this with the original inverse's neighborhood gives
one open `W` for every parameter, inside both original and produced domains.
The output includes both source memberships and value equality on the
original zero fibre. It makes no moving-base germ equality claim.

## Normalized endpoint agreement

`normalized_endpoints_agree` uses the fixed-zero-fibre equality of two
actual representatives, including both source memberships. Its single
spatial agreement domain is the intersection of their domains. The actual
open agreement source is `{z | y(z) - x(z) ∈ O}`. It contains the entire
diagonal section for every parameter and spatial base, since `0 ∈ O`.

At time one, the consumed contraction API identifies each transformed
point with `(a,0;0,y-x)`. This proves both endpoint source memberships and
the value equality on that open source. Thus `UniformlyAgree`, and then
the quotient equality, follow on whole normalized spatial germs. The proof
does not infer equality of the original moving-base representatives.

## Assembly and exact boundary

`exists_actual_point_comparison_span` starts from the original
`FormalGerm (E := E) A E E {0}`. It obtains its actual ball representative,
produces the regular representative, and takes the actual selected
`regularDifferentialRepresentative`. Its subsequent ball restriction
preserves that differential's germ and original ambient source by inverse
image. In particular, the zero-fibre agreement neighborhood need not lie
in this smaller ball: only the spatial *base* was restricted; the second
physical point still lies in ambient `E`. The explicit `totalInclusion`
equation proves the required source/value facts.

The output is an actual regular germ `g` and two actual formal germs over
`A × unitInterval`: the first starts at the original `F`, the second at
`regularDifferential g`, and their time-one germs are equal. The regular
germ and both families are constructed, not supplied premises. The span
does not yet provide a joined single family, natural simplicial inverse,
horizontal homotopy equivalence, or comparison for a larger spatial set.

This review is nonauthor review of these three sources only. The reviewer
authored the consumed ambient contraction and earlier formal reparameterization
API; those are not independently reviewed here. The separate prior domain
review is not repeated. Only the necessary existing carrier, differential,
and fixed-point-inverse interfaces were consulted.
