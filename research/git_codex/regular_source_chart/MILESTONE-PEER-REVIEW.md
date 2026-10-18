# General-source point differential: scoped nonauthor milestone review

PASS for the following four exact sources (343 lines). Full bodies were read; each current source hash matches its listed successful official Lean 4.35.0 record. No rebuild, old-library scan, or mathematical source edit was performed.

The reviewer did not author these four targets. The reviewer authored the consumed `FormalSourceChart.lean` and `SourceChartDifferential.lean`, and some point-inverse/Kan-joining prerequisites. Those sources are expressly excluded from this nonauthor review; root reviews the two source-chart files separately. This is a bounded internal review, not a new independent compilation or opposite-owner acceptance of the full closure.

| Exact source | SHA256 | Successful receipt |
| --- | --- | --- |
| `RegularSourceChart.lean` (143 lines) | `4e542da6e7bfbc8456ddb594257d877584655e177ad4a00f1eaf3082f871e34a` | `build/RegularSourceChart-002.json` |
| `PointSourceChart.lean` (85 lines) | `4dc069ae43e43aaf6fcdde62a33a7847476aa2d8ee0e0f481761ab2228f6d604` | `build/PointSourceChart-004.json` |
| `ActualSourcePointEquivalence.lean` (40 lines) | `7aab78abe22e9ae29b4ed2d8b2f29e5f77c3560189bb8428aaa4083b343c5b2e` | `build/ActualSourcePointEquivalence-001.json` |
| `inputs/SSetIsoHomotopyTransport.lean` (75 lines) | `a9aa84f325b815fcc75070f8b113f5bef4ff1483bbce60d35231ece9eca2719e` | `build/SSetIsoHomotopyTransport-001.json` |

## Regular source transport

The actual source domain is `e.source ∩ e ⁻¹' originalDomain`. `chartMap_isOpenEmbedding` uses the chart's real source-restricted open embedding and the original open subtype inclusions; it never assumes that the chart is globally defined or proper. `family` precomposes the original regular family by the product of this genuine chart map and the unchanged parameter. Its total regularity follows from composition of actual local homeomorphisms, not continuity alone.

The original regular `AgreeNear` witness pulls back to one common spatial neighborhood. `pullbackTo` descends through the existing germ quotient, and arbitrary continuous parameter naturality makes `pullbackMap` a map of the existing simplicial sets, including all degeneracies. Double pullback is proved on its constructed smaller original source domain using the real chart inverse and actual evaluation equality. `chartIso` supplies both inverse identities; neither whole-domain equality nor a desired inverse law is an assumption.

## The original point and the actual local chart

`centeredChart p` is explicitly the translation by `chartAt E p p` followed by the inverse of the original atlas chart at p. Its source is the true partial-chart source. `zero_mem_source` uses the atlas point's actual chart-source membership; `centeredChart_zero` proves the literal image of zero is the original p. The corresponding target membership and inverse value are then proved, and the four singleton source/target/MapsTo conditions are discharged. No global chart or fitted point-chart is input.

The regular and formal point isomorphisms use this SAME actual centered chart, with the original singleton sets `{p}` and `{0}` and the original germ carriers. `point_differential_square` directly consumes the separately proved actual source-chart differential square with these same singleton maps. It does not replace the ambient tangent microbundle by the domain tangent bundle, or infer equality of independently chosen differential source sets. The proof of that square itself is the reviewer's authored prerequisite and is not self-reviewed here.

## Actual interval-homotopy transport and terminal

The DeepSeek input is byte-identical to `research/git_deepseek/DS-030-sset-iso-transport/SSetIsoHomotopyTransport.lean` at commit `ed8ed4efe22381ee6e9a41475e4757fcd32f7352`, with the same SHA listed above. Its mathematical authorship is DeepSeek; this review makes no new proof claim for it.

`DS030.whiskerRight` constructs a genuine simplicial-cylinder homotopy, retaining both literal endpoints. The two transport helpers actually precompose and postcompose that homotopy by the isomorphism maps. In `exists_transport`, the reverse map is explicitly `b.hom ≫ r' ≫ a.inv`. The left commuting-square calculation identifies its first composite with the conjugate of `d' ≫ r'`; the right calculation derives `a.inv ≫ d = d' ≫ b.inv` from the supplied square and the true isomorphism identities. Both original homotopies are then transported with exact endpoint substitutions. The result is not merely a homotopy-category equivalence, nor does this helper require a new Kan or supplied naturality hypothesis. Its inverse/homotopy inputs are legitimate inputs of this generic transport lemma.

In `ActualSourcePointEquivalence`, those helper inputs are actually eliminated: the existing general-target Euclidean-origin terminal produces r' and both real `SSet.Homotopy` witnesses, while `PointSourceChart` produces both isomorphisms and their actual differential square. Therefore the final terminal

`LashofActualSourcePointEquivalence.actual_point_differential_homotopy_equivalence p`

has no given chart, realization, inverse map, homotopy, or equivalence premise. It provides one reverse simplicial map for the literal differential on the original regular/formal spatial germs at the original source point p, with both composites genuinely homotopic to the identity.

## Exact assumptions and evidence limits

The terminal retains finite-dimensional real inner-product model E; original `TopologicalSpace M`, `ChartedSpace E M`, and `MetrizableSpace M`; and original `TopologicalSpace Q`, `ChartedSpace E Q`. E/M/Q share one universe for these SSet interfaces. Q is not required Hausdorff or metrizable, and no common target chart is assumed. The theorem applies to each p; it does not additionally prove a jointly varying choice in p. It is a point-germ comparison, not a whole-cell, arbitrary spatial-set, global S2, DET, or unconditional Poincaré result.

The successful logs for RegularSourceChart-002, PointSourceChart-004, and ActualSourcePointEquivalence-001 contain respectively 6, 4, and 1 terminal transitive axiom queries, all exactly `[propext, Classical.choice, Quot.sound]`, with no diagnostics. SSetIsoHomotopyTransport-001 is a matched whole-source exit-0 record with an empty log; that source has no standalone `#print axioms` commands, so it is not described as a separate terminal audit. Its actually used proof closure is covered by the successful actual-consumer terminal query. These are reused author/consumer records, not an independent fresh or native all-owned audit.

Earlier failed regular/point-chart runs are excluded from acceptance. No mathematical defect or source correction was found in the final four sources.
