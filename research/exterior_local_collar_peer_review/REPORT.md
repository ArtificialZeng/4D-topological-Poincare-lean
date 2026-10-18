# Independent review: actual exterior local collars

**PASS.** Reviewer: `geometry_replacement`, independent of the author. Both complete frozen source bodies, the actual canonical whole-frontier half-space-chart theorem, and the relevant native frontier/interior and compactness interfaces were read. No mathematical defect or required repair was found. No author, canonical, reference, configuration, or earlier frozen proof was edited.

| Source | Public declarations | SHA256 |
| --- | ---: | --- |
| `HalfSpaceLocalCollar.lean` | 47 | `2887505dc7ebd18f26992e770cb1dde11ed3d82cff56c80e3eef17754140e0cb` |
| `DumbbellExteriorLocalCollar.lean` | 13 | `9ed9113ff66fb08f2610636dd3ebfaf5fe1737bf1f1aa55efe1f8d94aaa1ba27` |

The sole final actual-consumer change from the reviewed draft explicitly types the inclusion-injectivity coercion to `S3`. Its statement and mathematical argument are unchanged. The 13 declarations include both named compactness instances.

## Generic construction

From an actual centered ambient open partial homeomorphism with the **whole-source** predicate `x in A iff chart height >= 0`, the construction derives a positive closed sup-norm coordinate ball inside the actual chart target. It does not request a pre-existing collar, a radius/source inclusion oracle, or a desired image formula.

The zero-plane inverse chart on the closed tangent ball is a continuous injective map into the actual frontier. The boundary patch `U` is genuinely open in the frontier. Its closure is contained in the compact image of that closed tangent ball, which is closed because the ambient space is Hausdorff. Hence the **entire closure U** remains inside the actual chart source, with bounded tangent coordinate and exact height zero; no escaping boundary point at a chart edge is discarded.

On `closure U times I`, the collar is literally the inverse chart of the unchanged tangent coordinate and height `-a*t`. The closed coordinate box inclusion proves every parameter is in the true target. The native interior test places its whole image in the actual exterior `(interior A)^c`. At zero it is exactly the original boundary inclusion. Applying the chart recovers both the original base point and the original time, proving complete injectivity. Compactness of the whole closed base patch then gives a genuine closed embedding. The full preimage of the frontier is exactly time zero.

The important open-image condition is proved by a **two-way equality**: the initial strip over `U` with `t<1` maps exactly onto the region in the whole exterior with chart source membership, tangent norm below `a`, and height greater than `-a`. The reverse direction uses exterior membership to derive nonpositive height, recovers the zero-plane foot point and the actual time `-height/a`, and checks the inverse chart identity. This region is open relative to the whole exterior. It is not merely open in the collar image.

## Actual dumbbell consumer

The actual boundary is the ambient frontier of the same original `sphereBall` range, proved equal to the original marked `sphereBoundary` range. The actual exterior is the closed complement of its ambient interior in the same original S3, hence compact; the original boundary inclusion into it is continuously and closedly embedded.

Every frontier point receives the canonical `DumbbellLocalFlatness.exists_frontier_halfSpace_chart`. That canonical proof uses the exhaustive actual frontier cases and the previously proved whole-source foot, joining-circle and strict-interior tube half-space charts. Thus the generic half-space predicate and chart existence are actually discharged, not added as original-problem assumptions. The resulting local collars cover every original marked boundary point, keep its original inclusion at zero, satisfy the boundary iff time-zero condition on the **entire closed product**, and have an initial image open in the actual whole exterior.

No global collar, ambient standardness, Kirby comparison, or local-flatness/collar field is assumed in the actual consumer. Reparametrization from this literal frontier domain to the corresponding subset of the exterior for the Connelly theorem is a separate straightforward consumer; it is not silently treated as already included here.

## Independent fresh gate

Both sources were freshly rebuilt in order with official Lean 4.35.0 into this review directory's independent `objects/`. No author or previous peer objects, raw overlay, or canonical modification was used. Both complete source logs are empty and all 60 public declarations were independently enumerated and queried, including abbreviations, definitions and named instances. The combined axioms are only `propext`, `Classical.choice`, and `Quot.sound`.

All 5,762 actual recursive import-header source hashes and 5,800 tracked source/configuration/freeze/checker hashes remain unchanged. Both final source hashes match the author freeze. Forbidden-token and unresolved-import checks are empty. Exact commands and the terminal result are in `evidence/verification.json`; complete queries are in `evidence/AxiomAudit.lean`.

This is actual local exterior collar data on the complete marked boundary. Global Connelly assembly and two-sided pasting remain distinct consumers. No global collar, standard complementary ball, ambient standard position or original four-dimensional endpoint is claimed by this two-source batch.

Reproduce from the workspace root with `python3 research/exterior_local_collar_peer_review/verify.py`.
