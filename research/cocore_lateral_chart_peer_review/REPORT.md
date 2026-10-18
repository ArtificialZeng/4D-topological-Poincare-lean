# Independent review: actual lateral co-core boundary charts

**FINAL PASS.** Reviewer: `cell_stretching`; author: `geometry_replacement`. Both complete final sources were read, including every definition and both directions of the whole-chart disk recognition statements. No author proof, canonical source, reference source, or configuration was edited.

| Frozen source | Public declarations | SHA-256 |
|---|---:|---|
| `research/cocore_lateral_chart/CocoreLateralCoordinates.lean` | 20 | `effd267344f44a7127604a384476f4d7a1b1757f7bb4cde679a86a009a60bafc` |
| `research/cocore_lateral_chart/CocoreLateralSphere.lean` | 16 | `53d67f8fbc8e04a12f484565783ce5c16bd5befa9a37b1a2d010c463fbf3e571` |

`semantic-read-hashes.json` records these complete-source readings and the canonical height and co-core ball dependencies that were checked for the mathematical interface.

## Mathematical findings

The domain is the actual explicit open planar set

```text
source = {z : ℂ | height(re z) ∈ (-3,3), im z ∈ (-π,π)},
height(u) = (7/16)*cos(u/2) - u/4.
```

The imported `CocoreAttachmentHeight` was also read in full: it proves `height' ≤ -1/32`, strict decrease, continuity, surjectivity, and the genuine global height homeomorphism with both inverse equations. Thus `sourceCoordinates` is a true homeomorphism onto the strict height interval times the angle window. No invertibility of the desired chart has been added as an input.

The complex normal coordinate is exactly `(1/8) • Circle.exp(π/2+v)`. The existing angle-window open embedding is used with its actual scale and center. Composition gives actual open embeddings `parameterMap` and `lateralMap`; there is no inference of openness from injection alone. `closedDisk_mem_source` derives membership for **every** point of the original closed disk of radius `ExplicitPeriodicTube.radius negative`. It uses the previously proved actual bound `δ < 1/8`, the real/imaginary norm inequalities, the global bounds on the actual height, and a genuine positive margin to the angle-window edges. The closed-disk edge is included, and neither real nor imaginary part is set to zero.

`diskSource` is the literal continuous inclusion of that closed disk. `lateralMap_disk` preserves the actual two coordinates of `tubeCutDisk` pointwise: the nonlinear original height of `re w` and the original phase of `im w`. There is no replacement parametrization or unexplained reorientation.

The second source works in the full `CocoreBall.boundarySet`, whose predicate includes the two height endpoint faces as well as the normal-circle side. Its `lateral` subset is genuinely open in that full boundary because the height is strictly between `-3` and `3`. The existing boundary disjunction itself forces normal norm exactly `1/8` on this subset; no separate normal-norm or lateral-manifold assumption is supplied. `lateralCoordinates` constructs the actual two-sided homeomorphism with the height-interval/circle product, with both inverse identities and continuity proved.

`boundaryMap` is consequently an actual open embedding into the complete co-core boundary. `boundaryMap_disk` is equality with every original `tubeCutDisk negative w`, including its edge. The converse recognition theorem `boundaryMap_mem_range_tubeCutDisk_iff` applies to **all** source points: genuine chart injection recovers the original complex parameter from membership in the marked disk range. It is not merely a one-way image or central-section formula.

`boundarySphereHomeomorph` is derived from the already proved whole-source co-core ball boundary equivalence and its actual inverse; it maps to the genuine Euclidean two-sphere. Composing gives `sphereMap` and its open-embedding proof. `sphereMap_disk` is the exact original endpoint-disk marking in the same co-core ball coordinates. Finally `sphereMap_mem_range_endDisk_iff` proves that its complete chart preimage is exactly the original Euclidean closed disk; the forward direction uses the actual co-core ball homeomorphism's injection, and the reverse direction preserves the original parameter.

No mathematical blocker or source repair was found. This supplies precisely an open two-dimensional boundary chart containing the entire marked endpoint disk, which is suitable input to a subsequent marked planar extension argument. It does not yet assemble a punctured-sphere planar chart and its compactified extension, identify the whole co-core/tube joining quotient with a ball, establish simultaneous standard ambient position, or prove a Kirby framing or ambient-isotopy result.

## Independent fresh official verification

The final author's frozen **2 / 36** result was checked to be PASS before the independent gate started. Reproduce from the workspace root:

```text
python3 research/cocore_lateral_chart_peer_review/verify.py
```

The checker deletes stale own objects, freshly compiles `CocoreLateralCoordinates`, and compiles `CocoreLateralSphere` using that peer-generated object. No author object is used. All non-batch mathematical dependencies are canonical modules; there are no raw dependencies. Both complete-source logs are empty. All **36** public declarations, including aliases and exact full-source disk-preimage results, match the independent declaration scan and succeed under `#print axioms` with no warnings. Only `propext`, `Classical.choice`, and `Quot.sound` occur.

The actual recursively resolved import-header closure contains **4,993** source files, with hidden package directories excluded. All **5,032** source/configuration/manifest/checker hashes remain unchanged. Freeze matches are exact, and forbidden tokens and unresolved imports are absent. The compiler is official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

`evidence/verification.json` records the final PASS and full commands. `evidence/AxiomAudit.lean`, complete logs, environment, declaration list, before/after hashes, and fresh object hashes provide the audit trail. `CocoreBall`, which the reviewer authored in an earlier independently checked batch, is a canonical dependency only and is not counted as a new peer-reviewed source here.
