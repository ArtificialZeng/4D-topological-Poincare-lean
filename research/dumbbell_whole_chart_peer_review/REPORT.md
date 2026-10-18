# Independent peer review: whole actual dumbbell chart

Reviewer: `cell_stretching`; author: `supported_avoidance`. **FINAL PASS**. No author, canonical or reference source was edited. Official Lean 4.35.0 independently rebuilt both complete sources with empty diagnostics; all 31 public declarations (19 + 12) use only `propext`, `Classical.choice`, and `Quot.sound`. Forbidden-token and unresolved-import checks are empty. All 5775 actual import-header sources and 5813 tracked source/configuration/control hashes remained unchanged.

Final frozen source hashes:

- `OuterRadialCoordinates.lean`: `c62ff788775e55070d327882c746175d7fcffe52ac08b97f2333120e3d03fc65`.
- `DumbbellWholeChart.lean`: `f7ea5d823863275635942d5beaa7923d385ae632f1c0b2722d51a44eaf174b75`.

Both final complete sources and every private helper were read, and the independent public scan matches all 31 author-listed declarations, including the four abbreviations. The frozen source hashes match the author manifest. The author FINAL PASS was checked before starting the peer gate. No repair is recommended.

## Mathematical review

On the actual closed outer region r=‖x‖≥1, the formulas are direction=x/r and time=1−1/r. Thus division never approaches the origin, the direction lies on the whole unit S², time belongs to I and is strictly below one, and time zero is exactly r=1. The two radial parameters determine r and then x by the explicit recovery identity, so their map is jointly continuous and injective; no implicit radial inverse or properness assumption is used.

The outer branch is the already constructed actual exterior collar, evaluated at those exact radial parameters. At r=1, its whole parameter value is the original sphere-boundary point, hence exactly the original `sphereBall` boundary value. The closed unit ball and the closed outer region cover all of E³. Their genuine closed-cover pasting proves global continuity, including the original origin and every sphere point; the whole map never evaluates an exterior division formula inside the sphere.

Inside/inside equality uses the actual closed-ball embedding. Outside/outside equality uses the actual exterior collar injection and the radial recovery. A mixed equality places the exterior point in the entire original ball image, so the previously proved full-ball side predicate forces exterior time zero, hence r=1. The original pointwise boundary marking and ball injection then recover the same source point. This is stronger than only excluding interior intersections and correctly handles every boundary point.

For openness, the proof takes an arbitrary open U⊆E³, restricts the already continuous injective whole map to U, and applies the actual manifold invariance-of-domain theorem with model `𝓡 3`. The target is the same original S³. It then explicitly identifies the restricted range with `wholeChart '' U`. Thus `IsOpenMap` is proved on every open source set, not inferred merely from openness of the whole range. The required Euclidean invariance-of-domain instance is supplied by the actual Brouwer import, not an added application hypothesis.

Consequently the `IsOpenEmbedding` conclusion is genuine, and `wholeChart_closedBall` preserves **every** original closed-ball parameter, not only its image or its boundary. The full closed-ball and sphere image equalities are also proved. The maps do not assert surjectivity onto S³ or properness of E³→S³, neither of which is needed or true for this chart.

## Reproduction

```sh
python3 research/dumbbell_whole_chart_peer_review/verify.py
```

The peer checker compiled the sources in order into its own fresh `objects/`, first `OuterRadialCoordinates`, then `DumbbellWholeChart`; the second source imports the peer's newly compiled first object. Neither author consumer object was reused. There are no raw external research dependencies; the actual geometry uses the normal canonical cache. The checker scans real import headers recursively, excludes hidden package directories, tracks package/configuration files and frozen/evidence control records, and checks all public axiom queries via `evidence/AxiomAudit.lean`.

Exact commands, environment, source and object hashes, empty whole-source logs, axiom log, before/after manifests and the machine verdict are under `evidence/`. The live peer handle was `93446`; it completed with exit0.

This supplies an entire Euclidean chart around the actual embedded dumbbell ball and retains its original parameterization. It does not by itself construct an ambient S³ homeomorphism to a standard hemisphere, a standard Kirby pair, or a Euclidean puncture for an arbitrary original four-manifold. The reviewer authored an earlier local-collar dependency, not these two reviewed whole-chart sources; that dependency is not counted as a new peer-reviewed result here.
