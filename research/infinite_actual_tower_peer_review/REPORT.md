# Independent review: actual infinite linear plumbing quotient

Reviewer: `cell_stretching`, independent of the author of these three sources. No frozen proof source, canonical module, reference source or original `.olean` was modified. All fresh objects are stored only in this peer-review directory.

## Mathematical conclusion

No blocking mathematical error or missing hypothesis was found. The construction gives the genuine sequential open-embedding quotient of the actual open pieces of the existing linear signed plumbing tower. It proves compatible closed embeddings of every complete compact finite stage, compact cofinality, a complete C⁰ four-dimensional half-space atlas, and nullity of every compact-source map. Path connectedness and simple connectedness are actual derived conclusions. General finite branching, the required framing, Casson-handle standardness, contractibility and a Euclidean homeomorphism are not inferred.

### `InfiniteLinearTower.lean`

`OpenStage sign n` is literally the complement of the range of the current attaching mark in the already constructed complete finite `Stage sign n`. Its openness follows from the actual closed embedding of that mark. It is not an open-manifold field attached to an abstract sequence.

The crucial full-stage index shift is correct. `disjoint_next_attachment_previous_stage` says the next mark is disjoint from the whole previous-stage image. Therefore the **entire** `Stage n`, including its present attaching trace, maps into `OpenStage (n+1)`. `stageToOpen` implements that actual map continuously. This avoids deleting all attaching points from the eventual space.

Restricting the actual full-stage step to `OpenStage n` gives an open embedding into `Stage (n+1)` by the genuine parent-away adjunction theorem. Because its image lies in the next open piece, `IsOpenEmbedding.of_comp` yields the actual transition `OpenStage n→OpenStage (n+1)`. The proof does not claim that the full compact-stage step is open.

`system` uses the reference `SeqSystem.ofSucc` on those proved open embeddings. Its `Limit` is the reference quotient of the dependent disjoint union by eventual agreement, with the actual quotient/final topology. The successor-map calculation and `incl_step` use the actual sequential coherence relation; they do not identify points by an arbitrary ambient map or assume a preferred Euclidean limit.

`wholeInclusion n` is the composition `Stage n→OpenStage (n+1)→Limit`. Its restriction to `OpenStage n` equals the canonical inclusion of that same open stage. The full-stage coherence formula is obtained one index later; there is no off-by-one loss. Injectivity follows from the open-stage limit inclusion and the actual full-stage step embedding. Compactness of the complete finite stage and Hausdorffness of the actual limit then give a **closed** embedding. No openness of that whole-stage inclusion is needed.

The whole-stage ranges are increasing by the actual finite step and coherence. They cover the limit because every limit point has an open-stage representative and the restriction identity recovers that representative. The compact cofinality theorem first uses the actual reference `SeqSystem.compact_subset_range`, whose proof is the finite-subcover/max-index argument for the increasing **open** stage-image cover; it then includes that open-stage image in the complete stage at the same index. Thus compact containment is derived from the topology, not supplied as an exhaustion assumption.

Although `Limit` is formally defined using the open pieces, no discrepancy with continuity through the complete-stage family is hidden: composing a map with every complete-stage inclusion continuously implies continuity on every open-stage inclusion by the restriction identity, and the reference final-topology criterion then implies continuity on the limit. The formal endpoints here are the stated open-system quotient and the proved complete-stage embeddings/cofinality; a separately named universal-property theorem for the complete compact-stage presentation is not claimed as an additional declaration.

### `InfiniteLinearAtlas.lean`

Each complete-stage range is compact by its genuine continuous inclusion, and their proved union is the whole limit, giving actual sigma compactness. At any limit point, an actual open-stage representative is selected. The corresponding complete finite-stage chart is restricted to its actual open subtype and transported through the actual open inclusion into the quotient. Both open embeddings and source membership are proved; no infinite-space chart or coverage statement is assumed.

Classical choice selects from the already established pointwise charts and does not add topology or geometric hypotheses. The `ChartedSpace` uses the existing quotient topology. The model is genuinely `EuclideanHalfSpace 4`, and sigma compactness plus local model second countability gives the stated global second countability. The C⁰ manifold-with-boundary conclusion then uses the existing half-space atlas. No smooth structure, interior-only Euclidean atlas, or boundary identification is asserted here.

### `InfiniteLinearHomotopy.lean`

The complete-stage inclusion into the limit is nullhomotopic because it equals the next complete-stage inclusion composed with the **already proved actual nullhomotopic full finite-stage step**. It does not assume that an open piece has the homotopy type of a circle, or that its restriction supplies a pointwise contraction.

Every continuous compact-source map has compact image, hence factors continuously through one actual open stage using the reference embedding's continuous inverse on its range. Including this into the corresponding complete finite stage and using `wholeInclusion_restrict` recovers the original map exactly. Precomposition of the actual full-stage nullhomotopy proves the claimed nullity for every compact domain, without a CW-source or separation hypothesis on the compact source.

The path-connectedness proof uses an actual nonempty point from the zeroth complete stage and applies compact-map nullity to a map from discrete `Bool`. The two evaluation paths of that nullhomotopy give a path between arbitrary x and y, with the orientation correct (`true` is x, `false` is y).

For simple connectedness, an actual based loop is converted to its actual free circle map. The already proved compact-map nullity applies to that circle. The reference `pathToCircle_nullhomotopic_iff` explicitly handles the moving free basepoint through a path-square/conjugation argument and returns fixed-endpoint based-loop nullity. Thus this is not an invalid identification of free and based homotopies without basepoint transport.

## Scope that must remain explicit

This is the actual **linear open-stage quotient of the compact marked plumbing blocks**, not an implementation of all signed finitely branching Casson trees. Moreover its open-stage definition removes the current attaching mark, whereas Freedman's `T_n^-` removes the non-attaching finite-stage boundary and retains the original attaching region. These constructions should not be identified without a separate actual comparison or boundary deletion. The present sources honestly claim a half-space manifold with boundary and leave the infinite-boundary consumer separate.

The previous one-kink/linear framing comparison is still absent. Neither compact-source nullity nor simple connectedness supplies actual graph thickening, ambient compact-set engulfing, an open-cell exhaustion, a preferred framing, or the marked standardness homeomorphism. In particular the compact-source theorem cannot be applied to the identity of the whole infinite space without a compactness hypothesis for that source; no contractibility theorem is claimed.

## Reproducible independent gate

Run from the workspace root:

```text
python3 research/infinite_actual_tower_peer_review/verify.py
```

The script checks all three complete original sources directly under the actual official stable Lean 4.35.0 toolchain, using the stable project's package environment and writing freshly compiled objects only to `objects/`. Every preceding short-name import is resolved to the fresh peer object. `AxiomAudit.lean` independently enumerates and queries all 33 public declarations across the three imports (21+8+4), including the named T₂ instance.

`verification.json` contains exact commands, per-source diagnostic counts, all declaration counts, axiom results and freeze comparisons. `environment.json` records the actual environment. The independent real-header import traversal resolves source dependencies; every source in the author's frozen dependency snapshot is also independently rehashed and checked. Before/after manifests and forbidden-token scans record source integrity. No whole canonical project rebuild is represented as part of this audit.

Final gate: **PASS**. All three complete sources had empty diagnostics; all **33** public declarations returned only the standard three axioms. All **5,954** tracked source hashes were unchanged (including the author snapshot); the three frozen source hashes matched exactly. No unresolved actual imports or forbidden tokens occurred.

Frozen sources:

- `research/infinite_actual_tower/InfiniteLinearTower.lean`: `e03b1ab131369d1066f6d47ceafe23b810ab6f49068f55057926fd6c0f5f5440`
- `research/infinite_actual_tower/InfiniteLinearAtlas.lean`: `0acad854ff5659fd778a6cf10b71e51761c9dc5e8e474cb505fb4d8cd144d749`
- `research/infinite_actual_tower/InfiniteLinearHomotopy.lean`: `30ad2792926815b645cb7a2c22537bc06d66cb408d1a2d08d718bf0a6582b096`
