# Independent review: complete actual co-core ball neighborhoods

**FINAL PASS.** Reviewer: `cell_stretching`; author: `supported_avoidance`. The complete final `research/cocore_ball_neighborhood/CocoreBallNeighborhood.lean` and all **19** public declarations were independently reviewed and checked. No author proof, canonical source, reference source, or project configuration was edited.

Frozen source SHA-256: `d35b9fce04770a784dcf95a28d6721da33d63058e65468063a5e4404bdf8b9ed`. The candidate was completely read before its import migration; the final mathematical body is byte-identical, SHA-256 `2d5987bb2fc8d475b8ac3cb9b5786b6cd8404304f5385cd427b16872372d8024`. The peer verifier checks this equality and the final canonical-only first import. Reading records are retained in `pre-read-source-hashes.json`, `pre-read-proof-body.sha256`, and `semantic-read-hashes.json`.

## Mathematical review

The actual global coordinate change is

```text
ambientCoordinates = linearCoordinates.symm ∘ ambientHomeomorph.symm,
ambientChart negative b = CocoreSphereChart.chart negative b ∘ ambientCoordinates.
```

Here `ambientHomeomorph` is precisely the previously proved co-core convex-cylinder comparison, and `linearCoordinates` is the genuine ordered `ℝ × ℂ → E3` homeomorphism. The order of the two inverses is correct. Both factors are whole-space homeomorphisms, so the source is **all** of Euclidean three-space. Composing with the actual open hemisphere chart proves a genuine open embedding into the same canonical Euclidean unit three-sphere; it is not a constructor accepting a desired open embedding or local-flatness hypothesis.

`coordinates_parameterization` uses the existing actual `CocoreBall.homeomorph_parameterization` identity to prove that the coordinate inverse agrees pointwise with the complete co-core ball parameterization. Consequently `ambientChart_restrict` is equality on the **entire closed unit ball** with the same frozen `sphereCocore` composed with that parameterization. It does not construct another foot and identify it by convention. All closed product edges and both plumbing signs are retained through the already verified hemisphere chart.

`image_closedBall` proves both inclusions for the exact actual foot range. Compactness of that complete image proves `isClosed_foot`. The proof of `preimage_interior_foot` uses the actual open-map and continuous-map properties, giving the interior in the **whole sphere**, not just a relative interior in the chart range. `image_openBall` also proves the converse image inclusion: every point of the whole-sphere interior belongs to the foot, hence has a closed-ball preimage, whose membership is forced into the open ball by the exact preimage equation.

Finally `image_sphere` takes the image of `closedBall \ ball` under an injective map and uses the proved global closedness of the foot. Thus it gives the **entire global frontier**; it does not omit possible frontier points outside the open hemisphere by an implicit relative-topology argument. `preimage_frontier_foot` is the corresponding exact converse equation.

No mathematical blocker or source repair was found. This is an explicit actual ambient ball-pair neighborhood for each individual whole co-core foot. It is stronger than a range-only ball homeomorphism. It does not establish simultaneous standard position of the two feet together with the joining tube, standard disk parameters at the joining faces, a dumbbell union homeomorphic to a three-ball, ambient isotopy, or Kirby zero framing.

## Fresh official verification

The final peer gate started only after canonical **450 / 7,629** unified verification and the author's final **1 / 19** gate were actually PASS. Reproduce on that baseline from the workspace root:

```text
python3 research/cocore_ball_neighborhood_peer_review/verify.py
```

The checker deletes stale own objects and compiles the complete final source into this review's own object directory. No author object is used. That whole-source log is empty. All **19** public declarations, including the aliases and every whole-source interior/frontier statement, are queried through the fresh object and match the independent public scan. There are no warnings; the only reported axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The recursively resolved actual import-header closure contains **5,045** source files, with hidden package directories excluded. **5,087** source/configuration/manifest/checker hashes are unchanged before and after verification. The source freeze matches, forbidden tokens and unresolved imports are absent, and official Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` was used.

`evidence/verification.json` contains the final PASS and exact commands. `evidence/AxiomAudit.lean`, complete logs, environment, declaration list, source hashes, and fresh object hash provide reproducible evidence. Previously verified canonical dependencies, including the reviewer's own earlier `CocoreBall` source, are dependencies only and are not counted as new independently reviewed author results in this batch.
