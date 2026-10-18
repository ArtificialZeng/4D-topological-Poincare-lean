# Independent review: actual co-core hemisphere charts

**FINAL PASS.** Reviewer: `cell_stretching`; author: `supported_avoidance`. Both complete final proof sources were read and independently compiled. No author proof, canonical source, reference source, or project configuration was edited.

## Frozen sources

| Source | Public declarations | SHA-256 |
|---|---:|---|
| `research/cocore_sphere_chart/HemisphereCoordinates.lean` | 34 | `14906d7407782db69a13845431196b75fe6c62f27ffce1a251cb31b499084fd9` |
| `research/cocore_sphere_chart/CocoreHemisphereChart.lean` | 17 | `e0d48d1c0882267b1d8f3e34d4d12ac4c192f3bea0ee44a0b0f5fbc64fce2ae0` |

The first complete candidate source is byte-identical to the final source. The final second source was read again after its linter repair and the addition of `cocoreBox`, `chart_mem_cocore_iff`, and `chart_image_cocoreBox`. The final hashes and the actually used canonical dependencies are recorded in `semantic-read-hashes.json`; the earlier candidate hashes remain separately in `pre-read-source-hashes.json`.

## Mathematical review

`HemisphereCoordinates` constructs an actual homeomorphism with **all** of `ℝ × ℂ` as source. Write `c = if b then 1 else -1`. Its explicit maps are

```text
d_b(y) = (c + i*y) / sqrt(1+y²),
λ(w)   = 1 / sqrt(1+‖w‖²),
point_b(y,w) = (λ(w) • d_b(y), λ(w) • w).
```

The target is the actual unit three-sphere in `ℂ²`, defined by the sum of the two squared norms, with the explicit open condition `0 < c * re(long)`. The proof establishes positivity of both square-root denominators and norm one of the direction. It does not use the product maximum norm as a Euclidean sphere equation. On the hemisphere the long coordinate is nonzero, and the inverse is precisely

```text
y = c * im(long) / re(long),
w = ‖long‖⁻¹ • short.
```

Both inverse identities and continuity are proved. In particular, no bound on the real height or the complex normal coordinate is assumed for this environment chart; approaching the missing great sphere is handled by the explicit unbounded inverse rather than an unjustified compact-source argument.

`CocoreHemisphereChart` then uses the actual signed coordinate interchange. For copy `b = true`, **both** the forward map and inverse use the original `KinkyPlumbing.signedSwap negative`, which is an involution preserving the sphere equation; this correctly undoes the conjugations for the negative sign. For `b = false` that map is the identity. `targetHemisphere` is the preimage of the preceding explicit hemisphere under the actual inverse signed map and the fixed Euclidean sphere-coordinate homeomorphism. Its openness is proved by continuity. Thus `isOpenEmbedding_chart` follows from an actual homeomorphism onto an actual open target, not merely from injection or a supplied source-condition hypothesis. `range_chart` identifies the entire target, and `chartHomeomorph_inverse` retains the full signed inverse formula.

The center signs match the original cut vectors: the port centered at `+1` gives `-1+i*y`; the port centered at `-1` gives `+1+i*y`. `scaled_cocoreDirection` proves their equality with the already frozen actual radius-`1/4` directions after scaling by four. `chart_restrict_cocore` is therefore pointwise equality with the existing `CutParentCocore.sphereCocore` under **the same** `CutParentBall.homeomorph`. The scalar normalization commutes with the actual signed swap; the true-copy proof includes that operation explicitly.

The two final image statements are substantive converse results. With

```text
cocoreBox = Icc (-3) 3 × closedBall (0:ℂ) (1/8),
```

`chart_mem_cocore_iff` recovers precisely that whole closed product from membership in the actual co-core range, using injection of the actual environment chart. `chart_image_cocoreBox` proves equality of the complete images. All height endpoints, normal-disk edges, both copy labels, and both plumbing signs are included. None is replaced by a center-point formula or a strictly smaller source window.

No mathematical blocker or source repair was found. These are genuine open environment charts containing each whole actual co-core image. The two charts are not asserted to cover the entire sphere, and their full unbounded images are not asserted disjoint. This batch does not establish a simultaneous ambient standard position for the two feet and the cut generator, an ambient isotopy, Kirby zero framing, preferred normal coordinates, or Casson-handle standardness.

## Fresh official verification

The gate started only after the frozen author's final **2 / 51** result was actually PASS. Its canonical dependencies require baseline 442; the current unified canonical verification at execution was the already passed later baseline 446. No mathematical proof source was migrated or changed for this check.

Reproduce from the workspace root:

```text
python3 research/cocore_sphere_chart_peer_review/verify.py
```

The peer checker deletes stale own objects, compiles `HemisphereCoordinates` to this review's own object directory, and compiles `CocoreHemisphereChart` against that fresh first object. No author object is used. Both complete-source logs are empty. All **51** public declarations are queried through the fresh second object, with no warnings and only `propext`, `Classical.choice`, and `Quot.sound`. The independent public scan, including the aliases and newly appended range statements, matches the complete frozen author list.

The actual recursively resolved import-header closure contains **5,042 source files**; hidden package directories are excluded. **5,083** source/configuration/manifest/checker hashes are unchanged before and after verification. Both freeze hashes match, and forbidden tokens and unresolved imports are absent. The official compiler is Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

See `evidence/verification.json`, `evidence/AxiomAudit.lean`, complete logs, environment, declaration list, before/after source hashes, and fresh object hashes for the reproducible evidence. The result is **PASS** for these two new sources and their 51 declarations; canonical dependencies are dependencies, not new independently reviewed author results in this batch.
