# Actual original regular-foot compensated halfcorner

Status: AUTHOR_VERIFIED, mathematics frozen. No independent semantic acceptance or original-theorem completion is claimed. Exclusive scope `research/git_codex/actual_regular_foot_halfcorner/`; no Git/index/Engine or outside-source writes. No unchanged dependency/library was rebuilt.

## Exact final producer

```lean
Poincare4D.ActualRegularFootHalfcorner.exists_original_regular_foot_halfcorner
  (R : OriginalRealization U) (n : ℕ) (p : P)
  (hp : R.bottom_function p = R.inputs.level n) :
  Nonempty (OriginalFootHalfcornerData R n p)
```

The only mathematical final inputs beyond the original ambient topology/manifold assumptions are SAME original R, its original stage n, its original physical-bottom point p, and hp. There is no given MorseChart, local chart, tube, boundary-handle embedding, desired map, field, clearance, flow, exchange homeomorphism or smooth closed-box atlas premise.

The produced record internally chooses a genuine smooth regular product `chart : FootCoordinates P`, with `p∈chart.source`, `(chart p).1=level n`, and `(chart y).1=R.bottom_function y` throughout the actual chart source. Original bottom regularity is derived from `R.inputs.bottom_regular n` and the true original buffer inequality. The actual DG regular-coordinate theorem is used on boundaryless P, not falsely on the native halfspace W.

It selects radius δ>0 and proves the **whole** wide compact box

```lean
WideFootBox a z δ = Icc (a-2*δ) (a+2*δ) × Metric.closedBall z (2*δ)
-- a = R.inputs.level n, z = (chart p).2
```

is in the true `chart.target`; `wideFootInverse` is continuous and a genuine closed embedding of that whole box into the SAME P. Target containment is produced from the open target neighborhood of chart p, choosing δ=r/4 and using the product maximum metric.

It independently produces `e : unitInterval` with `0<e`, `e<1`, `e≤δ`, using compactness of the entire wide base and the actual open original bottom germ neighborhood. The private supplier reuses the existing compact-uniform-time argument with the additional δ cap; it does not assume a desired inward containment. The original `R.data.bottom_form` supplies the exact function value.

## Actual map and all output laws

Let η∈[-δ,δ], z'∈closedBall(z,δ), t∈unitInterval. The returned `map` has an exact `formula` field:

```lean
Ψ ((η,z'),t) =
  bottomHalf U (wideFootInverse chart a z δ) e
    (((a+η-e*t/2,z'),t))
```

The displayed inner pair is the genuine subtype value constructed by `compensatedFootParameters`; its membership in the wide box is proved. Source coordinates are literal original vectors, without rescaling or changing p, R, n, the original function or physical ends. The actual native time of Ψ is e*t/2. The record provides:

- `embedding : IsClosedEmbedding map` on the **entire closed five-dimensional** domain `(Icc(-δ)δ × closedBall(z,δ)) × unitInterval`.
- `wide_target`, `wide_embedding`, and `base_in_source`: actual wide chart-target containment and actual inverse-base source containment.
- `in_bottom_neighborhood : ∀q, map q ∈ R.data.bottom_neighborhood`.
- `height : ∀q, R.function (map q) = R.inputs.level n + q.1.1.val`. The boundary coordinate subtracts e*t/2 and the actual original inward germ adds exactly e*t/2.
- `bottom_iff : ∀q, map q ∈ range(bottom U) ↔ q.2=0`.
- `avoids_top : ∀q, map q ∉ range(top U)`.
- `zero`: on t=0 the map is exactly `bottom U (chart.symm(a+η,z'))`, preserving the original inverse coordinates.
- `center`: at η=0, z'=chart(p).2, t=0, its value is exactly original `bottom U p`.

The full embedding is the composition of the existing genuine `isClosedEmbedding_bottomHalf` with the proved actual shear-parameter closed embedding. Positivity of e recovers the time coordinate, and the original chart inverse recovers the boundary coordinates. The real compactness and inherited subtype topologies are used throughout.

## Actual checkpoints and kernel evidence

Official tool: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.

- Basic original regular-coordinate supplier first actually compiled in `OriginalRegularFootCoordinates-001` (exit0), before expanding the box/native construction.
- Final `build/OriginalRegularFootCoordinates-003.json`: exit0, current source stable; UTC `2026-10-20T13:36:15.640903+00:00` to `2026-10-20T13:36:25.694198+00:00`. Its log contains one harmless unused-section-variable linter warning; it is not empty.
- Final `build/ActualRegularFootHalfcorner-003.json`: exit0, **empty log**, current source stable; UTC `2026-10-20T13:39:20.870071+00:00` to `2026-10-20T13:39:37.403892+00:00`.
- First ALL-owned `build/Audit-001.json`: exit0; UTC `2026-10-20T13:40:13.603490+00:00` to `2026-10-20T13:40:24.597101+00:00`. All **61** declarations owned by both mathematics modules are automatically discovered: `OriginalRegularFootCoordinates` 10; `ActualRegularFootHalfcorner` 51. This includes private compactness, generated subtype proofs, the record, all projections/constructors/recursors and generated proofs. All transitive axioms are subsets of only `propext`, `Classical.choice`, `Quot.sound`; owned axioms/unsafe/partial/implementedBy are rejected.
- `build/Probe-002.json`: the now-valid public endpoint API probe also exit0, current source stable. Probe declares no mathematical constants and is not counted as a third mathematical module.

Successful final source/environment/log/object bindings were independently checked by the local freeze script; all matched. Historical failed attempts and earlier successful smaller checkpoints are retained truthfully, without treating their earlier source hashes as current-source verification. The first API probe had unknown inherited-field names; its exact original text is retained in `historical/Probe-001.lean.txt`. The only failed mathematical repairs were a typed PartialDiffeomorph inverse-equality rewrite and local continuity/subtype elaboration, with no strengthened final hypothesis.

## Scope boundary and immediate consumer

This is a genuine **single regular-foot local compensated corner**, not a full relative index1 (5,4) handle. It does not produce a connecting embedded arc or whole 4D arc tube, glue two feet to a global carrier, implement a relative handle exchange, establish π₀ injection, or claim Whitney/DET/cancellation/product.

The chosen product chart is smooth, but a canonical smooth manifold-with-corners structure/diffeomorphism on the complete closed-box subtype has **not** been added or claimed. The proved map conclusion is the genuine closed topological embedding plus the exact native formula and geometric laws above.

Root owns the next global tube/foot compatibility task. A disjoint DS consumer will, from an actual retained foot, derive the exact retained preimage `0≤η`; that statement is not part of this frozen module and is not assumed here. I will not duplicate it.

Current mathematical source SHA256s:

- `OriginalRegularFootCoordinates.lean`: `78967ea2fc4a4a2c8bd2a186c592ddb2e40969edc33725cd958691989daf2df5`.
- `ActualRegularFootHalfcorner.lean`: `3b45093c75b25802782f47c15215231f2b6ea41f956c5b5cf86f896b5f6fc64f`.

The source-manifest pins current own sources and the exact imported object resolution. `host-files.txt` excludes local objects and `.gitignore`, while preserving raw successful and historical receipts/logs.
