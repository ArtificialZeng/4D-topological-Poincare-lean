# CL-ACTUAL-SIGNED-COFACE CP2 — framing obstruction (target quarantined, not weakened)

**Claim.** `SignedFramedWhiteheadCheckpoint` (contract `3a9f383b`) is false for both signs and every choice of the two
constant gauge bits. The obstruction is the framing integer of the parametrized solid torus. The actual coface carries
the preferred zero framing. The concrete target built on `BingShrinking.Whitehead.tubeChart` carries framing ±2.

## The invariant

Let `e : Real.Angle × closedBall (0:ℂ) 2 → S³` be an embedding, with `S³ = boundarySet 1` (a 3-sphere, ∂ of a bidisk).
Define `fr(e) := lk(e(·, z₀), e(·, 0)) ∈ ℤ` for any `z₀ ≠ 0`. It is independent of `z₀`, because rotating `z₀` around 0
gives disjoint isotopic longitudes. A homeomorphism `H` of `S³` preserves `|lk|`, since it induces an isomorphism
`H₁(S³ − K) ≅ H₁(S³ − H K)`.

If CP2 held, then `H ∘ actualCoface s = cofaceParam 1 ∘ signedTubeParam s ∘ parameterGauge rL rN` on all parameters.
That would force `|fr(actualCoface s)| = |fr(target)|`:

- The gauge maps `u ↦ ±u` and `z ↦ z` or `z̄` only reparametrize the longitude and the core. They keep `|fr|`.
- The `s = true` conjugation is the restriction of the ambient homeomorphism `(b, n) ↦ (b̄, n)` of `S³`. It also keeps `|fr|`.

## Actual side: `fr = 0` (either sign)

The core `u ↦ actualCoface s (u, 0)` and a longitude `u ↦ actualCoface s (u, z₀)` are the boundaries of the two child
product disks `{base = 0} × D²_normal` and `{base = (R₀/2)z₀} × D²_normal`. Their images under the actual cap are
disjoint, because `cap` is injective. Their interiors lie in the interior of `CompactHandle 1`, by the same IOD
argument as `finitePair_childPoint_mem_boundary` run in the other direction. They are locally flat, since they are
images of flat disks under the open child chart. Hence `[longitude] = 0` in `H₁(B⁴ − D₀) ≅ H₁(S³ − core) ≅ ℤ`, so
`lk = 0`.

A cross-check in the reference cancellation (`SingleKinkCancellation.cancellation_cell(_normal)`: child cell
`(z, w) ↦ (diskShift z, w)`): the coface is `Disk × S¹_w`, the core and longitude are fibres `{pt} × S¹_w`, and
`lk = 0`. This is exactly Freedman's preferred zero framing (footnote 8). It needs no knowledge of the opaque
`finitePair` witness.

## Target side: `|fr| = 2` (exact count, via the existing Lean spanning map)

`WhiteheadSpanningDisk.lean` proves `spanMap '' spanEdge = range (fun u => tubeChart (u, 0))` (`spanMap_image_spanEdge`).
So `Δ := spanMap|spanDomain` is a singular 2-chain in `V ⊂ S³` (`‖w‖ ≤ 1/4`) whose boundary is the target core. Hence
`lk(ℓ, core) = ℓ · Δ` for any longitude `ℓ`. Take `ℓ(u) = tubeChart (u, 1)`, which is `ζ₀ = 1`.

- **Arc I.** The core is `WI`, the frame is `e^{i·AI}`, and `cj = false`. Arc III has core `−WI`, frame `e^{i(π+AI)}`,
  `cj = true`. On both arcs the offset `wtr·e^{iAI}` (resp. `−wtr·e^{iAI}`) is never a negative (resp. positive) real
  multiple of `WI`, since `AI` and `arg WI` both lie in `[0, π/2]`. So `ℓ` misses its own sheet.
- **Overlap window `|θ| ≤ 16/128`.** There `ℓ` has `Im w = ±(1/4 + 1/256)` or `Re w = ±(1/4 + 1/256)`, so it misses the
  other sheet.
- **Hooks.** The pushoffs are the concentric scaled half-ellipses `d = 1/4 + 1/256` (`PolarData.toFun'` with
  `Im ζ₀ = 0`). They lie outside the cap regions, because `k := 4d > 1` gives `k² cos²φ ≤ 1 − k² sin²φ` false. Each
  meets the other sheet exactly once, at its tip:
  - hook A tip `(16/128 + 1/8192, 0)` on the imaginary sheet `s' = θ`;
  - hook B tip `(−16/128 − 1/8192, 0)` on the real sheet `s' = θ + 2π`.
- **Signs.** Both intersections are transverse. In coordinates `(θ, Re w, Im w)`, with `Δ` oriented by `(s', t)`:
  - at A, `n = (0, −1/4, 0)` and `ℓ' = (0, −κH·d, 0)`, so the sign is +1;
  - at B, `n = (0, 0, 1/4)` and `ℓ' = (0, 0, κH·d)`, so the sign is +1.
  These are the two ends of the single clasp. Clasp ends always have equal signs, as the standard half-plane model shows.

So `|fr(target)| = 2 ≠ 0`.

**Independent numerical check.** `cp2_framing_gauss.py` evaluates the Gauss linking integral in an untwisted ℝ³ model
(fibre control gives 0). The result is lk = 2.00 for tube radii 1/16, 1/32, 1/64 (N = 8000/16000) and for longitudes
`ζ₀ = 1, i, −1, e^{0.7i}`. See `cp2-framing-gauss-output.txt`.

`cp2_framing_twist.py` (`cp2-framing-twist-output.txt`) applies the source twist `ζ ↦ e^{iku}ζ` and finds
`lk = 2 − k` exactly, with k = 2 giving 0.

## Proposed corrected target (root decides; the contract is NOT changed here)

The zero-framed chart is `tubeChart₀ (u, z) := tubeChart (u, (u.toCircle : ℂ)^2 * z)`.

- It is a fixed integer source twist. Its image set equals that of `tubeChart`, and it preserves the closed disk of
  radius 2.
- `signedTubeParam` would use `tubeChart₀`. The two constant gauges stay as they are.
- This twist is part of the TARGET's definition: it is the Seifert-framing correction of the prototype chart, not a
  gauge or a fibre twist of the source.

Unverified, and needed after the framing fix: whether the clasp chirality matches the contract's convention
(`false` = positive ↔ un-conjugated `tubeChart`). That requires the actual explicit plumbing orientation and is not
claimed either way.

## Consequence for the prototype tower (for root)

`rotChart = tubeChart ∘ rotSrc` iterates the ±2-framed chart. Stage 1 as a set is unchanged by the correction, but
stages `n ≥ 2` are ±2-twisted Whitehead doubles, not the zero-framed doubles of the actual Casson stages. Any
identification of actual `X_n` with prototype `rotStage n` needs the zero-framed chart.

CP1 (`e33e1bf1`) is unaffected.

## Addendum: the stage-2 knot type separates the two towers

`rotSrc` is a constant rotation of the longitude, `x ↦ (x.1 + rotA, x.2)`, with no twist. So `rotChart` has the same
framing ±2 as `tubeChart`.

The prototype stage-2 core is the image of the Whitehead pattern under the stage-1 parametrization. It is therefore the
±2-twisted Whitehead double `D(U, ±2)` of the unknotted stage-1 core: a twist knot with four half-twists, i.e. `5₂` or
`6₁`. That is a nontrivial knot in S³.

The actual stage-2 core, the grandchild coface core inside the child coface, is the zero-framed double `D(U, 0)`. That
is an unknot.

So the nested pair `(stage 1, stage 2)` of the prototype is not equivalent to the actual pair under any homeomorphism
of S³. This holds independently of parametrizations, which matters for any consumer that transfers prototype results
to the actual `X_n`.

A zero-framed prototype would iterate `tubeChart₀ ∘ rotSrc`, i.e. insert the source twist `(u, z) ↦ (u, e^{2iu} z)`
between stages. Stage 1 is unchanged as a set; stages `n ≥ 2` change.
