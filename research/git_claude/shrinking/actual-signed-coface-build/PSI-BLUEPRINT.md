# Blueprint — the actual boundary identification ψ (CL-ACTUAL-BOUNDARY-PSI, dispatch `74a9db1b9`)

Goal: `exists_actual_boundary_psi`, i.e. for each `s` a homeomorphism `ψ : actualBoundary s ≃ₜ BoundarySphere 1`
with

```
ψ (filledToSingle (outerIn a))              = parentOuter a                                  (whole torus)
ψ (filledToSingle (childPoint 0 (cofaceParam 0 a))) = cofaceParam 1 (signedTubeParam₀ (s xor true) (gauge rL rN a))
```

The gauge bits `rL rN` are COMPUTED by the construction (a per-sign table), not supplied. Then
`corrected_signed_framed_checkpoint` follows by the existing `framedFaceStatement_of_filledBoundary`.

## Shape of the construction

Build the inverse `Φ : BoundarySphere 1 → actualBoundary s` as an explicit continuous bijection. It is compact to T2,
so `Continuous.homeoOfEquivCompactToT2` gives ψ := Φ.symm. Φ is pasted on a closed cover of the target
`X = BoundarySphere 1 = P_X ∪ V_X`, where `P_X = {‖q‖ = 8}` and `V_X = D(8) × S¹_α`.

| target piece | Φ on it | status |
|---|---|---|
| `P_X = parentOuter(OuterTorus 1)` | forced: `parentOuter a ↦ filledToSingle (outerIn a)` = `lowerPoint (ballPoint (sideOf q) q v)`, `(q, v) = ((3/8)·a.1, phase(a.1)^{correction} · a.2)`, `correction = −2·(±1)` | CP1 (this round) |
| `W_X = T(Parameters)` | forced: `T a ↦` child cell `(a.2/2, r·e^{i a.1})`; its corner `‖a.2‖ = 2` is the folded tube point `lowerPoint (ballTube (t(a), r e^{i a.1}))` | CP1 (this round) |
| exterior `R_X = V_X − int W_X` | the Whitehead-link identification onto `lowerPoint(M-region off the open sub-tube)/fold` | CP1→CP2, below |

Well-posedness (proved in CP1): `‖(T a).1‖ = 4‖tubeChart(·).2‖ ≤ 2 < 8`, so the target coface misses `P_X`. On the
source side the coface already misses the parent torus (CP1 of the earlier packet).

## The exterior: one meridian disk on each side, then a ball

- **Target meridian disk** `Σ_X = D(8) × {π}`. At `α = π` both strands are straight: `WI = 1/4`, frame `AI = 0`,
  base `±1`, cross-section radius `8·wtr`. Slab `N_X = D(8) × [π−δ, π+δ]`. The rest
  `B_X = D(8) × [π+δ, 3π−δ]` is a ball containing W's clasp: hooks A and B in the window around `α ≡ 0`
  (`WhiteheadHookSliceGeometry` classifies the slices).
- **Source meridian disk** `Σ_Y` is the library's capped compression (`GeneratorCompression…`,
  `GeneratorWholeCompressionDisk.spanningDisk`):
  - the actual cut Seifert surface `{v = normalRadius·surfacePhase(q)}` (`GeneratorSeifertSurface.outsideCondition`,
    pair-of-pants phase);
  - the local Hopf band (`localCondition`);
  - two zero-child caps, i.e. two meridian disks of the coface.

  Its boundary is the corrected outer longitude. A product neighbourhood comes from the phase family
  `α_Y = arg v − arg surfacePhase(q)`, constant shifts of the same graph; on the tube `α_Y = Im w`.
- **E1 (slab map).** `N_X → N(Σ_Y)` is a product map in the phase coordinate. W's two straight pieces go to the
  coface collars over the two caps. **The gauge bits are read off here:**
  - `rL`: the strand-I direction against the cap's ribbon direction;
  - `rN`: the tubeChart frame against the caps' upper-semicircle orientation.
- **E2 (clasp ball).** `B_X → B_Y`, two balls, each with a clasp tangle whose arcs are forced. Reduce to explicit
  data near the tangle:
  - cut each side by its level disk through the clasp into two trivial tangles;
  - take explicit bridge disks and collars;
  - fill the complementary 3-balls with the library 3D Schoenflies (`WholeChartStraightening`) plus cone extension.
- **CP2 (glue).** Paste on `{P_X, W_X, N_X ∩ R_X, B_X ∩ R_X}`. Check every seam: `∂P_X`, `∂W_X`, the two slab faces,
  and the feet fold. Surjectivity uses `filledBoundary_eq_union`; injectivity is piecewise plus seams.

## First missing equations, in order

1. Explicit embedding of the phase product neighbourhood of the capped compression (from its `GeneratorCompression…`
   pieces) and its exact intersection with the coface collars.
2. The target slab map with exact W-strand parameters at `α = π` (from `tubeChart_arcI/arcIII`).
3. The clasp-ball identification (E2).

Honest scale: several thousand Lean lines over several checkpoints. No step is "automatic from S³".
