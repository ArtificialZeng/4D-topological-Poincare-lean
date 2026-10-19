# Original common-cut end pair comparison

## Accepted prior checkpoints

* `295bbf4e`: actual four-dimensional counterexample to the overstrong all-closed-lower-fixed auxiliary requirement; explicit physical cone-rounding ambient homeomorphism; exact `s=0` sublevel equation.
* `4bedaee8`: physical-ceiling and deep-fixed cone comparison; exact original CutData rectangular range and original D.χ coordinate formula; complete original lower normal collar.

## New proved main endpoint

`OriginalCutInitialComparison.originalCutInitialHomeomorph` produces a homeomorphism

```
(lowerCone hk c d.δ ∪ range (fun q =>
  (modelHandleMap hk d.E d.R (parameters d q).1,
   d.e * ((parameters d q).2 : ℝ) / 2)))
    ≃ₜ initialCone hk c d.δ r δ R₀ R₁
```

The source uses the **literal original common-cut parameter maps**, and the target is the zero sublevel of the already proved physical end family at `s=0`. No desired pair comparison is an assumption. The lower cut is `d.δ` on both sides; smoothing width `δ` is a different parameter and is not conflated with that cut.

The proof consumes the independently proved positive-cone gauge checkpoint `c4e2d93a`. It normalizes the entire filled cap by its negative disk coordinate, extends the actual positive-cone isotopy over the original lower normal collar, proves the two maps agree on every point of the full attaching face, and applies the existing adjunction lower-equivalence and realization theorems. This formally constructs the full model union comparison.

`modelInitial_end_iff` proves exact preservation and reflection of the original time-zero end face. `modelInitial_deep_fixed` proves pointwise identity on the original deep lower sublevel. `modelEndPair_lower` and `modelEndPair_cell` state the exact maps on each quotient piece. All cases include index `k=0` without deleting the zero disk or adding an artificial nonempty negative sphere hypothesis.

## Exact remaining localization gap

The consumed gauge is the **raw global radial isotopy**. It is not compactly supported. Therefore this checkpoint alone cannot be glued into the original D.χ box or claimed to preserve an arbitrary physical upper ceiling. The separate compact radial collar producer must first replace its lower-cone family, agreeing with the raw endpoint on the source rectangle and becoming identity outside a bounded positive radius. Then the already proved lower/cap attaching equation and quotient gluing can be reused, followed by original native-chart and finite disjoint-box patching.

In particular, the original actual `WholeUpperComparison` has not yet been produced, and the original four-dimensional topological Poincaré theorem has not yet been fully formalized. The existing WholeUpperComparison contract requires deep fixedness and is unchanged. The earlier full-lower-pointwise demand was an overstrong auxiliary specification, disproved in the first checkpoint; neither the original theorem nor its hypotheses was weakened.

## Module roles

* `LowerDepthExtension`: explicit lower isotopy extension via true collar depth, joint continuity, deep fixedness and zero-end trace.
* `FilledCapCoordinates`: complete positive-cone / negative-disk coordinate homeomorphism.
* `CapTransport`: filled-cap transport, rectangular/ellipsoid restriction and exact full attaching-face compatibility.
* `ActualConeCapComparison`: instantiation by the actual proved gauge, leaving no isotopy or extension premise.
* `CapAttachmentBoundary`: full lower/cap intersection characterization, exact attaching-face representation, compactness and closedness required by the quotient realization.
* `ModelEndPairAdjunction`: actual full literal-rectangle union comparison via adjunction spaces.
* `ModelEndPairRelative`: exact lower/cell formulas, zero-end equivalence and deep lower fixedness.
* `OriginalCutInitialComparison`: complete original parameter-union to existing smooth initial sublevel comparison.

## Numerical consumer sent to root / DS072

Use one finite-family producer to select common cut `q_i.ε` and original `d_i.δ=q_i.ε`. Each original CutData may be selected with the extra tiny bound `Rold²*s²+eold*s < min margin (q_i.R₀²/64)` because `exists_cutData` permits any positive residual bound. For compact localization choose outer positive radius L with

```
max(q.r², sourcePositiveEnergy) < L² < q.R₂²/2 - q.ε
```

and positive collar depth D with `2*q.ε+2*L²+D<q.R₂²`. The numerical gap follows from existing q.big and the tiny source bound; no unsupported `2*R₀<R₂` strengthening is required. The original base and physical extent are retained. The final scalar inequalities and bounded-cone consumer remain to be formally connected.

## Validation

Official Lean 4.35.0, pinned Mathlib environment, no old-library rebuild. Every mathematical module has a fresh zero-warning successful receipt. Audit enumerates every declaration owned by all 14 mathematics modules, including generated/private declarations, rejecting custom axioms, unsafe, partial and implementedBy declarations and allowing only `propext`, `Classical.choice`, `Quot.sound`. Failed local elaboration attempts remain recorded. The final source hashes and latest receipts are listed in `verification.json`.
