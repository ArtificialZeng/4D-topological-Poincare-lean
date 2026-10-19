# Compactly localized original model end pair

## Mathematical result

The closed original rectangular half-cap is compared with the original
combined half-ellipsoid on the **same original lower cone**. The lower map is
the compact collar extension from `eab87bae`; the cap map is the existing
rectangle/ellipsoid producer from `23583b59`. The complete closed attaching
face equation is proved and used to construct the adjunction homeomorphism.
No desired pair homeomorphism, end identification or lower extension is an
input. No positive-index/nonempty negative-sphere premise is added.

For `C : PositiveConeCompactCollar.Config`, `0 < ε`, `0 < D`, the endpoint is

```lean
boundedModelEndPairHomeomorph hk c ε hε C D hD :
  (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h) ≃ₜ
  (lowerCone hk c ε ∪ halfEllipsoid hk ε C.r₁)
```

Both sides retain their literal ambient Morse-model/time coordinates.
`boundedModelEndPair_lower` and `boundedModelEndPair_cell` state the maps on
the two original pieces. `boundedAttachingFaceHomeomorph` separately gives
the full closed-face homeomorphism, and `boundedAttachingFace_ambient`
identifies its ambient map with the compact lower map at every original
attaching-face point, including all corners.

The model map preserves and reflects the entire original time-zero end face;
the corresponding subtype homeomorphism is produced. It is the identity on
the original deep lower sublevel and on the lower cone outside the original
positive support radius. If a point moves, both its input and output satisfy

```text
morseNorm² + 2*time < B,   B = 2*ε + 2*C.outer² + D.
```

The ambient displacement on the original closed union has compact support.
For any physical radius with `B ≤ R²`, the same map restricts to an actual
homeomorphism of the portions inside the original `endRegion n R`.

## Existing smooth initial sublevel consumer

`boundedModelInitialHomeomorph` composes this new compact comparison with the
unchanged proved `coneRound` map, reaching the literal existing
`initialCone hk c ε C.r₁ δ R₀ R₁` at time zero. This is not a redefinition of
the smooth family. The zero-end face, deep lower fixedness and compact
displacement remain proved. The two-sided moved-point bound is

```text
Binitial = max B (2*ε + 2*C.r₁² + 2*δ).
```

Keeping the maximum avoids adding an unnecessary `2*δ` to the lower-collar
support bound. The second term is controlled by the already original
`hbig : 2*(C.r₁²+2*ε+δ) ≤ R₀²`. Consequently the existing original margins
`B < R²` and `R₀² < R²` imply `Binitial < R²`, as proved by
`initialQuadraticBound_lt_of_original_margins`.
`boundedInitialPhysicalHomeomorph` is the resulting actual bounded-region
homeomorphism, not a localization assumption.

`boundedOriginalCutInitialHomeomorph` has the source

```lean
lowerCone hk c d.δ ∪ Set.range (fun q : Cell k (n-k) =>
  (modelHandleMap hk d.E d.R (parameters d q).1,
   d.e * ((parameters d q).2 : ℝ) / 2))
```

and the literal target `initialCone hk c d.δ r δ R₀ R₁`. Its localization
configuration is constructed from `d.R*d.s`, `d.e*d.s/2`, `r`, and `L` using
only their scalar positivity/strict-radius bounds. The original `parameters`
and `modelHandleMap` are not replaced by independently chosen cells.

## Scope and consumers

- `BoundedAttachingFace`: preserved pre-audit full attaching-face proof;
  one redundant `change` tactic was removed without changing a statement.
- `BoundedModelAdjunction`: actual whole-pair and closed attaching-face maps.
- `BoundedModelRelative`: exact piece formulas, relative/end properties and
  two-sided physical bounds.
- `BoundedInitialComparison`: existing smooth initial sublevel and literal
  original CutData source.
- `BoundedModelSupport`: compact support and the exact initial maximum bound.
- `BoundedPhysicalRestriction`: original physical-region restrictions.

The next consumer is transport through the original native end chart and
simultaneous finite patching. That belongs to a separate worker. This package
does not prove whole-upper comparison, 2/3 cancellation, arbitrary Casson
standardness, DET, the proper cobordism product, or original Poincaré.

## Verification

Official Lean 4.35.0, existing pinned Mathlib/unchanged dependency objects.
Actual fresh compilation and full owned-declaration axiom/safety audit are
recorded in `verification.json`, with exact commands/hashes and retained
failed attempts. `Audit.lean` enumerates generated/private declarations too,
allows only `propext`, `Classical.choice`, `Quot.sound`, and rejects custom
axioms, unsafe, partial and implemented-by declarations. No independent
semantic review or whole-project rebuild is claimed.
