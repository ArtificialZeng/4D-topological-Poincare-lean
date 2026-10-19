# Actual original bounded end-pair consumer

## Closed mathematical interfaces

This package consumes the proved compact model comparison `89c4244c` and the
actual DS073 scalar producer `bfd06e64`. It does not repeat either proof.
The public bottom/top results take only the **same original**
`A : JointRoundings F c η` and an original critical point `p`.

`selectedScales A` invokes `joint_compact_collar_scale_input` internally.
The original cut parameter datum is precisely `A.cut.d (.inr (.inl p))` or
`A.cut.d (.inr (.inr p))`. Its radius positivity follows from the original
`cut.R_eq`, and its physical cut agrees with `q.ε` using `cut.δ_eq`,
`A.cut_eq` and `A.ratiosB/T`. No new radius, depth, configuration,
homeomorphism, crossing conclusion or end identification is a public input.

### Actual model pairs

- `bottomModelHomeomorph` / `topModelHomeomorph`: literal original cut-source
  (original `parameters` and `modelHandleMap`) onto the actual existing
  `initialCone` at the same physical cut and the existing smoothing scales.
- `bottomPhysicalHomeomorph` / `topPhysicalHomeomorph`: restrictions to the
  SAME original `endRegion 4 q.R₂`, with no support inequality left to supply.
- `bottomModel_end_iff` / `topModel_end_iff`: full zero-inward-time equivalence.
- `bottomModel_deep_fixed` / `topModel_deep_fixed`: pointwise identity below
  an explicitly selected depth, with no separately supplied collar depth.
- `bottomModel_outer_fixed` / `topModel_outer_fixed`: identity on and beyond
  the original R₂ quadratic boundary.
- `cut_parameter_mem_region`: every point of the ENTIRE original cut cap lies
  inside this physical region; the restriction does not truncate that cell.

The exact initial support bound is the prior proved maximum. The DS073 bound
controls its lower-collar term; the original rounding `big` condition controls
the cone-rounding term. Thus no strengthened numerical feasibility condition
has been introduced.

### Transport to the same actual capped W

`nativeBottomPoint` / `nativeTopPoint` use the ORIGINAL `F.bottom.D` /
`F.top.D` chart and the actual physical times `t` / `1-t`.
The original R₂ bounds place the whole coordinate region inside the original
chart source and original physical interval. Continuity and injectivity are
proved. Under the original Hausdorff hypothesis `[T2Space P]`, compactness
then gives actual embeddings into the same capped W. There is no missing
root-neighborhood assumption and no presumed native inverse.

`nativeBottomPairHomeomorph` / `nativeTopPairHomeomorph` transport the actual
physical model pair. They preserve and reflect original bottom time zero /
top time one, and retain pointwise deep fixedness in W.

`nativeBottomSource_original_cell` / `nativeTopSource_original_cell` are
literal parameter equalities with the original complete `bottomHalf` /
`topHalf`, original closed handle, original extent and original cut
`parameters`. Whole-original-cell inclusion is proved.

`bottom_native_original_value` / `top_native_original_value` prove that the
unchanged original g on the entire physical region equals the original
Morse normal form plus inward time. The proof uses the actual original
box range and `BottomFamily.value` / `TopFamily.value`, not a new normal-form
hypothesis on a larger neighborhood.

`nativeBottomSource_range_eq` / `nativeTopSource_range_eq` identify the source
as the original g-lower sublevel inside the original physical chart region
UNION the ENTIRE original cut half-cell. `nativeBottomTarget_range_eq` /
`nativeTopTarget_range_eq` identify the target as that SAME chart-region image
INTERSECT the unchanged actual smooth s=0 sublevel.

The final `nativeBottomLiteralPairHomeomorph` /
`nativeTopLiteralPairHomeomorph` therefore have those literal sets in W as
their types. They are not merely a named Prop or an unlabelled replacement
model. The definitions accept only A and p (plus ambient original classes).
Indices 0 and 4 and empty bottom/top strata are retained.

## Verification and remaining scope

Official Lean4.35.0, unchanged pinned Mathlib and inherited proof objects.
`verification.json` records final fresh source builds and the all-owned
transitive-axiom/safety audit. Generated/private declarations are included;
only propext/Classical.choice/Quot.sound are allowed, and custom axioms,
unsafe/partial/implementedBy are rejected. No independent semantic review
or full-project rebuild is claimed.

Next: finite original-chart pasting with the original interior-stratum
comparison and comparison to the ENTIRE original upper sublevel. This
package does not prove that global comparison, 2/3 cancellation, a proper
product, arbitrary Casson standardness, DET or the original Poincaré theorem.
No architecture, progress percentage or other worker source was changed.
