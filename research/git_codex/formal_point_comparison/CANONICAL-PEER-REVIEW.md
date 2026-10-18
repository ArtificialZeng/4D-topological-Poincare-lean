# Canonical point inverse and contraction naturality

Verdict: no semantic defect found in the three complete new sources.
This is a bounded nonauthor semantic review with inspection of saved author
execution records, not a new compilation or full dependency audit.

## Exact reviewed source and evidence

Paths are relative to this directory; hashes are SHA-256.

| Source | Hash | Successful author record |
|---|---|---|
| `inverse_uniqueness/PointInverseUniqueness.lean` (126 lines) | `6203035292251323e885cef91e0bf61dc8544621fd0c09295188c8f042081ddf` | `inverse_uniqueness/build/uniqueness-03.json` and `.log` |
| `canonical_inverse/CanonicalPointInverse.lean` (136 lines) | `f9337c3616aa5029474373b0d25f4569daf8b723a28ad4f9935f2d67418b7458` | `canonical_inverse/build/canonical-02.json` and `.log` |
| `contraction_naturality/AmbientContractionNaturality.lean` (68 lines) | `e6919414f39d3e968de4c4889a9e69c4ec6fb2946b96c7c1d1807da87f90b60b` | `contraction_naturality/build/AmbientContractionNaturality-002.json` and `.log` |

All three current hashes match these official Lean 4.35.0 exit-0 receipts.
Their logs have no warning/error diagnostics, and all printed endpoints use
only `propext`, `Classical.choice`, `Quot.sound`. The earlier uniqueness-02
success has a different source hash and an unused-section-variable warning;
it is not the final-source evidence used here.

## Actual uniqueness and quotient descent

`PointInverse` contains actual source membership for both the original
formal representative and the produced ambient differential, and equality
of their values on one uniform zero-fibre neighborhood. It contains neither
desired regular-germ equality nor a moving-base agreement certificate.
`exists_point_inverse` supplies this relation from the existing actual local
inverse producer.

`exists_uniform_origin_agreement` restricts the original whole-section
agreement source along the fixed-zero-fibre map. Compactness of the parameter
space then produces one spatial tube for all original parameters. Thus
`point_inverse_unique` can intersect three actual open neighborhoods and
compare the paired differential values there. Their second coordinates give
literal regular-family equality on that common open set, which is exactly
the existing regular spatial germ relation. No false passage from fixed
fibre equality to formal moving-base equality occurs.

`representativeInverse` selects only a previously proved local inverse.
Its invariance under `UniformlyAgree` is proved by the above uniqueness,
and `pointInverse` uses `Quotient.lift` on the original formal quotient.
There is no new carrier and no assumed choice-naturality.

## Retraction and continuous parameter naturality

`pointInverse_regularDifferential` applies to every original regular germ.
Its representative-level input is genuinely established: an actual uniform
origin neighborhood is produced inside the selected ambient differential's
source, so the original regular representative is a `PointInverse` for its
own differential. Uniqueness and quotient induction then yield the literal
identity `pointInverse (regularDifferential g) = g`.

For arbitrary continuous `q : C(B,A)` between compact Hausdorff parameter
spaces, `pointInverse_relation_reparam` constructs a fresh source tube for
the selected differential of `g.reparam q`, intersects it with the original
inverse witness, and uses actual paired evaluations. It does not assume the
two independently selected differential sources are equal. This proves
`pointInverse_reparam` on the original quotients, including noninjective maps.

`contract_reparam_agrees` uses the actual left representative's open source
and whole section. The literal equation between `parameterTotal` and
`shiftedPoint` transports its source membership and values to the right.
`contractGerm_reparam` then applies the already proved representative-choice
independence to a convex representative. Unlike the point-inverse results,
this theorem needs no compactness or Hausdorff assumptions on either
parameter space, and no injectivity of the parameter map.

## Smallest next interface and remaining risks

The existing carriers support a simplicial map with the precise shape
`formal (E := E) E E {0} ⟶ LashofRegularGermSSet.regular E E {0}`.
Set its degree component to `pointInverse` on
`LashofRegularGermSSet.Parameter n.unop`; naturality is exactly
`pointInverse_reparam` with `parameterMap f.unop`. Coordinate simplices are
compact Hausdorff. Extensionality and `pointInverse_regularDifferential`
then prove `differential E E {0} ≫ inverse = 𝟙 _`.

This is a minimal implementation suggestion, not an additional typechecked
result of this review. The opposite composite is not asserted equal to the
identity. A homotopy equivalence still requires actual simplicial homotopy
data: transport the natural time-family along the coordinate simplex's
time map for each simplex of `Δ[1]`, check all simplicial maps, and join the
two contractions using their proved common normalized endpoint. Merely
having separate parameter-family paths or the strict retraction is not
that proof. The results remain at the original point `{0}` in `E`; no larger
spatial region or general manifold comparison follows without further work.

The reviewer authored the consumed ambient contraction, its descent, and
earlier formal reparameterization APIs. They are excluded from independent
review here; only their needed interfaces were used. No proof source, Git
state, old object, or build environment was changed.
