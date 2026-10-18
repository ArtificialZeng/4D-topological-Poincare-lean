# General-target point comparison: bounded nonauthor milestone review

PASS for the four exact sources below. The first is corridor's quotient inverse; the other three are the root's general-target assembly. All four bodies were read in full, and current source hashes were matched to the existing successful official Lean 4.35.0 records. No source was rebuilt, no old library was re-audited, and no author file was changed.

The reviewer did not author these four targets. The reviewer did author the local realization prerequisite `ManifoldLocalPointInverse` and the `KanHomotopyJoin` prerequisite, and participated in earlier Euclidean-target inverse proofs. Those sources are not independently re-reviewed or re-certified here. Root separately reviews the new local realization. This is an internal, scoped nonauthor review, not an opposite-Claude or full-closure audit.

| Exact source | SHA256 | Successful receipt |
| --- | --- | --- |
| `manifold_quotient_inverse/ManifoldPointInverse.lean` (251 lines) | `e8e180dde4214f6b05e3d90c70b4b0e5ef6e6e848f25f34482464d159e5d7a69` | `manifold_quotient_inverse/build/ManifoldPointInverse-002.json` |
| `manifold_equivalence/ManifoldCanonicalNormalization.lean` (77 lines) | `abe20aa83f2cf9dd2cf0793696a817388e6e92e8a91c065af6f697c8edc41755` | `manifold_equivalence/build/ManifoldCanonicalNormalization-002.json` |
| `manifold_equivalence/ManifoldSimplicialPointInverse.lean` (44 lines) | `420f5657bc6a6eb037cd3e83eba1701ff2a4daa47e11db392ed8d23b88ff7f85` | `manifold_equivalence/build/ManifoldSimplicialPointInverse-001.json` |
| `manifold_equivalence/ActualManifoldPointEquivalence.lean` (68 lines) | `4bbbb95c474621d648f2c956cb4b1b72ad8427df96c7b27c96fa4352f0ea93a2` | `manifold_equivalence/build/ActualManifoldPointEquivalence-001.json` |

## Exact mathematical scope

The source is the original Euclidean model E at the original closed singleton `{0}`. E is a finite-dimensional real inner-product space. The target Q has only its given topology and `ChartedSpace E Q`; the reviewed theorem does not add `T2Space Q`, a common target chart, a globally defined base map, or a given regular realization. The quotient inverse is natural for arbitrary continuous maps between compact Hausdorff parameter spaces. Applying this to the existing coordinate simplex parameters yields the original formal and regular germ simplicial sets.

The final theorem provides one actual simplicial map r in the reverse direction and genuine `SSet.Homotopy` data for both composites with the differential. The regular composite is already strictly the identity. This is a two-sided simplicial homotopy inverse at the source origin for arbitrary same-model Q, not a global S2, arbitrary-source-manifold, whole-cell, DET, or unconditional Poincaré result.

## Quotient inverse and its actual source conditions

`PointInverse` contains only one original open neighborhood, both actual zero-fibre source memberships, and equality of the original ambient physical-pair values. It contains no desired germ equality or moving-base formal agreement. `exists_point_inverse` actually calls `LashofFormalPointManifoldLocalInverse.exists_regular_point_inverse`; the realization is produced, not repackaged as an input.

`exists_uniform_origin_agreement` takes the original whole-section `UniformlyAgree` witness. Pulling its true open source back along `(a,y) ↦ (a,0;0,y)` and using compact A produces one common original y-neighborhood. `point_inverse_unique` intersects this neighborhood with the two realization neighborhoods. The actual differential-pair formula gives equality of their Q×Q values, whose second components supply the original regular `AgreeNear` witness. No target coordinates are used.

`pointInverse` is an actual `Quotient.lift` on the unchanged formal germ relation, with representative independence proved by this uniqueness argument. The strict regular-side retraction uses the original g as a realization of its actual differential: `exists_uniform_differential_origin_source` produces a common source for that selected differential; the two required memberships then coincide and the value equality is reflexive. Arbitrary representative domains remain allowed.

For reparametrization, the proof does not assert that a newly chosen differential source is literally the old source's inverse image. `pointInverse_relation_reparam` constructs a fresh common origin neighborhood for the actual selected `ambientDifferential` of `g.reparam q`, intersects it with the old inverse witness, and compares values using the actual pair formulas. Quotient uniqueness then proves `pointInverse_reparam`; no choice-naturality premise is supplied.

## Same canonical endpoint and simplicial assembly

`ManifoldCanonicalNormalization` really uses the same quotient-defined `pointInverse F`. Its locally constructed regular g is identified with that canonical value using `pointInverse_eq_of_point_inverse` and its actual source/value witness. The differential's base domain is shrunk to a real ball to enable contraction, while its second physical tangent point remains ambient. The zero-fibre equality is used only after the actual contraction: the existing normalized-endpoint theorem applies the exact endpoint formula `(x,y) ↦ (0,y−x)` and an open source about the whole diagonal. The proof does not infer equality of the original moving-base germs from zero-fibre equality.

`ManifoldSimplicialPointInverse` uses the unchanged formal/regular carriers. Its naturality invokes the proved arbitrary continuous-parameter naturality for `parameterMap f.unop`. This covers every simplex-category arrow, including all degeneracies. Degreewise strict retraction proves the strict equality of simplicial maps.

In `ActualManifoldPointEquivalence`, let a = r ≫ d. The normalized endpoint equality gives `a ≫ normalizer = normalizer`. Precomposing the genuine contraction `id → normalizer` by a therefore yields a genuine homotopy `a → normalizer`. Joining this with the original `id → normalizer`, in the actual already-Kan formal target, produces `a → id`. This uses the actual outer/inner Kan horn construction in the mapping simplicial set; it does not silently reverse the simplicial interval or assume an inverse homotopy. The other homotopy is the literal constant homotopy after strict `d ≫ r = id`. The final existential uses this exact r for both sides.

## Compile evidence and limits

The matched successful records are `ManifoldPointInverse-002`, `ManifoldCanonicalNormalization-002`, `ManifoldSimplicialPointInverse-001`, and `ActualManifoldPointEquivalence-001`. Their logs contain only the terminal standard-three-axiom output: respectively 6, 1, 2, and 4 queries, each exactly `propext`, `Classical.choice`, `Quot.sound`, with no source diagnostics. This review reuses these recorded author compilations; it is not an independent fresh build or a native all-owned census.

The earlier failed `ManifoldCanonicalNormalization-001` is excluded. Its unresolved helper name was fixed by qualifying the already-existing namespace; the successful -002 source is the exact hash listed above. No failed receipt, intermediate sorry-dependent query, or old target is counted as acceptance evidence. No mathematical defect or required source correction was found in the reviewed final four sources.
