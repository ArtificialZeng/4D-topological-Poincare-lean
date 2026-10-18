# Independent semantic review — formal spatial germ carrier milestone

**PASS, limited to the four completed sources below.** All four current bodies were read; their SHA256 values match the existing successful author whole-source compile records. No mathematical/specification defect was found in this carrier/reparameterization/restriction milestone. No source was modified and no compiler or old-library audit was rerun. Existing author official4.35 build/terminal axiom evidence is reused, not relabelled as a new independent kernel gate.

I am not the author of these four sources. Some older regular-germ/handle prerequisites include my work with separate reviews; their existing acceptance is inherited. This is an internal nonauthor semantic check, not an opposite-engineer/Claude acceptance or an independent re-certification of the entire closure.

## Original ambient tangent is retained

`FormalSpatialGerms.FamilyBundle P M U` is literally the pullback of the **original** `tangentMicrobundle (M := M)` along `spatialProjection : P×U→M`. Its physical fibre point remains in the original tangent total space M×M even after U shrinks. It is not silently replaced by the tangent microbundle of U with physical point constrained to U. The target is the actual original tangent microbundle of Q. The topology is the existing pullback subtype topology, not a newly transported substitute.

A `FormalRepresentative` contains an actual spatial open domain U containing X, an actual continuous base `P×U→Q`, and an actual `BundleMapRepresentative` with its original open source, whole-section, projection and fibre-injectivity laws. It contains no regular family, desired extension, filler, Kan structure or realization certificate. Base maps are allowed to differ between representatives/domains.

`RebaseRepresentative.rebasePoint` changes only the base tag via a genuinely continuous j commuting with the two base projections, retaining the original physical fibre point. Its source is the exact preimage of the old representative source; all section points map to old section points. The fibre-injectivity proof correctly needs **no global injectivity of j**: two points in one fixed new fibre have equal new base tag, and old fibre injectivity recovers their physical fibre coordinates. The identity and composition lemmas retain both actual point values and exact applicable sources. No changed source/value behavior is concealed behind a generic pullback name.

## Genuine common-neighborhood quotient

`UniformlyAgree F G` requires:

1. one open W containing X and included in both original domains, independent of the parameter;
2. one open S in the actual pulled-back ambient tangent total space over P×W;
3. S contains the **whole section**, for every original parameter and every point of W;
4. both rebased points lie in their actual representative sources, and their actual target values agree on S.

This is neither a collection of pointwise parameterwise germs nor equality of arbitrary extensions outside applicable sources. It does not impose an unjustified global equality of base maps. `exists_common_base_agreement` correctly **derives** equality of the bases on P×W from the whole-section equality and the original map-section laws.

Reflexivity uses the real representative source, not an invented universal source. Transitivity uses W₁∩W₂ and the intersection of the two continuous inverse-image source neighborhoods; the full section remains inside, and the two middle values are equal after literal inclusion composition. Thus `formalSetoid` is proved, and `FormalGerm` is an actual `Quotient` of these genuine representatives. `germ_eq_iff` identifies class equality with exactly that relation. No equivalence or extension is postulated.

Spatial `restrictRepresentative` changes only the containment proof from K to X⊆K. It retains the original domain, base and bundle representative. `restrict_agrees` uses the same real W/S witnesses with the weakened containment requirement, so quotient restriction is well-defined without shrinking away X, changing the original ambient M, or selecting a new base datum.

## Arbitrary continuous parameter action, including degeneracies

`FormalReparam` changes only the parameter tag `(p,x)` to `(a p,x)`. `parameterTotal` commutes with spatial total inclusion and preserves physical tangent points. The actual reparameterized source is exactly `parameterTotal ⁻¹' F.map.source`; representative values are literal composition.

`UniformlyAgree.reparam` retains the **same** uniform spatial witness W and pulls S back along the continuous parameter-total map. All new parameter-section points remain in that one source. There is no compactness, injectivity, surjectivity, immersion or local-homeomorphism assumption on a. Therefore constant maps and all degeneracy maps are genuinely covered.

Quotient identity/composition are proved by actual source/value agreement, rather than assuming equality of dependent representative structures or of independently chosen source sets. `restrict_reparam` commutes with spatial restriction on the original quotient and base data.

`FormalGermSSet.formal` reuses the same `LashofRegularGermSSet.Parameter` and `parameterMap` as the regular side. It defines maps for **every** simplex-category arrow and proves the functor identity/composition laws. This supplies all cofaces and codegeneracies, not merely a semisimplicial face action. `formal_map` covers any arrow and `formal_face` identifies the categorical cofaces literally with the old coordinate `cofaceMap`. The formal spatial restriction is an actual simplicial natural transformation, using the proved arbitrary-parameter `restrict_reparam`; its components remain exactly the existing spatial quotient restriction.

## Exact current bytes and existing author evidence

| Source | Lines | SHA256 | Matching successful author record |
|---|---:|---|---|
| `RebaseRepresentative.lean` | 157 | `8a498984e73ae8e9b1c51b735002c4a63a7e937fa48ad1009ffccdc01851e457` | `build-rebase/run-02.json` |
| `FormalSpatialGerms.lean` | 196 | `b68394a1e1d51c5b6893559e50f4497b3e7e06a3452f58f0de92e83567142ef2` | `build-germs/run-01.json` |
| `FormalReparam.lean` | 155 | `6dd122c45a56e1130fe0a89504f76564832a34777c79f1535a877c49dc2de82c` | `build-reparam/run-02.json` |
| `FormalGermSSet.lean` | 72 | `774c314fbfeb997e491b724934d31d2ef6657389e73187a50ec01a2f97dcd782` | `build-sset/run-02.json` |

The source records report official Lean4.35 and exit0. `build-rebase/public-axioms.*` records 13 named public queries and `build-germs/public-axioms.*` records 24; the current reparam and simplicial source logs include their terminal queries (six and five respectively). The inspected outputs list only `propext`, `Classical.choice`, `Quot.sound` (or fewer). These are named public queries, **not** a new all-owned/private/generated audit. Earlier failed/intermediate attempts remain preserved; they are not used in place of the matching latest bytes.

## Scope deliberately not accepted in this review

`RegularDifferential.lean` and `build-differential/` were **not reviewed**; they are outside this four-source completed milestone. This PASS proves no assertion about descent or naturality of d, formal horn representatives, formal Kan/fibration properties, horizontal homotopy equivalence, comparison filling, global realization, S2, DET, actual W product or Poincare. In particular the mere existence of this real formal simplicial carrier does not supply its Kan property or identify it with the distinct fixed-base restricted-bundle germ construction.

No further helper was requested or audited separately. This review supports using exactly the completed carrier/action/restriction milestone while the genuine later proofs continue under their own scopes.
