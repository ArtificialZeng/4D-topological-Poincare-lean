# Independent semantic review — natural differential on formal spatial germs

**PASS for the frozen `RegularDifferential.lean` only.** I read all 314 lines, its actual differential prerequisite/API, and the matching successful author build and terminal-query records. No mathematical or specification defect was found. This is the requested bounded nonauthor semantic review; no compiler or inherited-library audit was rerun. The four carrier/action sources already reviewed in `REVIEW.md` were not re-reviewed here.

I did not author this source or the four sources of the preceding carrier milestone. I have authored some older regular/handle prerequisites, whose existing acceptance is inherited. This is an internal scoped review, not a Claude/opposite-engineer acceptance or a new certification of the full dependency closure.

## Ambient tangent adapter is genuine

At lines 24–147 the input really is an actual `RegularFamily P U Q` on the original open subtype U. `FamilyBundle P M U` continues to use the **original ambient** tangent total space M×M. It is not identified with the different internal tangent total space U×U.

`internalDomain` explicitly requires the SECOND physical point y to lie in U. On that open domain, `internalPoint` retains the original parameter, base point and physical y while constructing its actual U subtype. It is continuous there, preserves the section and base, and is injective there. The arbitrary section value outside this domain is only a total-function default; no global continuity or injectivity of that default is asserted or used.

The actual source of `ambientDifferential U g` is exactly

```text
internalDomain U ∩ internalPoint U ⁻¹' (actual internal differential g).source.
```

The proof supplies its openness, continuity on that source, membership of every section point, section and projection identities, and fibre injectivity by composing the two actual injectivity results. Neither global slice injectivity nor a desired bundle map is supplied as an input. The inherited `LashofActualDifferential.differential` genuinely produces its near-diagonal source from total regularity and Hausdorff/paracompact base hypotheses. On its applicable points the adapter has the original paired-evaluation formula `(g(p,x), g(p,y))`. In particular this is an ambient representative, not a relabelled internal one.

## Uniform spatial quotient descent

`regularDifferentialRepresentative` (lines 160–168) retains the exact original representative domain, containment of X and original family base map. Its formal map is the constructed ambient adapter.

`regularDifferential_agrees` (lines 170–205) consumes the original single `AgreeNear` witness W⊇X. Its source S is the intersection of both actual pulled-back differential sources **and** the condition that the second physical point lies in W. All section points over the whole P×W lie in S. Both paired values therefore agree by the same original family equality, once at x and once at y. This neither chooses parameterwise spatial neighborhoods nor assumes the formal agreement as input. `regularDifferential` is then an actual `Quotient.map` on the existing regular and formal quotient identities.

The local metric at lines 151–158 is `TopologicalSpace.metrizableSpaceMetric M`, compatible with the already fixed topology. It only supplies the paracompactness instance on P×U; the public germ types, original atlas, open sets and maps keep their existing topology. The actual public quotient hypotheses are compact Hausdorff P and metrizable M (with the original charted-space structures); compactness or a new metric on the original spatial M is not assumed. The raw ambient adapter instead exposes the precise T2/paracompact hypotheses on P×U.

## Parameter and spatial naturality

For every continuous `a : C(P',P)` between compact Hausdorff parameter spaces, `regularDifferential_reparam_agrees` uses the intersection of the two produced actual source neighborhoods on the **same original spatial domain**. It does not require their independently chosen sources to be equal. Whole-section membership follows on both sides, and paired evaluation gives equality after parameter pullback. No injectivity or surjectivity of a is required, so all simplex maps, including codegeneracies and constant parameter maps, are covered. This proves `regularDifferential_reparam` on the quotient.

Spatial restriction only weakens the distinguished-set containment from K to X⊆K; it leaves the representative's actual domain, family and adapter unchanged. Thus `regularDifferential_restrictRepresentative` and `regularDifferential_restrict` retain the original regular restriction and the original formal restriction.

The final `LashofFormalGermSSet.differential` (lines 286–295) is a genuine natural transformation from the existing regular SSet to the existing formal SSet, with naturality for **every** simplex-category arrow. Its components are literally the quotient differential. The exact restriction square in `differential_restriction` (lines 307–312) commutes on all components by the proved quotient restriction equality. No horn filler, formal Kan condition, weak equivalence or desired naturality law is an input.

## Exact frozen bytes and existing author evidence

- Source SHA256: `ff5fbb3b038d455ff3d1bc1f4e2fb1e9b162e5853b9052e00ca2c28db41d8820` (314 lines). Current bytes equal `build-differential/run-08.source.lean` and the entry in the five-source `SOURCE_FREEZE.json`.
- `build-differential/run-08.json` SHA256: `e29d5fc80c82af55aad1c76e8ec8b79f8d993ad3457a6ce707e67e12e414d7b8`. It records official Lean 4.35.0, exit 0, 2.961 seconds, completed `2026-10-18T21:09:11.358189+00:00`, with the above source SHA. Its compile log is empty (SHA256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`). Earlier development attempts remain preserved and are not substituted for this matching successful build.
- `build-differential/public-axioms-01.json` SHA256: `ef681d586ef9a0bc4507ef1c684a22e933038dd77f8ae3c3df57fb07cc58d5b9`. The official author terminal reader completed with exit 0 at `2026-10-18T21:10:00.472234+00:00`. Its log SHA256 is `4a4896744eb6744ba11a3c65dfc7e266b2b42e6e3b0456cc84c4843982ea0629`.
- That reader queries 22 named source declarations and the concrete `originalInclusionGerm`; all report only `propext`, `Classical.choice`, `Quot.sound`. It also compiles the literal ambient M×M inclusion-value example. These are existing named terminal checks, **not** an independent all-owned/private/generated census. No new source-to-binary provenance claim for the inherited closure is made here.

## Accepted scope and remaining boundary

This review accepts the actual regular-to-formal **spatial quotient differential**, its arbitrary compact-Hausdorff parameter naturality, its simplicial natural-transformation structure, and its spatial-restriction square. It supersedes only the preceding review's explicit exclusion of this one new source; the preceding carrier review itself remains unchanged.

It does **not** prove formal Kan/fibration properties, realization of arbitrary formal representatives, differential homotopy equivalence, relative formal lifting, S2/global immersion, DET, an actual W product, or the Poincaré theorem. No additional helper or old library was re-audited for this report.
