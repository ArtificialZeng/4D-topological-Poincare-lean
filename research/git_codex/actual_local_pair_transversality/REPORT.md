# Actual local pair transversality

Status: exact frozen local raw theorem author-proved; final receipt summary is in `FINAL_VERIFICATION.json`.

## What is proved

Namespace `Poincare4D.ActualLocalPairTransversality`, import `LocalPairTransversalityConsumer`.

`localPairTransversalityTarget_holds` starts with a globally smooth actual map `d : ℂ → X` into the same native four-dimensional half-space manifold, an actual distinct coincidence `d x = d y`, interiority of `d x`, and **only** `x ∈ U` for the permitted open source region. The right source point need not belong to `U`.

The conclusion constructs:

1. The canonical `nativeInteriorChart (d x)` from actual interiority, rather than accepting a successful target chart as an input.
2. A real smooth compactly supported bump with support inside `U ∩ d⁻¹(chart.source)`, equal to one near `x` and zero near `y`.
3. An actual open pair neighbourhood of `(x,y)` and a positive parameter radius with jointly smooth actual `patchMap` family.
4. For every positive coordinate tolerance, an actual arbitrarily small parameter and actual globally smooth patched map `β`.
5. Genuine `RelativeReplacement d β U`: compact support, unchanged source germs outside that compact set, and an actual continuous original-to-patched homotopy fixed outside `U`.
6. Actual native coincidence-derivative surjectivity throughout the open pair region.
7. Actual same-fibre complementary rank-two tangent derivatives at all coincident pairs there. No successful derivative inverse or complementary-range certificate is input.

`exact_expanded_raw_consumer` states the entire frozen raw type explicitly and is separately compiled. `nativeSelfTransverse_of_covered_pair_region` is an explicit interface adapter to the preceding `ActualImmersionSelfPairs.NativeSelfTransverse`; coverage of every relevant pair is still an honest separate hypothesis of that adapter.

## Genuine mathematical connection

The proof instantiates the existing pinned `exists_small_chart_perturbation_transverse_on_pair_region`. Directly applying the alternative local template to the permitted region would incorrectly demand `y ∈ U`; instead the actual bump is constructed in `U ∩ d⁻¹(chart.source) ∩ {y}ᶜ`, while Sard is applied on the whole source.

The actual target remains `X`, not a substituted boundaryless manifold. Only the source pair manifold `ℂ × ℂ` uses its genuine boundaryless Euclidean structure. The radial parameter segment stays in the actual smooth-family ball, providing the explicit relative homotopy.

`complementary_of_pair_surjective` uses the real dimension equality `2+2=4`: the actual difference derivative is bijective. Its two restrictions are injective, their ranges intersect only at zero, and surjectivity supplies their sum. `native_complementary_of_surjective` applies the actual manifold chain rule for the two projections and equality-certified tangent transport. This connects Sard output to the prior native tangent-range interface.

## Precise remaining obligations

This local theorem does **not** preserve native immersion rank on an arbitrary whole compact `S`. The existing template gives joint smoothness, not that rank-preservation conclusion. Root is independently proving the exact compact parametric native-rank stability lemma; this packet exports the same actual joint family and positive parameter radius for that consumer. The frozen target was not strengthened or changed after successful preproof compilation.

Finite/global assembly, preservation of earlier pair-region transversality, genericity on all actual pairs, triple-point avoidance, orientation/framing, Whitney disks, Whitney moves, DET and the final Freedman theorem remain separate obligations. No global milestone is claimed here.

## Reuse and authorship

- Reused C2 `nativeInteriorChart` and preceding actual immersion/self-pair vocabulary.
- Reused pinned DG `MapPerturbation`, `TransversePerturbation`, Sard/regular-value theorem, rather than rewriting Sard.
- Reused DS089's actual `pairedDerivative` definition; the converse from surjectivity to rank/complementarity is proved in this packet.
- New scoped Codex work: permitted-left-point bump assembly, canonical native-chart instantiation, actual relative homotopy/germs, actual derivative-chain complementarity, exact raw consumer and bounded safety packaging.

## Verification and provenance

Official Lean 4.35.0; exact frozen Target compiled before new proof modules. Actual author compilation and all-owned private/generated standard-three/safety audit are source-bound in `build/` and `FINAL_VERIFICATION.json`. No `sorry`, `admit`, new axiom, target `Boundaryless`, foreign edit, Git operation, new model invocation or full dependency rebuild was used.

Five genuinely missing pinned supplier modules were compiled unchanged in an authorized private dependency overlay. Deeper Sard dependencies were already present. The first supplier receipt wrapper had a dotted-filename collision; the surviving first attempts are preserved, the corrected distinct-label builds use a new output overlay, and valid individual receipts bind every required source/object. See `provenance/SUPPLIER_RECEIPT_REPAIR.md`. No original or foreign supplier object was overwritten.

This is author verification of a local analytic module. Human expert semantic review of the full original theorem remains `NOT_REVIEWED`.
