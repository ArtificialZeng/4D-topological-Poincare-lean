# Actual corrected torus standardization: author report

Five new proof sources construct the full same-sphere normalization required by the actual one-kink filled-pair consumer. The proof bodies are frozen in `source-freeze.json`; final mechanical acceptance is solely the boolean result in `evidence/verification.json`.

## Complete geometric contract

For `sign : Fin 1 → Bool` and any `0 < r < 1`, `exists_actual_torus_standardization` constructs `B : S3 ≃ₜ S3` with the whole original corrected torus formula in `HANDOFF.md`. No desired ambient equivalence, framing integer equality, collar, or spanning disk is an input. In particular the target normal parameter is exactly `(r/normalRadius) • w`, independently of longitude. The actual original point and the original correction are those already used by the finite filled model.

## Construction and checks

1. `SphereProductExtension.lean` proves the actual standard sphere's open product chart and lifts any concrete compactly supported planar homeomorphism supported inside its normal unit disk to the same S3. Its full product formula retains every longitude.
2. `ProfileCenterMove.lean` constructs a concrete graph-shift plane homeomorphism supported in a compact rectangle strictly inside the unit disk, conjugated by an actual unitary rotation to move the given interior center to zero. It is a continuous topological construction and assumes no differentiability.
3. `NormalProfileGerm.lean` applies the pinned planar germ isotopy theorem to the actual inverse chart, derives the required post-composition germ by the actual local inverse laws, and transports its identity/reflection alternative through `Complex.orthonormalBasisOneI.repr`.
4. `ProfileStandardization.lean` obtains the profile's local inverse from continuity, injectivity and actual invariance of domain. The constructed supported changes and a single whole-sphere normal reflection straighten all longitudes over a genuine small normal disk. The small radius follows from the germ's real neighborhood; it is not assumed to cover a preset attaching radius.
5. `ActualTorusStandardization.lean` shrinks the entire original torus first, uses the frozen actual profile producer, applies the preceding genuine germ on the whole shrunken closed disk, and expands normally to arbitrary target `r`. The original normal rim is included. The original shrink and corrected normal formula show that this is the same original marking, rather than a replacement torus definition.

All five complete sources passed direct official 4.35 compilation with empty diagnostics. An initially expensive final unification was diagnosed by a retained profiler experiment: an omitted pair argument caused expansion of the sphere chart. Supplying the actual pair explicitly made the entire terminal compile normally; no statement was weakened and no new axiom or admission was introduced. `DiagnosticActual.lean` is a development probe, not a proof-batch source.

## Reference compatibility and verification scope

The three complete compatibility copies preserve all original declarations and hypotheses: RegularLevel/Coordinates adds an explicit `ContDiff` type annotation; HigherRegularity/FiniteOrder makes two extensional linear-map equalities explicit; LinearODE/Solution fixes the two implicit solution-function arguments in an existing uniqueness invocation. The exact native originals and diffs are retained and hashed. They are freshly compiled and all their compiled public declarations are checked together with the five sources. The frozen TorusNormalProfile dependency is freshly compiled as well.

The gate resolves actual recursive import headers, including implicit Init, selects the real source for each object, and hashes every selected object and loader sidecar, configurations, tool, frozen sources, and provenance files before/after. A complete selected-object overlay prevents partial namespace shadowing and excludes development objects of all nine fresh targets. Newly built pinned reference cache is distinguished from previously independently reviewed actual geometry; this is an author integration, not a new independent review of all cached reference modules or a whole-repository rebuild.

## Limits

The theorem closes the concrete entire corrected retained-torus normalization for one actual kink. The parent separately supplies the actual filled-pair and marked-bidisk consumer. This report does not identify the old weak chosen generator tube with the explicit one, does not prove arbitrary finite or infinite Casson standardness, and does not resolve the complete original four-dimensional problem.

## Final author acceptance

Session 96635 completed with exit 0. `evidence/verification.json` reports `pass: true`: nine fresh complete sources (five own proofs, three full compatibility copies, one frozen profile dependency), each with zero diagnostic bytes and warnings. Compiled census found exactly ten own public declarations, twenty-nine port declarations and two profile declarations; all forty-one axiom queries use only `propext`, `Classical.choice`, and `Quot.sound`. Recursive source provenance covers 6,828 real headers including implicit Init. All 57,754 tracked source, selected-cache/sidecar, tool, configuration and provenance hashes match before/after. The freshly built target objects are in `evidence/objects`; no development target object is on that gate's loader path. The complete compiled census, commands, logs, source freeze and hash snapshots are retained.

The final direct terminal compile took approximately 2.6 seconds after supplying the explicit parameter pair; the earlier profiler timeout was a unification issue and is not a remaining proof obligation. Independent review is assigned to `supported_avoidance` and is not claimed by this author report.
