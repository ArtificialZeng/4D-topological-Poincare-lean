# Frozen 18-source microbundle-homotopy integration

**FINAL PASS.** Fresh official Lean 4.35 whole-source builds: 18/18, all zero diagnostics. Native census: 95 public declarations and 262 total compiled declarations, including private/generated constants, all using only propext, Classical.choice and Quot.sound. All 18 sources and 7 control files are unchanged. Native loader: 6202 modules, exactly 18 fresh batch modules and 6184 reused old modules. Session 18674 completed with exit 0.

This is a mechanically independent whole-batch build. The verifier authored ParametricOpenEmbedding, BundleMapLocalEquivalence, HalfIntervalTriviality and IntervalRaiseLift. It is therefore a mixed-role integration check, not an independent mathematical review of every source. Root and the other authors supply the separate source reviews.

The search path begins with a previously absent `objects/` directory in this evidence folder and excludes the entire shared batch `objects/` directory. Every old search prefix was checked for all 18 bare module names before compilation. Sources are built in the actual import order. Native `findOLean` paths are checked for all 18 imported modules after the build. Every compiled constant belonging to these modules, including private and generated constants, is sent to native `collectAxioms`; only propext, Classical.choice and Quot.sound are permitted.

Old canonical, reference and package caches are reused. Their actual selected and resolved paths are recorded; no whole-library rebuild or 50k-artifact hash sweep is claimed. All 18 source hashes and the build/freeze controls are compared before and after the run.

The proved chain is actual parametric openness on an arbitrary topological parameter space; local identity-base bundle-map equivalence after shrinking near the entire section; true subtype pullbacks and closed-cover pasting; finite interval gluing and supported interval-raise lifts; locally finite ordered composition; homotopic-pullback germ equivalence and contractible-base triviality. The final actual consumer applies this to the original puncture's tangent microbundle. The final Poincare implication still explicitly assumes noncompact rank-four smoothing and the actual bare proper-product theorem. Neither remaining input, nor the original theorem, is claimed by this batch.

The intermediate IntervalLiftConsumer retains a concrete lift parameter. GlobalIntervalLift constructs that parameter from original microbundle charts, and MicrobundleHomotopy consumes it; no residual lift or trivialization hypothesis remains in the contractible-base terminal.

## Evidence

- `verification.json`: final machine verdict, exact environment and per-stage runs.
- `SOURCE_FREEZE.json` in the batch root: all 18 authoritative source SHA256 values.
- `hashes-before.json`, `hashes-after.json`: source/control immutability.
- `compiled-declarations.json`, `public-declarations.json`: complete native inventories.
- `actual-loader.json`: selected and resolved paths for every actual imported module.
- `fresh-artifacts.json`: hashes of the 18 newly produced object families.
- `logs/`: 18 empty whole-source logs and the native declaration/loader log.
- `verify.py`, `environment.json`, `build-order.json`, `AllDeclarations.lean`: reproducible mechanical procedure.

| Module | Public | All compiled |
|---|---:|---:|
| MicrobundlePullback | 16 | 79 |
| IntervalLocalTriviality | 3 | 4 |
| LocallyFiniteGermPasting | 2 | 5 |
| BundleMapRepresentatives | 27 | 60 |
| BundleRetractionLift | 7 | 16 |
| PullbackBundleMaps | 3 | 14 |
| ParametricOpenEmbedding | 3 | 5 |
| BundleMapLocalEquivalence | 2 | 8 |
| HalfIntervalTriviality | 3 | 22 |
| IntervalTriviality | 3 | 6 |
| IntervalRaiseLift | 2 | 4 |
| IntervalLiftConsumer | 9 | 13 |
| LocallyFiniteLiftComposition | 5 | 12 |
| SubordinateMaxFunctions | 1 | 1 |
| LocallyFiniteControlCover | 3 | 5 |
| GlobalIntervalLift | 2 | 4 |
| MicrobundleHomotopy | 2 | 2 |
| ActualMilnorConsumer | 2 | 2 |

No author source, canonical source, reference source, or reused old cache was modified by this verifier. Only this evidence directory was written. The output prefix contains freshly compiled batch objects, not links to the old batch objects.
