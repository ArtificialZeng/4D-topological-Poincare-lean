# Actual formal immersion data and open-immersion consumer

The actual puncture now supplies a genuine tangent microbundle map to the Euclidean tangent microbundle, over every continuous base map. Its equivalent same-base pullback germ is also constructed. A conditional consumer converts an actual local homeomorphism into a smooth structure on the original puncture topology. **The open immersion realization theorem, S2, the proper product theorem, and the original Poincaré endpoint remain unproved.**

## Mathematical result

`FormalImmersionSeed.lean` constructs the representative from the proved actual tangent trivialization: on a trivial bundle the total map is `(b,v) ↦ (f b, f b + v)`. Composition uses the genuine representative source and preserves the original section and projection.

`FormalImmersionPullback.lean` converts this to a germ equivalence with the pullback of the target tangent microbundle. It uses the proved Milnor same-base equivalence theorem; the desired germ is not a new assumption.

`OpenImmersionConsumer.lean` names the still missing realization input. From that input it produces a local homeomorphism `g` and a smooth structure, using the already proved connectedness, noncompactness, second countability, metrizability and S1 for the original `h,p`. The realized map need not equal the constant seed. No properness, global injectivity, surjectivity or prior source smooth structure is required.

The atlas step reuses the complete, unchanged `DifferentialGeometry.Topology.Manifold.CoveringAtlas` proof. Its actual hypothesis is `IsLocalHomeomorph`, despite the file name. The new `LocalHomeomorphSmoothing` helper exposes its smooth-structure existence result.

## Primary source and remaining input

The full 74-page Lashof contribution in the 1970 Aarhus proceedings, printed pp. 282–355, is locally available and reviewed in `../open_smoothing_source/REPORT.md`. The open equal-dimensional immersion theorem and formal microbundle-map definitions are on pp. 291–297; the actual smoothing construction is in Part II. This source supplies a specification and proof to formalize, not a discharged Lean hypothesis.

This proof route still needs relative microbundle-map lifting, topological immersion extension, the embedding/isotopy extension machinery used in the source, and locally finite global control. Avoiding Freedman's Corollary 7.1 in a different part of the argument does not remove these dependencies from this particular route.

## Verification and integration

- The three frozen root-authored sources passed a nonauthor fresh whole-source check: 11 public and 24 total compiled declarations, including private/generated declarations, with only `propext`, `Classical.choice`, `Quot.sound`. Evidence: `evidence-independent/verification.json` and its report.
- The reference atlas and new atlas helper separately passed root's nonauthor fresh check: 17 public and 21 total compiled declarations. Evidence: `../local_homeomorph_smoothing/root-independent-evidence/verification.json`.
- Four new modules were promoted to `stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/` with import substitutions only. Their proof bodies are unchanged and the actual `Poincare4D` umbrella imports the new consumer.
- Fresh promotion check rebuilt all four new modules, the unchanged reference atlas, and the umbrella: six complete sources, zero diagnostics. All **13,438 compiled constants in 579 canonical modules** were checked for standard axioms. The prior 575 canonical sources are unchanged. Evidence: `integration/verification.json`.
- Ordinary official Lean **4.35.0** default Lake build passed: **5,385 jobs**, zero errors and zero `sorry` warnings. Its 982 warnings comprise 975 module-system advisories and seven existing reference lint/deprecation warnings. Evidence: `integration/lake-build.json` and log.

Old native, reference and canonical prerequisites were reused from their existing caches. Fresh-source and actual-loader checks are recorded; this is not a fresh rebuild of every old dependency. Counts are verification scope, not a completion percentage.
