# Parameterized clearing consumer — independent review

FINAL PASS under official Lean 4.35.0. Read the complete three root-authored sources, their actual parameter-map geometry, and the previously independently reviewed clearing-to-boundary consumer. No source or supplied environment was changed.

| Reviewed source | Public queries | SHA256 |
| --- | ---: | --- |
| `HalfDiskParameterComposition.lean` | 2 | `e73d485f6b9ddae03f03a6e46a7c341440b7225c54593bc54ec1a8b9a0acd51c` |
| `HalfDiskClearingInputs.lean` | 5 | `de02838df86f29bb0be28839079156219d3baefbcb10d99f8855f12de6b7421c` |
| `ParameterizedClearingBoundaryData.lean` | 1 | `6db582c2a1c0bf73398fbee050da5c24175609dfbcf540ebe1ea475451f97696` |

## Actual mathematical scope

`Composition` proves that the whole-plane parameter map has exactly the two corners as corner preimages. It uses the actual corner-fiber formula, not global injectivity. Consequently a map smooth off those corners remains smooth off the same corners after composition on the **entire plane**.

`ClearingInputs` constructs the finite source exception set `corners ∪ psi '' E`. On the whole closed disk, the concrete inverse satisfies `psi (phi z) = z`; outside that constructed exception set, `phi z` avoids `E`. The actual chain rule and the newly proved derivative injectivity transport immersion, and the same inverse transports complete closed-disk fiber uniqueness. No whole-plane injectivity of `phi` is used. The two image equalities retain the complete boundary, including both corners, and the strict interior. Finiteness of interior hits is proved by inclusion in the finite image under `psi`, rather than by an assumed global covering property.

`ParameterizedClearingBoundaryData` uses the **same selected cleared disk**, explicitly `δ i₀ = d ∘ phi`. Its two boundary/interior image conditions are derived from the concrete `phi` image theorems and `d = σ` on the original open boundary neighborhood; they are not inputs. It then calls `exists_boundaryData_and_move_of_family_clearing`, whose previously reviewed proof constructs the actual `BoundaryData` and invokes `D.exists_move`. The output disk is still the literal original `d` restricted to `Base D.η`. The moving patch stays in the original `b.source`, and the conclusion describes the whole moving-source map and its stationary intersections after the weak move.

The final theorem consumes an already constructed `FamilyPosition k δ E q`, whole-interior clearing, and actual boundary agreement with the original stationary surface. It also retains the original geometric band inputs: the two source charts and formulas, complete central fibers, smooth band maps, paired orientation/linear-independence conditions, and shared boundary germs. It does not construct those band inputs or call the finite-clearing existence theorem itself. In particular, deriving `FamilyPosition` for a particular family remains a separate producer; `parameterized_filling_data` supplies its parameter transport, not a blanket assertion that every continuous filling is regular.

The new result removes the previously explicit two image-bridge hypotheses. It does not assert that every Whitney boundary has the required smooth bands, that the resulting weak move is a regular homotopy or an ambient isotopy, or that a Casson/4D recognition theorem has been completed.

## Independent execution and provenance

Session `73264` completed with exit code zero. A clean independent `evidence/objects` directory was used. First the exact `Map`, `Geometry`, and `Derivative` prerequisites were freshly compiled; then all three reviewed sources were freshly compiled. All six source logs are empty. All eight public declarations were queried and use only `propext`, `Classical.choice`, and `Quot.sound`. No forbidden proof token or warning was found. All 25 explicitly recorded source/object/config/checker/query hashes are unchanged.

The author's consumer directory was removed from the import search path. The prior independently compiled three-source boundary-consumer objects and `ClearedBoundaryTransfer` object were reused. The supplied clearing environment's legacy `RelativeSmoothGerm` and reference-object priority were preserved. The evidence records their exact selected paths; it does not pretend to rebuild the old dependency tree or the full recursive import closure.

Independent review scope is precisely the three sources in the table. This reviewer authored the separate `HalfDiskParameterDerivative` prerequisite; its fresh recompilation is dependency validation, not an independent review of that author's proof. The other parameter prerequisites are likewise recorded separately from this new three-source review.

Evidence: `evidence/verification.json`; reproduction: `python3 research/whitney_boundary_consumer/parameter-peer-review/composition/verify.py` from the project root. No mathematical repair is requested.
