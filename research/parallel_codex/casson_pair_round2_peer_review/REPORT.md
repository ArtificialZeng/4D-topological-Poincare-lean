# Independent review: actual outer lift and roof tori

**FINAL PASS — official Lean 4.35.0, fresh two-source compilation and all 14 public declarations.** Both complete source bodies (460 lines), including all three private helpers, and `HANDOFF-round2.md` / `PROGRESS-round2.json` were read. No mathematical correction is requested.

| Frozen source in `../casson_relative/` | SHA-256 | Public |
|---|---|---:|
| `Round2ActualOuterLift.lean` | `0b5beef66ad27b196dd9d6c1e5f5b28f11b18485abc0b6873e59d2d30f7123ba` | 9 |
| `Round2ActualRoofTori.lean` | `57e31cd663c3028f7f10500d6ab5409f9b3c28156e67ba73d2abdf2a7fe02890` | 5 |

## Exact mathematical result

The new sources identify the entire corrected outer solid torus of the actual `FiniteSingleCancellation.Filled sign`, when lifted to the same existing cut ball, with the two original complete `cutOuterHalf` bands. They also identify the full normal-disk rim. After adjoining each band's **entire matching co-core foot**, the resulting two completed sets have the literal coordinate solid-torus formulas

`(4 • z, w)` and `signedSwap (sign 0) (4 • z, w)`,

on every `‖z‖ = 1/4`, `‖w‖ ≤ 1/8` parameter. All signs, whole normal disks, and their boundary circles remain present.

This is actual lifted/completed geometry, **not** a homeomorphism of the filled outer-torus pair. The complete co-core feet are additional sets in the final coordinate-completion statement. They cannot be erased when interpreting that statement. No framed generator-band surgery or unknotting of the retained outer torus has been proved here.

## Proof audit

**Whole quotient fibers.** `fold_outer_iff` performs induction over every actual cut-space quotient representative. Local-patch representatives are excluded by the existing genuine disjointness theorem. Outside representatives use the actual outside inclusion's injectivity; for the recovered fixed half label, subtype and sigma equality recover the full original parameter. This does not incorrectly treat the operation forgetting the half label as globally injective. The converse uses the literal folding formula. Therefore `full_outer_preimage` includes every point and introduces no extra representatives.

**Rim and same sphere.** `outer_rim_preimage` keeps the exact normal-radius equality, including every closed-disk edge point. `outerHalf_mem_sphere` uses the existing actual cut-cross homeomorphism and the actual cross gauge, rather than an unspecified later ambient homeomorphism. `sphereOuterHalf_gluing` reduces the two full folded bands to equality under the original outer marking, whose closed embedding recovers the full outer-torus parameters. This is not just equality of center circles.

**Actual filled quotient.** `cutToFilled` is the genuine original fold, followed by the inverse finite-single/global comparison and the actual parent inclusion into the explicit-tube filling. In `filled_full_outer_preimage`, injectivity of this parent inclusion eliminates additional filled-quotient representatives. The full `homeomorph_correctedMark` formula and inverse marking/outer-coordinate homeomorphisms prove both directions. `filled_outer_rim_preimage` additionally consumes `markingTwist_norm`; thus the argument does not discard normal-edge points when reparametrizing the corrected marking.

These setwise results do not determine a framing integer: the full image of a marking reparametrized by a homeomorphism is unchanged. The rim calculation records norm preservation, not a proof that the actual corrected framing extends over a standard pair.

**Three private helpers.** `frontier_split` proves that every point of the literal shifted half-disk frontier is on its outer circle or its cutting diameter, by constructing an interior neighborhood when both inequalities are strict. `cocore_vector_frontier` treats every height in the full co-core interval, including its two ends, and proves non-interiority by a small displacement across the half-plane. `inverse_time_of_frontier` derives time one from the actual convex gauge/frontier equality and actual inverse collar formulas; `roof_gt_one` discharges the nonzero denominator. No desired time/roof condition is assumed.

**Full roof range.** For the forward inclusion of `range_roofBand`, the time-one collar point is proved to lie on that actual frontier, then the two frontier cases recover an original outer-band parameter or a complete co-core parameter. For the reverse inclusion, both the original outer band and every point of the full co-core foot have actual inverse time one, and the collar homeomorphism recovers the original point. Thus the range equality is exact in both directions. It neither uses nor asserts that a generator surgery has taken place.

**Coordinates and terminal consumer.** `roofBand_coordinates` evaluates the existing cut-cross collar coordinate formula at time one; the long-axis factor is exactly `1 + 3 = 4`. `whole_roof_torus_coordinates` transports the proved range equality. The terminal `actual_filled_torus_coordinate_completion` truly calls the filled-quotient preimage theorem, adjoins both full feet, regroups the unions, and calls the two whole-roof coordinate theorems. It is a substantive consumer on the stated actual quotient, with the explicit scope limitation above.

The relevant prior `OuterCutBands.lean` source was also read to check the meanings of the original bands, the half-collar inverse time, whole normal-disk coordinates and actual cut-ball gauge formula. That old source is a reused prerequisite, not a newly certified source in this review.

## Independent kernel and provenance evidence

The author's final `evidence-round2/verification.json` and the frozen source hashes were checked before running. Independent session **50166** finished with exit `0`.

- A new, initially empty `evidence/objects` prefix was used. Both entire new sources compiled there in dependency order: exit `0`, zero diagnostic bytes, no warnings.
- The public inventory is exactly **9 + 5 = 14**; every public declaration was separately queried and each reports exactly `Classical.choice`, `Quot.sound`, and `propext`. The three private helpers were read and kernel-checked as part of the complete source, not miscounted as public declarations.
- There are no forbidden proof tokens in the comment-stripped new bodies.
- **6071** actual recursive source headers and **6069** selected old objects were resolved; there are no missing source/object imports.
- **12187** source, selected cache-object, configuration, toolchain and review-control hashes are unchanged before/after. Both frozen source hashes match.
- The author's `objects-round2` prefix was excluded entirely, and no new-module fallback exists on any retained path. The second new module imports the independent fresh first object.

Exactly **13** old research objects are reused as explicit prerequisites, with their selected absolute paths and current hashes matching the author's final recorded cache list:

- `core_reference_cancellation/objects/`: `ReferenceCancellation`, `SingleKinkCancellation`, `FiniteSingleCancellation`;
- `core_explicit_cancellation/`: `CoreCutNormalization`, `CoreExplicitCancellation`, `OuterCutBands`;
- `core_framed_tube_bridge/`: `ExplicitCorrectedAttachment`, `FiniteSingleRadial`, `FiniteSingleGlobal`;
- `standard_cut_triangular_coordinates/`: `StandardCutTriangularCoordinates`;
- `triangular_body_ball/`: `TriangularBody`, `TriangularBodyBall`;
- `slice_fold_comparison/`: `SliceFoldComparison`.

The remaining **6056** selected objects are existing package/reference/canonical/toolchain caches. These old dependencies were reused read-only, **not recursively rebuilt or newly independently certified**. The old author-object directory remains a permitted prior search path, but none of its objects is selected by this actual import closure. The record distinguishes these prerequisites from the two fresh review objects.

Reproduction: `python3 research/parallel_codex/casson_pair_round2_peer_review/verify.py` from the repository root, using a new empty output prefix. The checker refuses to overwrite a completed prefix. Machine records are `evidence/verification.json`, the public/private inventory, per-declaration axioms, actual header and cache selections, independent environment, before/after hashes, and the three compilation/query logs.

## Disposition

The advertised positive prerequisite is correct. The handoff's remaining full setwise pair and corrected pointwise-marking obligations remain genuinely open; there is no new framing obstruction or completed unknotting theorem in these two files.

Only this review directory was written. No author source/freeze, canonical/reference source, configuration or old object was modified. No round-three file was inspected or edited. No agent was spawned. Review complete; no further work initiated.
