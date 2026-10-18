# Independent review: the older actual compression and whole-disk chain

**FINAL PASS: 39 complete sources freshly compiled, 625 declarations queried, and all 39 source bodies including 88 private helpers read.** No mathematical defect, hidden disk-existence premise, or missing whole-quotient branch was found. This review covers the old surface/compression prerequisites as well as the final 28-source disk-recognition batch. It does not certify local flatness, an ambient disk product neighborhood, unknotting of a marked solid torus, or Kirby zero framing.

The finite endpoint concerns `sign : Fin 1 → Bool`, for either sign. It is an actual embedded spanning disk for the original outer **center circle** in a chosen Euclidean S3 boundary coordinate of the same original `FiniteSingleCancellation.Filled sign`. It is not a result for arbitrary finite kink count.

## Exact review and verification scope

The four existing author batches were checked against their actual successful evidence and current source hashes:

| Frozen batch | Sources | Explicit public declarations | Status before this review |
|---|---:|---:|---|
| `GeneratorSurface-freeze.json` | 4 | 57 | Author PASS; no independent whole-batch record located |
| `GeneratorCompression-freeze.json` | 6 | 115 | Author PASS; no independent whole-batch record located |
| `GeneratorCompressionDisk-partial-freeze.json` | 1 | 12 | Author PASS for this local-annulus disk prerequisite |
| `GeneratorWholeDisk-freeze.json` | 28 | 426 | Author PASS, additionally querying 14 `Quad` projections |
| **This independent review** | **39** | **610** | **Fresh source and semantic review PASS** |

The last manifest has a stale textual author-gate-pending status. Its source hashes agree with the later successful `generator_whole_disk_evidence/verification.json` and the frozen final source bodies. The stale label is not treated as contrary proof evidence.

`evidence/inventory.json` records every source, hash, import, qualified public declaration and private helper. `semantic-read.json` records completion of the full 39-source reading. The 610 explicit declarations include definitions, abbreviations, named instances and the `Quad` structure. This review adds all 14 structure projections **and `Quad.mk`**, hence **625** queries rather than the author's aggregate 624. Exactly 624 queries report only `Classical.choice`, `Quot.sound`, and `propext`; the constructor has no axioms. No `sorry`, new axiom, unsafe implementation or unresolved import was found.

## Surface, whole-port compatibility and exact tube intersection

The first four sources construct an actual Hopf-band/outside-graph page. `GeneratorHopfBand` checks the literal signed physical product, including the signed swap. `GeneratorOutsideRibbon` derives a complete narrow closed planar ribbon from the actual gamma coordinates and compact-core injectivity; a projected embedding is not assumed.

`GeneratorSeifertPhase` constructs a real correction on the compact union of that entire ribbon and both complete hole circles. Its full fiber proof includes the two circle/ribbon orders, both ribbon endpoint faces and disjointness of the hole circles. The negative-hole argument is evaluated on a region where the required branch is continuous. A compatible continuous function descends through the actual compact quotient before Tietze extension. `GeneratorOutsideSurface.exists_marked_real_correction` also prescribes the original radius-three outer-circle correction, simultaneously with the port and ribbon data. Thus its outside phase is a constructed function, not an existence field containing the intended page.

The actual outer phase is computed pointwise by `surfacePhase_outer`; it is not replaced by a winding-number equality. The outside graph is a closed embedding by projection to its unchanged base coordinate and injectivity of the actual outside inclusion.

`GeneratorSeifertSurface.condition_port_iff` at line 78 proves compatibility on **every point of both physical port solid tori**. The local, outside and periodic-family results derive the complete small-tube criterion. In particular, `restrictedTube_mem_markedSurfaceSet_iff` at line 356 says that a point of the whole restricted periodic tube belongs to the marked page exactly when its original normal parameter has imaginary part zero. Both periodic joins, both signs and the closed normal edge are covered. The actual outer radial annulus has already been added to the page, and the exact criterion remains valid because the protected tube avoids the entire outer collar.

## Supported shrink is a whole-parent and whole-filled comparison

`GeneratorRadiusChange` supplies a genuine relative ambient construction. Its normal homeomorphism scales the whole inner closed transverse disk, fixes the outer part of the protected normal disk, and has jointly continuous forward and inverse formulas. An actual inward ambient tube chart, disjoint from the retained outer collar, provides the compactly supported extension to the whole parent. The returned `parentHomeomorph_tube` at line 365 fixes longitude and scales the entire normal parameter by the positive factor `ρ/δ`; `parentHomeomorph_outerMark` fixes the whole retained outer marking.

`filledHomeomorph` is then a homeomorphism of the complete actual filled adjunctions, using this parent map and the actual child disk scaling. All attaching parameters are checked. Small interior caps are not silently relabeled as boundary caps of the old filling: the whole-filled map transports the old normal boundary ±δ to the new boundary ±ρ.

`GeneratorFilledRadiusChange.finiteToSmallFilled` starts at the original `FiniteSingleCancellation.Filled sign`. Its entire outer-mark formula and `finiteToSmallFilled_correctedMark` at line 60 retain every original longitude and normal parameter, with the already specified finite-to-single base rescaling and the existing correction twist. This preservation result does **not** itself identify that correction with a standard Kirby framing.

## Actual compression is embedded and lies in the sphere

`GeneratorCompression.keptSet` removes the actual open tube from the actual marked page, retaining the two real-normal seams ±r. Its two caps are the actual child disks at these normal endpoints. `cap_eq_kept_iff` at line 154 is the complete cap/kept fiber theorem. Both directions, whole circle parameters and cap interiors are considered before `isClosedEmbedding_compressionMap` at line 205 is applied to the actual adjunction. The proof does not posit the resulting compression embedding.

`GeneratorCompressionBoundary` derives the requisite boundary condition using actual parent coordinates and invariance of domain. In the annulus-times-disk coordinates, an interior parent point with normal norm below r would either be in the removed open tube or contradict the page's actual ambient-boundary condition. `GeneratorCompressionSphere` then proves `compression_mem_sphere` for **every quotient representative**, including the complete cap interiors. The sphere-valued map is a closed embedding. This is stronger than merely placing the spanning surface somewhere in a four-ball.

## Entire disk recognition, including all seams and outer pieces

The 28-source batch was read in full, including its eight stages below.

1. `GeneratorCompressionDisk` identifies the whole local Hopf piece with a literal compact annulus by recovering radial difference and the nonzero first phase. `GeneratorAnnulusCut` computes the complete removed-strip preimage. An outside-return tube point entering the local piece must be an actual endpoint port; this is proved through the original quotient rather than omitted from the local calculation.
2. The cut local annulus is embedded in a genuine open planar angle window. Its entire planar frontier lies in the two real-normal seams and two retained long port arcs. The four arcs have exactly their stated corner intersections. `GeneratorLocalCutDisk` proves the whole range is the closed Jordan region, using compactness, a real point off the contour, and unboundedness of the outside component. It does not use an abstract surface-classification or disk-existence assumption.
3. `GeneratorCapSquare`, `GeneratorMarkedQuadrilateral` and `GeneratorLocalCutSquare` retain **all parameters** on the original cap upper semicircles and all four cut-local boundary arcs. Their ambient extensions are planar Schoenflies consequences applied only after exact arc intersection and parameter claims are established.
4. `GeneratorCentralCompression` glues the whole two original child disks to the complete cut local piece. Its comparison with `StandardJoiningCylinder` is an actual adjunction homeomorphism. `GeneratorCentralEmbedding` checks all same-piece and cross-piece fibers against the original compression. In particular `local_eq_keptAttach_iff` proves that an entire local preimage of a periodic seam is precisely its local-time half, excluding hidden outside-return portions.
5. The entire two planar hole disks plus the original outside ribbon form a literal filled planar disk. `GeneratorOutsideCutSource` proves the full outside graph/open-tube preimage using the original periodic quotient. `GeneratorOutsideKeptHomeomorph` identifies the actual outside remainder with `closedBall 0 3 \ interior filledBand`. Invariance of domain transports intrinsic rectangle interior to ambient planar interior; an arbitrary chosen square coordinate is not assumed boundary-preserving.
6. The four marked central boundary arcs are proved to be the **entire** central boundary, and the four outside arcs the **entire** filled-band frontier. `GeneratorCentralFilledDisk.centralToFilledDisk` consequently maps the whole central disk to the whole planar filled band, retaining every original seam/cap/port parameter. The full planar disk extension corrects its interior by a boundary-fixed disk homeomorphism, so whole-disk equality is not inferred only from boundary values.
7. `GeneratorCompressionPieceFibers.central_eq_outside_iff` at line 86 proves the complete central/outside intersection as those four arcs. `GeneratorCompressionOuterPieces` includes the original whole outer radial annulus, proves its exact outside intersection and its disjointness from the central piece, and covers every point of the original compression with the three actual pieces. No unknown source component is dropped.
8. `GeneratorCompressionDiskRecognition.planePieces_eq_iff` at line 160 proves both directions of all nine branch-pair fiber cases. `GeneratorWholeCompressionDisk.range_planePieces` covers the entire closed radius-four disk. The quotient lift is injective, compact-to-Hausdorff gives a homeomorphism, and scaling by 1/4 yields `compressionHomeomorph`. The original radius-three center boundary is sent pointwise to z/3.

The sole `Quad` structure contains four supplied arcs, their injectivities and elementary pair intersections. It contains no disk, ambient-extension, local-flatness or framing conclusion. Every concrete quadrilateral used later is built from the actual arcs and their proved fibers.

## Actual finite terminal and its coordinate limitation

`GeneratorFiniteSpanningDisk.finiteCompressionHomeomorph` discharges all generic radius and strip bounds using

```lean
smallRadius δ = min δ GeneratorOutsideRibbon.radius / 2
```

and the original finite explicit-tube estimates. `smallRadius_lt_pi` is proved. The final theorem has only `sign : Fin 1 → Bool` as input, with no desired strip bound, spanning disk or marking homeomorphism supplied by the caller.

The exact terminal is

```lean
finiteSpanningDisk sign : C(HandleDisk, sphere (0 : E4) 1)
isClosedEmbedding_finiteSpanningDisk sign
```

with `finiteCircleParameter_value` giving the literal disk parameter z/8. `finiteSpanningDisk_originalOuterCircle` at line 64 proves, for every original radius-eight z,

```lean
(finiteSpanningDisk sign (finiteCircleParameter z) : E4) =
  (finiteBallCoordinates sign (parentInclusion sign
    FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
    (FiniteKinkPlumbing.outerMark sign (z, normalZero))) : E4)
```

Here `GeneratorCompressionSphere.finiteBallCoordinates` at line 245 is the small-filled transport followed by the constructed small-radius cancellation. Its domain is the **same original Filled sign**. It is not declared equal to the separately chosen `FiniteSingleCancellation.cancellationBall`. Reusing the disk in that other coordinate requires an explicit coordinate transport, not a definitional rewrite. This distinction does not invalidate the existing actual spanning-disk existence result.

The preserved boundary equation is restricted to `normalZero`. Nothing in these 39 sources extends it to every point of the original solid torus, proves an ambient product neighborhood for the whole disk, or proves that its normal marking is Kirby zero. An intrinsic disk homeomorphism and a closed embedding in S3 are not used as a local-flatness theorem. The author report states these residual obligations accurately. The currently live A6 work was not inspected or consumed.

## Independent execution and precise cache boundary

Execution **53142** finished with exit **0**. See `evidence/verification.json`, `evidence/AxiomAudit.lean`, per-source logs and `verify.py`.

- All 39 source files were compiled in dependency order from a new empty `evidence/objects/`. Every whole-source log is empty, with no warnings. The 625 queries have exactly the axiom scope described above.
- All research directories were removed from fallback search. Only a whitelist of **12 other old research prerequisites** was reintroduced via read-only aliases in `evidence/prerequisite-objects/`. None is one of the fresh 39 modules. Every alias/source/object hash matches the accepted prior A4 independent cache record, and all aliases were checked unchanged.
- The 12 reused modules are `CoreCutNormalization`, `CoreExplicitCancellation`, `ExplicitCorrectedAttachment`, `FiniteSingleCancellation`, `FiniteSingleGlobal`, `FiniteSingleRadial`, `ReferenceCancellation`, `SingleKinkCancellation`, `SliceFoldComparison`, `StandardCutTriangularCoordinates`, `TriangularBody`, and `TriangularBodyBall`. Their exact source/object paths and SHA-256 values are in `evidence/freeze-input.json` and `cache-reuse.json`. These objects are **recorded reused prerequisites**, not additional fresh source reviews in this gate; the prior A4 record's cache use is not misreported as their independent whole-source recompilation. Canonical/reference/package objects are likewise reused.
- The originally requested **11 surface/compression prerequisites are not among those 12 reused caches**: all 11 were read and freshly rebuilt together with the final 28 here. Their earlier author-only status has therefore been addressed by this independent 39-source review.
- Actual recursive header resolution includes the automatic Lean `Init` closure: **6281 source headers / 6242 reused old objects**. There are no unresolved imports, missing objects or fresh-module fallback objects. This is a fresh build of the 39 target sources, not a rebuild of all 6281 headers.
- **12578 source/object/configuration/toolchain/control hashes** agree before and after. Every target source was also rechecked against its freeze at the end of the semantic reading. `hashes-before.json`, `hashes-after.json`, `resolved-header-sources.json` and `environment.json` preserve the actual provenance.

Only this assigned peer-review directory was written. No author source, old object, canonical module, reference file, package configuration or other branch was edited. No additional agent was launched, and no live A6, abandoned A5 or new outer-annulus source was read. The original theorem remains unproved.
