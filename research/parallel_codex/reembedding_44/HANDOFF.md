# Reembedding 4.4: one actual complement obligation/checkpoint

Status: **one zero-kink calibration proved; general Lemma 4.1 and Theorem 4.4 remain open.** All writes are confined to this directory. No frozen, canonical, reference, other-agent, or guidance file was modified. No child agent was started.

## What was actually proved

`ZeroKinkCoreComplement.lean` uses the existing `FiniteKinkPlumbing.Space zeroSign`, its actual quotient topology, and the existing pasted `FiniteKinkCore.coreDisk zeroSign`. It does not define the source to be a disk bundle.

It constructs the whole-space homeomorphism by proving that the actual outside inclusion is onto when the finite local-piece index is empty. The exact existing core-range theorem then identifies the deleted core with the zero normal section. The resulting actual complement has constructed homeomorphisms

```text
complementCoordinates :
  (range(actual coreDisk))ᶜ ≃ₜ
  closedDisk(outerRadius 0) × puncturedClosedDisk(normalRadius)

polarCoordinates :
  (range(actual coreDisk))ᶜ ≃ₜ
  closedDisk(outerRadius 0) × ((0,normalRadius] × Circle).
```

This includes the whole closed outer edge and the normal disk's boundary; neither is silently deleted. `mem_core_iff` proves the entire deleted-set identity from the actual quotient, rather than assuming a core-coordinate equation.

The normal rotation loops are transported into this actual complement at one actual common basepoint. `winding_meridian m` reads their native winding as the integer `m`; `meridian_homotopic_iff m k` proves that these actual based meridians are homotopic exactly when `m = k`. The proof maps a proposed homotopy through the actual normal readout and uses the earlier native winding homotopy invariance. It does not assume a fundamental-group generator or an abstract equivalence of groups.

This is a concrete calibration of the `X` meridian in the core-complement calculation underlying Freedman Lemma 4.1. It proves no three-stage complement theorem, no distinguished-torus compression, no faithful arbitrary Casson model, and no seven-stage reembedding. In particular, zero kink has no higher children and is not substituted for a genuine six-stage Casson tower. The polar product mathematically identifies the expected circle factor; the new source does not additionally assert that an arbitrary complement loop has already been classified.

## Verification

- Official Lean **4.35.0**, full source fresh into `evidence/objects`, empty diagnostic log.
- All **13 public declarations** queried, including aliases and map definitions; only `propext`, `Classical.choice`, `Quot.sound`.
- Source SHA-256: `8704ed186ccdda0cdfc362cc47120dc37c550d8d92ad31bf1fdabca6677add96`.
- `evidence/verification.json`: PASS; 17 explicit source/object/config hashes unchanged.
- `source-freeze.json`: final author freeze. This is author verification, not independent review.
- `environment.json` and the effective evidence environment use only this fresh module plus normal canonical527/reference/package/toolchain caches. No research proof-object directory is used for older dependencies. Those caches were recorded, not recursively rebuilt.

The first development compilations exposed subtype/coercion and path-basepoint transport elaboration errors. They were corrected in this new source; the final entire-source and axiom runs are clean. The final object is in `evidence/objects/ZeroKinkCoreComplement.olean`; a development object also exists at the module root. No live compilation remains.

## Faithful minimal tower/spine specification: what can and cannot be filled

The intended top target remains the original Theorem 4.4: construct an actual seven-stage tower **inside the same old six-stage tower**, retaining its first three stage spines and entire attaching region and proving the specified complement-inclusion π₁ isomorphism. It is not `BranchingTower.step` in the opposite, externally attached direction.

| Required geometric input/object | Actually supplied by existing plumbing | Remaining essential obligation |
| --- | --- | --- |
| Finite signed blocks, their actual ordinary quotient and full attaching maps | Yes: `FiniteKinkQuotient`, `BranchingData`, `BranchingTower` | Does not certify zero framing or an internal reembedding |
| Actual immersed disk images | Yes: pasted `FiniteKinkCore.coreDisk`, exact image and per-block strong deformation retraction | The union of these images alone has not been identified with the paper's multi-stage spine including mapping cylinders |
| Whole smooth zero-framed handle geometry | Local explicit signed coordinates and full explicit generator tubes exist | The old tower uses a chosen entire `BoundaryPeriodicTube.G` without a retained full-parameter specification; no framed relative comparison to the new explicit tube is proved here |
| Exact lower spines `C₁₋₂`, `C₁₋₃` in the same old tower | Root core has a genuine existing map; zero-kink deletion is now calibrated above | Need actual mapping-cylinder/regular-neighborhood geometry and the intended smooth/collar compatibility, rather than inventing an arbitrary image set and calling it the spine |
| Zero framing of the standard generators and child attaching regions | Native winding and several actual tube comparisons exist | Full original attaching ball-pair/Kirby calibration and child marking compatibility are essential, not input result fields |
| Output new `T₇ → T₆` | Not supplied by any of the above | Must be genuinely constructed; it cannot be a structure field or assumed arbitrary height extension |

Thus I did not add a purported `GeometricTower` structure whose fields contain reembedding, arbitrary extension, zero-framing cancellation, or the desired complement isomorphism. Such a skeleton would not faithfully state the theorem on the currently certified objects.

## The actual general step attempted and its obstruction

The primary proof was read directly at `research/sources/freedman1982.txt:1273–1317` (printed pp.387–388). Lemma 4.1 computes `T₃ \ C₁₋₂` as a free-group handlebody with the distinguished dual three-manifolds. Its crucial assertion for reembedding is that the small linking circle to `C₂` is already nullhomotopic **in that complement**. The printed proof explicitly says that the first two zero framings are what produce an unlink; without them the claimed inclusion isomorphism fails. Lemma 4.2 then uses actual nullhomotopies of the distinguished torus generators to compress it into a spherical algebraic dual.

I tested extending the zero-kink normal readout naively over a single signed local plumbing. Already on the two port tori this cannot be done by keeping the same constant outside normal-phase formula: on a local axis-complement Clifford torus the left port's normal circle is one coordinate circle, while the right port's normal circle is the other. A single coordinate projection cannot be the same prescribed normal readout on both ports. A product-phase candidate introduces a base-angle factor on the ports, which must be matched by actual outside-base angular data. This is a mathematical failed extension attempt, not a newly verified Lean obstruction theorem. It pinpoints the actual extra linking/framing bookkeeping missing from a free transfer of the zero-kink calculation.

Consequently the new meridian proof does not supply the required nullhomotopy of the second-stage linking circle. The exact next general obligation is still:

```text
Construct the genuine lower mapping-cylinder spine in an actual zero-framed
three-stage model, then construct the small-linking-circle nullhomotopy
inside T₃ \ C₁₋₂ and the full complement-inclusion π₁ comparison.
```

No whole-tower nullhomotopy or `step` π₁-nullity can replace this location constraint. The parallel relative-marked cancellation branch may supply part of the framing certification; its output has not been assumed here. Once it exists, the next proof should consume its actual full marked maps in this complement calculation, not add more zero-kink properties or restart the single-disk weak-move chain.

This is the requested meaningful checkpoint for one obligation. Work stops here pending root review.
