# Independent review: proper-recognition partial checkpoint

FINAL PASS. Both final frozen sources, the author HANDOFF and PROGRESS, and the actual imported core/puncture/chart-sphere definitions were read. No mathematical defect or requested repair was found. This certifies the stated partial checkpoint, **not a proper homotopy equivalence or Euclidean recognition theorem**.

## Actual spaces and extension

`ProperCoreExtension.lean:28–32` uses the original subtype topology of `P = M \ {d(center)}` and `C = M \ d(interior D⁴)`. The continuous inclusion `C → P` proves that the omitted point genuinely lies in the chart-disk interior. Compactness is derived under the original charted four-manifold/homotopy-sphere hypotheses by the existing canonical theorem; no generic assertion that compactness is invariant under homotopy equivalence is used. `isCompact_core_in_puncture` proves compactness as a subset of P, which is essential below.

The complete `exists_extension_family` proof (`:77`) pastes on a finite closed cover of **I × P**, using the core family on one piece and identity on the entire punctured chart disk on the other. Its private overlap proof recovers the real chart sphere by showing the original disk parameter has norm exactly 1. The boundary compatibility is therefore on the exact prescribed sphere embedding, rather than an abstract substitute. Both returned entire-piece formulas include all times and all points of those pieces.

`uniform_avoidance_extension` (`:132`) supplies a single compact `L=K∪C` inside P for all times. Every x outside L lies outside C and hence in the punctured chart disk, where F(t,x)=x. This is a genuinely uniform escape bound. `isProperMap_extension` (`:149`) uses the **whole joint map** F:I×P→P: for each compact K, its inverse image is closed and contained in compact I×L. Local compactness of P is explicitly obtained from its actual open-subspace charted structure. Time compactness is used, not suppressed. No inference from properness of individual time slices is substituted for joint properness.

`exists_proper_extension_homotopy` (`:182`) consumes a real boundary-relative core homotopy, plus the first core endpoint being identity on the boundary, and proves endpoint core formulas and the entire fixed-collar formula for its proper extension. The relative core homotopy remains an explicit input. The code does not claim to construct that missing homotopy from mere contraction.

## Actual two core maps and exact homotopy scope

`CoreBoundaryMaps.lean:38` genuinely constructs `f:C→D⁴`: the actual chart sphere is proved a closed embedding into the compact Hausdorff core, Tietze extends its Euclidean coordinate map, and the existing continuous closed-ball retraction returns a disk-valued map with exactly the prescribed full sphere parameters. The Euclidean Tietze instance is transported through the real `PiLp.homeomorph`, not assumed as an extension oracle on C.

The reverse `g:D⁴→C` (`:61`) is the existing actual chart-sphere disk filling, with the same prescribed full boundary values. Neither map is asserted injective or a homeomorphism.

- Disk side (`:75`): `f ∘ g ~ id_D4` is genuinely **relative to the entire standard sphere**. The actual affine homotopy followed by the disk retraction fixes every boundary point because the two literal boundary formulas imply f(g(b))=b.
- Core side (`:106`): `g ∘ f ~ id_C` is an **ordinary homotopy only**, derived from the actual contraction of C. It has no boundary-relative conclusion.
- `actual_core_checkpoint` (`:120`) constructs these objects for any specified puncture p, together with the chart disk centered at p and the actual compact/contractible C. It preserves the distinction between these two homotopy contracts.

The HANDOFF's remaining-obligation statement is accurate: the current files do not supply the core-side homotopy relative to the actual S³ boundary. They also do not yet construct the cross-space puncture/Euclidean maps, identify the common disk-plus-infinite-collar model with Euclidean4, or prove the cross-space composition formulas. The self-family proper-extension theorem does not by itself establish those cross-space obligations. No existing ordinary homotopy has been renamed proper or relative, and no target proper-equivalence field was added.

## Independent fresh kernel evidence

Session **38734**, official Lean **4.35.0**, completed with exit code 0:

- Fresh entire `ProperCoreExtension.lean` and then `CoreBoundaryMaps.lean` from an empty independent object directory; both source logs have zero bytes and no warnings.
- All **18** public declarations independently inventoried (11 + 7), and the private overlap proof checked through whole-source compilation. Every public query has exactly `Classical.choice`, `Quot.sound`, `propext`.
- All author research object paths were removed; no author new-module fallback remained. `CoreBoundaryMaps` resolves `ProperCoreExtension` to the object freshly compiled in this run.
- **5,395** actual recursive import-header sources, **5,393** reused old objects and **10,834** combined source/object/configuration/control/toolchain hashes checked before/after: all unchanged. Forbidden-token, unresolved-import and missing-object inventories are empty.
- The reused objects are package/reference/canonical/toolchain caches only. They are precisely recorded, not claimed to have been independently rebuilt or newly proved source-equivalent.

Frozen source hashes:

- `ProperCoreExtension.lean`: `f0c913a05408be84ac674c698a8c70d2144e5560f6a4703f86966a47546c32a8`.
- `CoreBoundaryMaps.lean`: `f435ae09730b1d423c10c781db9e84e3956f30067b7cc6f79121167f115b012f`.

Machine records: `evidence/verification.json`, `inventory.json`, `axioms-by-declaration.json`, `environment.json`, `old-cache-reuse.json`, `resolved-header-sources.json`, before/after hash maps and complete logs. The peer checker `verify.py` writes only into this peer directory. The author sources, author evidence, canonical/reference/configuration files were not modified. The author's historical literature audit was read as handoff context; no new literature claim is certified here.
