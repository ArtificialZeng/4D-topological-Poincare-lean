# Independent peer review: direct puncture contractibility

This review covers `ChartDiskCore.lean`, `DiskEmbeddingRetraction.lean`, `PunctureCoreRetraction.lean`, and the exact original-hypothesis consumer `PunctureContractibility.lean`. The reviewer did not author or edit any of these four sources. The final abstract retraction/model-nullity lemma is an earlier dependency authored by this reviewer and separately reviewed by the root agent; that dependency provenance is stated explicitly rather than represented as a second independent proof of the same lemma.

## Mathematical review

No mathematical blocker was found. The direct construction avoids the previous unresolved CW-type bridge. It uses the given actual homotopy equivalence of the **whole manifold** with S⁴, not an inferred CW structure on its puncture.

### Actual radial equivalence and sphere-map transport

`ChartDiskCore.Core d` is literally the complement of the image of the open unit disk under an actual `isChartDisk d`; it is not a newly chosen deformation-retract field. The reference `ChartDiskRetract.lean` explicitly constructs radial annulus deformation, proves its continuity on the puncture by a closed cover, verifies preservation of the puncture, and fixes the entire disk exterior. Its `isHomotopyEquivInclusion_compl_diskInterior` therefore supplies a genuine homotopy equivalence of the exterior with the puncture at the actual disk center. `chartDiskEquiv_apply` verifies the forward map is the actual inclusion.

`nullhomotopic_of_comp_homotopyEquiv` restores the original map using the **homotopy** left-inverse relation; it does not assume a homotopy inverse is a pointwise inverse. Applied to the reference radial equivalence, it transports the already proved positive-dimensional sphere-map nullity in the original puncture to every actual sphere map into the core. The nullity conclusion is stronger than an unbased low-degree statement and applies to the exact standard spheres needed below.

### Exact filling and whole-manifold retraction

`DiskEmbeddingRetraction.diskSphereInOutside` maps a literal Euclidean unit-sphere point to the same point of the literal closed unit disk and then through the actual disk embedding. Injectivity, the strict norm defining `diskInterior`, and the unit-sphere norm equation prove that this lands in the disk exterior.

The generic pasting lemma starts with a genuine continuous disk filling whose boundary values agree **pointwise** with that actual sphere map. It transports the filling to the actual compact-disk image via the embedding's range homeomorphism. If an ambient point belongs to both the disk image and the exterior, its inverse disk coordinate has norm at most one by membership in the closed disk and cannot have norm less than one by exterior membership. Thus it has norm exactly one. The prescribed filling boundary equation then gives precisely the identity value at this point, including equality in the exterior subtype.

The two pasting pieces are `range d` and the complement of `d '' diskInterior 4`. They are closed respectively by the actual closed embedding and the actual openness of the chart-disk interior image. Their union is the whole ambient space: every point not in the exterior lies in the open disk image and hence in the closed disk image. This is not a local-neighborhood cover. The finite Bool-indexed closed-cover theorem gives a genuine continuous map on all of M. Its true branch is literally `ContinuousMap.id` on the whole exterior; `liftClosedCover_coe` therefore proves `∀x:exterior, r x=x` exactly, not merely up to homotopy and not just at the boundary sphere.

The generic filling lemma is correctly conditional on explicit filling data. `PunctureCoreRetraction` discharges that condition from the original benchmark inputs: it applies transported sphere-map nullity at `n=2`, which is S³ in ℝ⁴, to the actual characteristic sphere, and uses the existing cone/closed-disk extension theorem with its exact sphere boundary equation. `exists_chartDisk_core_retraction` then constructs the actual whole-M retraction with no filling or retraction hypothesis on the original manifold.

### Exact original-input contractibility consumer

The consumer uses `s:Core d→M` as the actual subtype inclusion and the constructed `r:M→Core d`, with the exact identity just proved. With `h:M≃ₕSphere4`, it applies the general actual-retraction lemma. The required universal nullity of maps `Sphere4→Core d` is the already proved transported sphere-map result at `n=3`; the source is the standard unit sphere in ℝ⁵, exactly `Sphere4`.

For completeness, the general final step forms `a=h∘s` and `b=r∘h.inv`. Every such b is null. The inverse homotopy of h gives `b∘a~r∘s=id`; precomposing b's nullhomotopy with a makes the identity on the core nullhomotopic. This uses the actual homotopy-equivalence data and actual retraction equality and does not replace them with an assumed domination structure.

Finally, the existing `exists_chartDisk_centered p` constructs a genuine chart disk at every specified p. The reference radial equivalence transports the newly proved core contraction to the actual puncture `{p}ᶜ`. The terminal theorem requires only a Hausdorff topological space with a Euclidean four-dimensional atlas and the original actual homotopy equivalence to S⁴. It does not assume compactness as a new independent premise, a CW type, an ANR, a triangulation, smoothability, a filling, or contractibility.

## Scope

The endpoint establishes contractibility of every puncture under these exact topological homotopy-four-sphere assumptions. This is a genuine advance over the earlier low-degree/all-degree homotopy vanishing results. It does **not** establish that the puncture is homeomorphic to ℝ⁴, the required end recognition, a Freedman disk-embedding theorem, or the original four-dimensional Poincaré homeomorphism. No such conclusion is included in the reviewed sources.

## Independent reproducibility

Use `python3 research/puncture_contractibility_peer_review/verify.py` from the workspace root. `freeze-input.json` records the author-provided final source hashes. The script checks every complete original source directly using the actual official stable Lean 4.35.0 binary and writes fresh `.olean` outputs only to this peer directory. Preceding short-name imports use these freshly checked peer objects. It independently enumerates and queries every public declaration, scans the four sources for proof placeholders and extra axioms, resolves actual import headers recursively, records all source hashes before and after, and compares the full frozen inputs. Exact commands, environment, raw logs, all public names and the final pass/fail result are retained locally.

## Final independent gate

**PASS**. All four complete original sources checked under official Lean 4.35.0 with empty diagnostics and fresh peer-only objects. All **17** public declarations (7+5+3+2) returned only `propext`, `Classical.choice`, and `Quot.sound`; all **5,384** recursively tracked source hashes were unchanged, with exact input freeze matches, zero forbidden tokens and no unresolved actual import. Exact results are in `verification.json`.

Frozen source hashes:

- `research/puncture_radial_core/ChartDiskCore.lean`: `590cd91822d54b50bb59411f3638fa982e05f531dc558689b7c57e351761def2`
- `research/puncture_core_retraction/DiskEmbeddingRetraction.lean`: `d02ea047758c9a268cf4d338ddc1924c020c93f7930b5f1a224f2e2033a319e7`
- `research/puncture_core_retraction/PunctureCoreRetraction.lean`: `fc10894f41a0a9c03ba988497bffd23dbd56878e3c6873abbfac639267252de0`
- `research/puncture_contractibility/PunctureContractibility.lean`: `00a52b4f0cd73d84771929e0fe010c42b0f76fbff3d11a4022d87f917a6ada76`
