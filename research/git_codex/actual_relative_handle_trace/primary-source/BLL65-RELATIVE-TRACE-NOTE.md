# BLL65 primary-source check for the actual relative (5,4) trace

Date: 2026-10-21. Source-only note; no Lean supplier is claimed proved.

Primary source: W. Browder, J. Levine and G. R. Livesay, *Finding a Boundary for an Open Manifold*, American Journal of Mathematics 87 (1965), 1017–1028, DOI [10.2307/2373259](https://doi.org/10.2307/2373259), [original scanned PDF](https://www.maths.gla.ac.uk/~mpowell/Browder-Levine-Livesay.pdf).

Local PDF SHA-256: `9cf7d53d8b34faf4c180cfd2cf240891643b97837955f786ef2b8999e7341c94`.
The PDF has a cover: PDF page number = printed page − 1015. All twelve article pages were read; printed 1023, 1026, 1027 were also image-inspected. Source PDF/text/images are in this directory, unmodified except PDF rendering/OCR extraction.

## Verified source scope (not a new theorem)

BLL works in PL or smooth categories (1017). Lemma 8 (1022–1023) has dimension at least six and connectivity assumptions; it cannot directly supply the five-dimensional application. Its 1023 figure joins disk cores by a tube, not Freedman's Diagram 10.2. The explicit exchange on 1026 transfers 3-handles from one side of a fixed ambient decomposition to the other: the first side loses handle interiors, the second gains handles, and the new common boundary is their intersection. Section 6 (1027) begins with product neighborhoods of the physical boundary and enlarges a compact region using attachments on the interior of the remaining boundary face, leaving its two designated boundary pieces intact. No separate relative (5,4) index-one trace statement, back-and-forth formula, or compact-support isotopy theorem appears in the article. Freedman's reference therefore supplies methodology, not a verbatim missing Lean theorem.

## Freedman's actual obligation

The local reference text was read at `research/sources/freedman1982.txt`, printed 440–441, Diagram 10.2 and its following paragraph. The improvement seeks injectivity of the map on components of the physical end trace into the tail. An arc joins two distinct trace components lying in one ambient-tail component. The relevant exchange is relative: an index-one handle **pair** of dimensions (5,4), then an analogous operation for the other physical end. The successive cuts must preserve earlier improvements and proper/cofinal control. None of that follows merely from an abstract adjunction-product identity.

## Proposed model for the next proof obligation — our inference, not a BLL quotation

For a rectangular local model put

- `H4 = I × D3`, `H5 = I × D3 × I`;
- `F4 = ({0,1} × D3)`;
- `F5 = ({0,1} × D3 × I)`;
- `E4 = I × D3 × {0}`;
- `L5 = I × ((boundary D3 × I) ∪ (D3 × {1}))`.

Here the **full attaching feet** are `F5`, not only their cores or their physical-base traces. `E4` is the distinguished physical boundary face; `L5` is the remaining new frontier face. Corners and their overlaps must be tracked. A separate explicit corner-compatible identification can later replace the rectangular `D3 × I` by the usual four-disk; it must not silently change the attaching feet.

A coherent chart on an axis slightly extending `I` is a useful candidate supplier. Its restriction to `H5` must be the already constructed **same** calibrated map, with the original normal clock unchanged, and its `s=0` restriction must be the original four-dimensional base. The real attaching law must be an iff for the entire `H5`:

```text
q5(h) ∈ Aold  ↔  h ∈ F5.
q5(h) ∈ physicalEnd  ↔  h ∈ E4.
q5(h) = original base(h) for h ∈ E4.
```

The first formula is schematic: use the author's exact actual retained old side and any extra retained faces, if its existing geometry requires them. Do not force this law when false by redefining either side. The second law also requires preserving the other literal end and excluding unintended contacts.

Two independently defined constructions should be compared by their canonical maps:

```text
Q5 = (Aold ⊔ H5) / (only F5 identified by q5)
Q4 = ((Aold ∩ physicalEnd) ⊔ E4) / (only F4 identified by q5)
```

The desired comparison identifies `Q5` with the **actual newly cut side** in the original W, and `Q4` with its **actual** physical trace. It preserves the literal square `Q4 → Q5 → W`, not a separately chosen homeomorphism of each space. `CylindricalClosedFeet.cylindricalAdjunctionHomeomorph` proves the correct local product-of-adjunction comparison; its docstring correctly excludes an ambient realization claim.

An exchange additionally needs a new complementary side and exact cut laws: their union is the same original W; their intersection is the new frontier; outside a compact neighborhood both cuts equal the old cuts. The other physical end must retain its original trace. These should be actual set equalities/commuting maps, with a finite or locally finite support theorem for iteration. These requirements do not assert a pair-homeomorphism from `Aold` onto the new side.

A pair-homeomorphism `Aold ≃ₜ Anew` carrying the whole physical trace onto the new trace would conjugate their component maps and cannot change injectivity. Thus an attempted proof producing that equivalence is the wrong consumer, even if its local cylinder is correct. The operation changes a cut within fixed W; an ambient equivalence may instead compare *two complete trace cobordisms* with their correctly changed incoming/outgoing faces. Those faces need an independent definition before such an equivalence can be a valid theorem statement.

## Inputs not discharged by this reading

1. Actual collar/corner realization of the extended strip in the same W with both literal end laws.
2. Exact full-face old-side intersection and frontier decomposition.
3. Correct second cut/relative trace, its independent attaching maps, and its comparison with original W.
4. Smoothing or topological corner treatment with the required support, rather than an unspecified smoothing axiom.
5. Finite/back-and-forth assembly implying the desired component-map injectivity, with preserved cofinal band control and the other end.

The source check found no contradiction in this program and no source-level proof that completes these inputs. No architecture, mathematical source, task state, Git history or UI was modified by this note.
