# Independent review — spatial side doubling and relative cylinder torus

**FINAL PASS.** I independently read both complete proof bodies, including private definitions and proofs, and rebuilt both sources with official Lean 4.35.0 into a newly created empty object directory. No source or author artifact was edited. No mathematical or interface blocker was found.

## Frozen targets and verified scope

| Source | SHA256 | All compiled declarations | Public census |
|---|---|---:|---:|
| `SideDoubling.lean` | `a782f031374eddb1377b597b4a1cf715b7ad015f559b78d016ce5651fafe624b` | 33 | 11 |
| `RelativeCylinderTorus.lean` | `94c125690e9ffa9e56a848612f2c3539f0f2d7ab915853ca229dd9d22422c046` | 42 | 18 |

The reviewer authored neither target. The previously accepted prerequisite files `CylinderStretch` and `CylinderStretchControl` were authored by this reviewer; their independent acceptance is reused, rather than presented as a fresh nonauthor review in this gate.

## Mathematical findings

1. **The side is spatial.** `Side = [-1,1]` is inside the map's domain and target; only `P` is the outside parameter. The raw map may mix height, side and torus coordinates. `doubleCylinder` clamps the side only to define the inner branch, applies the actual original map there, and is literal identity outside the closed side interval. The actual original side-fixing input proves equality on both seams. Inner outputs have side absolute value at most one; exterior outputs have side absolute value strictly greater than one. This proves cross-piece separation and full injectivity without assuming that the original map preserves interior side coordinates.

2. **Openness and onto are produced.** Native manifold invariance of domain applies to the constructed double with an ordinary real-side product chart. The proof identifies the original relative image exactly as the preimage of the double's open image under side-subtype inclusion. In particular it handles points on the spatial boundary and does not apply a boundaryless theorem directly to a half-space. A literal height-zero slice yields openness of a side-cylinder self-map's range. Compactness yields closedness, connectedness and an actual nonempty range yield surjectivity. The native period-eight tori are given genuine ordinary charts through `AddCircle.homeomorphCircle`; no desired openness or onto certificate is an input. The constructions include `m=0`.

3. **Pasted side fixation is derived for the same map.** In the image branch of `cylinderPasted`, an input side point has a stretched image on that side. The original proper-boundary iff forces the actual inverse source onto a source side. The original side-fixing equation then applies at the inverse source and its PL-stretched source. The exact `omega0` inverse relation cancels the height shift. In the other branch, the previously accepted strip/exterior computation gives the needed literal value. Thus both entire side cylinders are fixed by the actual pasted function; side fixation of the desired output is not assumed.

4. **The quotient and homeomorphism are genuine.** The map is the already accepted native `cylinderDescended` of that same `cylinderPasted`. Accepted orbit/fibre classification gives injection. Whole side fixation descends using actual surjectivity of the short-cylinder projection. Reordering into `Side × T^(m+1)` permits the new doubling/surjectivity theorem, yielding the actual bijection. Compactness supplies the homeomorphism. The total compact-family inverse is taken on its actual image, and that image is proved to contain every `(parameter, target)` using the just-proved surjectivity. Hence joint inverse continuity is for the same constructed family, not a separately selected inverse.

5. **Exact formulas and normalization are retained.** `relativeCylinderTorusHomeomorph_on_cylinder` is pointwise on the complete original closed short cylinder, including both identified height faces and all side/torus coordinates. The complete side tori are pointwise fixed. The original inclusion parameter is exactly the identity homeomorphism. The Hausdorff assumption on `P` is used by the accepted compact-family joint-inversion theorem; no compactness of `P` is silently imposed.

The primary E–K source on printed pp. 66–67 distinguishes the collar-straightening input from the later relative torus construction. The present result is consistent with that intermediate role. The general Proposition 3.2 and full Lemma 4.1 are not claimed by these two files.

## Independent kernel and cache evidence

- Session `57448` terminated with exit code 0. Both whole-source logs are empty: zero errors and zero warnings.
- Native compiled-module ownership enumerated **all 75** declarations, including private and generated declarations, with exporting disabled. Every transitive axiom set is contained in `{propext, Classical.choice, Quot.sound}`. Own axioms, unsafe/partial declarations and `implemented_by` declarations are explicitly rejected. The separate public census has 29 declarations.
- `actual-loader.json` has **5,556 actual loaded headers**, including `Init`. Both target objects resolve to this review's own nonsymlink empty-start directory. No author or development target object is on the library path, and matching target fallback in every prior path is rejected before compilation.
- **5,554 old objects** were reused read-only: exactly 12 accepted research modules and 5,542 native package/reference/toolchain modules. The 12 research modules are the accepted collar core plus the actual imported eleven-module subset of the accepted original-local-extension closure. Their source hashes, object hashes and selected paths are matched to the corresponding independent `SOURCE_FREEZE`/`REVIEW_SOURCE_FREEZE` and `actual-loader.json`; both independent verification receipts are required to be PASS. Full details are in `PREREQUISITE_PROVENANCE.json` and `cache-reuse.json`.
- **57,617 source/object/loader-sidecar/config/control hashes** are identical before and after the gate. This is a fixed snapshot of the old native/reference caches, not a fresh rebuild or renewed line-by-line review of those libraries. Only the two targets were freshly compiled here.
- The frozen author verification receipt is retained as `author-verification-snapshot.json`; its PASS is provenance, not a substitute for the independent build or semantic review.

Reproduction: `python3 research/parallel_codex/edwards_kirby_relative_handle/relative-cylinder-independent/verify.py` requires a new empty output directory (the completed `objects` directory deliberately prevents silent reuse). The actual environment, commands, exact declaration inventory, loader paths, source freeze and before/after hashes are preserved beside this report.

## Remaining geometric input

The input is still a genuine jointly continuous raw cylinder family, fibrewise injective, fixing both entire sides, satisfying the actual proper-boundary preimage iff and the uniform height bound `0 < δ ≤ 1/72`. These are concrete geometric premises, not output homeomorphism certificates. The sources do **not** construct that family from the original `Emb1` point through a product alpha-three neighbourhood, and do **not** supply the bounded lift on `Side × ℝ³`. They establish neither a complete E–K local deformation theorem nor a global open-immersion theorem. No canonical file was changed.
