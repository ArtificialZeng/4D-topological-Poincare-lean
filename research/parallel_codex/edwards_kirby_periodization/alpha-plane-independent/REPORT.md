# AlphaPlane independent review: FINAL PASS

Reviewed target: `AlphaPlane.lean`, SHA256 `16e7f4cf6b1251bf05ea84c4f3db70eaa324506bb0a22e3c0da4f11305f055fa`. The complete 154-line target, including its private quotient lemma, was read. `AlphaRectangles.lean` and the actual invariance-of-domain/model-transport interfaces were also read for the geometric and topological premises. No mathematical blocker or requested source correction was found. No author, canonical or reference source was changed.

**Independence disclosure:** the reviewer is not the author of `AlphaPlane`. The reviewer authored three frozen prerequisites: `AlphaRectanglePhase`, `CylinderStretch`, and `CylinderStretchControl`. Thus this is an independent mathematical review of the root-authored target, and a new complete build of its frozen research closure; it is not a nonauthor review of those three prerequisites. Other fixed prerequisite bodies have their prior reviews. Their complete fresh compilation and all-constant axiom checks were repeated here, without asserting that the whole underlying library was rebuilt or newly reviewed.

## Mathematical contract and proof

The target constructs a specific parameter-free map

`alphaPlane : C(AlphaInterval × PeriodCircle, ℝ × ℝ)`

where `AlphaInterval` is the actual open subtype `(-6,6)` and `PeriodCircle` is native `AddCircle (8:ℝ)`. It proves that this actual map is an open embedding, its two coordinates have absolute value strictly less than four, it is literally identity on the whole central square through the original quotient coordinates, and its zero-phase image is `(alphaLeft t,0)`.

1. **Original quotient, exact relation.** `alphaCircleProjection` is explicitly `(t,s) ↦ (t,class8(s))` on the whole original `[-4,4]` phase interval. Surjectivity uses native period-eight covering surjectivity. Its quotient-map proof uses properness of this projection (the phase source is compact), product with the identity, and the native closed-quotient API. It does not assume the desired planar map proper or embedded. The private `alpha_short_projection_eq_iff` is specialized from the already proved native endpoint relation, not a relation defined as the kernel of the output map.
2. **Actual rectangle data.** `alphaLeft`, `alphaRight`, and `alphaHeight` are explicit piecewise-affine/affine functions. On the actual interval they satisfy `-4<L<R<4` and `3<H<4`. The proof of `RectBoundary.parameter_eq` uses strict increase of `L`, strict decrease of `R,H`, and the four literal edge equations. A point on a later boundary is strictly inside every earlier edge, which contradicts any earlier boundary edge equation. This does not call alpha, its injectivity, quotient descent, or any desired recognition statement. It also does not assume a limiting rectangle shrinks to a point.
3. **Full source fibres before descent.** `alphaRectangleMap_boundary` obtains its four bounds and edge membership from the actual phase formula. In the forward direction of `alphaRectangleMap_eq_iff`, equality of two physical points first recovers their real rectangle parameter via strict nesting; only then is `phase_eq_iff` applied. In the reverse direction the original projection equality first fixes that parameter, then native phase equality is used. Both entire endpoint faces, and every original closed phase parameter, are included. There is no kernel-definition shortcut.
4. **Actual descent and injectivity.** `alphaPlane` is the native continuous quotient lift of `alphaRectangleMap`. `alphaPlane_on_interval` is its evaluation formula for every original rectangle parameter and phase. Surjectivity of the original projection plus the independently established exact fibre equivalence proves injectivity of this actual descended map. Neither injectivity nor a homeomorphism is an input to the construction.
5. **Bounds and all central parameters.** For any circle point, choose an original phase representative and use the actual rectangle's strict coordinate bounds. For `|t|≤3`, `|s|≤3`, the representative `s` belongs to the original closed interval and the central phase formula plus `alphaLeft t=t` give `alphaPlane(t,class8(s))=(t,s)`. This includes all four corners of the central square. The zero-phase formula holds for every `t∈(-6,6)`, not just the central band. In particular `t=0,s=0` supplies an actual value `(0,0)`; the theorem is not conditional on an empty geometric certificate.
6. **Real openness, with original topology.** The period-eight circle obtains its existing one-dimensional charts through `AddCircle.homeomorphCircle`; the open real interval has its native real chart. Their actual product model has dimension two. Explicit continuous linear equivalences transport source and target models to the same `EuclideanSpace ℝ (Fin 2)`. These local chart constructions preserve the original spaces and topology and do not use alpha as a chart. The existing manifold invariance-of-domain theorem is then applied to the already established continuity and injectivity. The final `IsOpenEmbedding` is a conclusion, not a hypothesis or structure field.

No arbitrary source parameter, boundary point, or phase sign was dropped in these arguments. In particular the target proves the chosen zero-phase **image** lies on the real axis; it does not assert that every point whose image lies on that axis has zero phase. The opposite rectangle midpoint is also on that axis, so that stronger inverse-image assertion would be incorrect. The target does not make it.

## Independent complete fresh build

Independent gate session **63924 exited 0**. `verification.json` records `pass=true`. Official toolchain: Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 Darwin Release.

All twelve exact sources in `AlphaPlane-source-freeze.json` were checked against their final SHA256 values and freshly compiled from an empty independent object directory:

| Module | All compiled constants | Public |
| --- | ---: | ---: |
| AlphaRectangles | 24 | 16 |
| AlphaRectanglePhase | 25 | 9 |
| CylinderImageStrip | 8 | 6 |
| CompactEmbeddingFamily | 7 | 5 |
| ParametricConjugation | 8 | 7 |
| CylinderStretch | 69 | 43 |
| CylinderStretchControl | 3 | 2 |
| CylinderOrbitFibers | 23 | 8 |
| CylinderPasting | 31 | 21 |
| CylinderQuotient | 27 | 17 |
| CylinderInteriorOpen | 7 | 4 |
| AlphaPlane | 28 | 15 |
| **Total** | **260** | **153** |

Every complete source produced an empty diagnostic log. Native `Lean.collectAxioms` was applied to **all 260 actual compiled constants**, including private and generated constants, rather than merely checking the named terminal theorem. All transitive axioms belong to `propext`, `Classical.choice`, `Quot.sound`. The structured census/loader output is retained in `all-declarations.log`; its nonempty stdout is not a source warning or error.

The old-cache preflight loaded precisely the 5542 nonfresh imported modules. The final actual loader census has **5554 modules including Init** and exactly the twelve newly built targets. Every fresh module's actual selected path was checked against a nonsymlink independent output object. All twelve were absent from every allowed old base path; author/development/other review target-object fallback was excluded. Existing Mathlib/package/toolchain and stable reference library objects were reused read-only, with their actual source resolution, selected/resolved paths, hashes and loader sidecars recorded. They were not rebuilt in this gate.

**57583 tracked hashes were identical before and after.** These cover all actual recursive source headers, old object/sidecar artifacts, the official tool, available project/package controls, both environment controls, the final twelve-source freeze, independent verifier and generated query source. The copied author runner was given independent role/provenance metadata; its source-build scope remained exactly the frozen twelve modules. The author evidence was not modified.

Fresh reusable prefix: `alpha-plane-independent/objects`. Complete evidence: `verification.json`, `runs.json`, `fresh-build-order.json`, `real-headers.json`, `prior-loader.json`, `actual-loader.json`, `cache-reuse.json`, `compiled-declarations.json`, and `hashes-{before,after}.json`.

## Accepted scope

This is the actual adjusted **planar** annulus embedding with period-eight phase, strict open-square bound, full central `3B²` identity and the chosen axis formula. The target has no geometric input hypotheses. It is a valid producer for the planned finite iteration to alpha4. That iteration, exact range characterization, relative inverse-component control, a supported Euclidean deformation, and the full Edwards–Kirby theorem are not claimed by this module or review.
