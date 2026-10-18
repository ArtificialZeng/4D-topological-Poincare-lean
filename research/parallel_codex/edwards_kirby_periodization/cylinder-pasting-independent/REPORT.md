# Independent review: actual coupled CylinderPasting

**FINAL PASS**, official Lean4.35.0, session71482 exited0. The reviewer is not the author of `CylinderPasting.lean`. The reviewer authored the frozen `CylinderStretch` and `CylinderStretchControl` prerequisites; their fresh rebuild is recorded as prerequisite verification, not as independent mathematical review of the reviewer's own work. The complete new target, both other quantitative prerequisites, and the previously reviewed compact-image/conjugation sources were read. No correction is requested within the exact scope below.

Target SHA256: `8b772b984c7658d3abddef5ef180f5749b3fabce1484ce93bfdd316608a57676`.
No author source, object, manifest, verification or canonical file was changed.

## Actual seven-source verification

The initially empty independent target-object directory freshly compiled all seven complete sources with empty logs:

1. `CompactEmbeddingFamily`;
2. `ParametricConjugation`;
3. `CylinderImageStrip`;
4. `CylinderStretch`;
5. `CylinderStretchControl`;
6. `CylinderOrbitFibers`;
7. `CylinderPasting`.

Native ownership enumeration checked **all149 compiled constants**, including private/generated declarations, of which **92** are nonprivate/noninternal. The new target owns **31 compiled constants /21 public**. All axiom dependencies are among `propext`, `Classical.choice`, and `Quot.sound`.

The loader and full parsed source-header closure agree on **4789 modules including Init**. The4782 nonfresh dependencies are exact ordinary native Mathlib/package/toolchain caches. All seven targets are the newly compiled independent objects, with no author/development fallback. The only effective search path is the complete independent overlay. All **49135** tracked source, control, object/sidecar, tool and package/configuration hashes are unchanged before/after. This is fresh7, not a full rebuild of Mathlib.

The author record's prerequisite-count metadata correction and its preserved original JSON were checked and hashed read-only. The independent runner directly records **6 prerequisites +1 target**, and an appropriate seven-source scope. The seven actual author runs were real; the corrected metadata was not evidence of a failed proof. `verification.json`, the complete declaration inventory, `actual-loader.json`, `cache-reuse.json`, full headers, logs and before/after hashes record the independent result.

## Original input and derived strip

The actual input is a jointly continuous family

```
h : P × ([-4,5] × X) -> R × X,
```

fibrewise injective, with a uniform height error at most delta and with **the image of the original source interior open**. P is Hausdorff, without compactness or a manifold requirement. X is compact connected Hausdorff. The actual long interval[-4,5], rather than only[-4,4], is needed for the raised lower collar. No desired h2, frontier certificate, output collar or output orbit condition is input.

The `CylinderImageStrip` proof is a real producer. Compactness/Hausdorffness give closed image. A point of the central strip can have no endpoint preimage, by the original height estimate, so image-intersect-strip equals interior-image-intersect-strip and is open. The strip is preconnected; its intersection with the image is nonempty via h(0,x0). The clopen argument therefore gives the entire strip. ConnectedSpace supplies the actual nonempty X witness. Injection is not needed for this particular strip argument once the original interior-image openness is supplied.

The parameter version gives the **whole parameter-times-strip** inside the total image. This is a joint ambient-open inclusion, not an illicit inference from fibrewise frontier control. For the shifted family f=lambda h it yields the full strip `(-12+delta,-3-delta) × X` for every parameter.

## Actual domain and total frontier

Q is the actual total shifted image. D is exactly B(Q), with the actual product homeomorphism `B=barOmega o lambda inverse`; the second inverse translation is preserved. The supplied map into D is the actual `barOmega o h`, with membership proved using `B o lambda = barOmega`. It is not an arbitrary map into an assumed suitable domain.

On the open lower region with height<-35/3, B fixes the whole parameter/ambient point. In `low_interior`, a point y of D is written as B(q), q in Q. From B(y)=y and **global injectivity of B**, the proof obtains q=y, hence Q membership on an actual relative open neighbourhood. It does not misuse only the one-direction assertion that B fixes points of Q. The central strip gives another genuine relative interior neighbourhood in D.

If a point of the total relative frontier has inverse source height<14/3, the original height bound forces its image height below -3-delta. For delta<=1/12 it is then either in the lower neighbourhood or the central strip, contradicting frontier membership. Thus the actual inverse height is at least14/3, where the real compact-cylinder self-map w is fixed. This produces precisely the **total-family** relative-frontier hypothesis of `continuous_pastedConjugation`.

## Continuity, injection and both collars

`cylinderPasted` is the literal actual-image conjugation pasted with identity and evaluated at the actual stretched input. The inverse is only used on its true family image. Joint continuity follows from the just-proved frontier statement and the accepted closed-piece pasting theorem.

Injectivity follows from the proved four-case total conjugation separation, injectivity of the original h, and the actual ambient `barOmega` homeomorphism. Compactness of the source cylinder then gives a **closed embedding of the parameter-retaining total output** by the compact-family theorem. Neither output injection nor an output embedding assertion is assumed.

Both collar equations cover all parameters and all X coordinates:

* at source height>=23/6, h2 equals the original h;
* at source height<=-23/6, h2 equals lambda h at the original point raised by8, with the same X coordinate.

The upper proof establishes actual exclusion from Q using the upper long-interval bound and the original error estimate. The lower proof puts the input inside Q and computes its genuine inverse as the original source point, then applies the explicit low formula for w. These are whole collar identities, not centre-point seam statements.

## Three-delta height and exact period-eight fibres

For the inside branch, the real inverse equation is derived from `apply_inverse`:

```
h(p,q).height = omega0.inverse(h(p,t).height+8).
```

The original h-error gives distance at most delta from q.height to that inverse. The **proved global1-Lipschitz property of the actual omega0** changes this into an error at most delta after omega0. Combining it with the original errors at t and w(q) yields the claimed3delta height bound. Outside Q, the actual PL regions and derived strip first prove that `barOmega` is already identity; the original bound then applies. The outside identity is not an input assumption.

The conclusion controls **height only**. It does not bound the full distance in R×X or the X-coordinate displacement.

For delta<=1/72, the3delta bound is at most1/24. `CylinderOrbitFibers` then applies to this same actual h2 on[-4,4]. Its proof first limits an integral period index to-1,0,1. A positive period8 difference forces both points into the proved opposite collars; original h injection then forces literal heights4,-4 and the **same original X coordinate**. The negative case reverses them; period0 uses actual h2 injection. Conversely every pair of opposite endpoint faces with that same X parameter really gives period8. Thus the final iff is derived for the actual h2, rather than imported as a desired-output certificate.

`cylinderInclusion_inputs` constructs the standard inclusion family and proves every original input condition at delta=1/100. Taking nonempty parameter space, for example Unit, and any actual compact connected X gives a nonvacuous application, also satisfying1/100<=1/72. It is an input witness; the source does not falsely claim to have separately proved that its pasted output is pointwise the identity.

## Remaining scope

The original interior-image openness remains explicit. It must be produced for the actual manifold cylinder through the separate invariance-of-domain consumer; this source does not assume that desired output h2 is open. The actual Euclidean cylinder alpha, the torus quotient map/descent and surjectivity, subsequent embedding-space deformation/relative support, and global Lees realization are not supplied by this batch. No smoothing or original4D theorem completion follows merely from the proved coupled cylinder construction.

Within its precise original-h input scope, all stated frontier, continuity, embedding, collar, height and orbit conclusions are genuinely constructed, and the independent review finds no repair needed.
